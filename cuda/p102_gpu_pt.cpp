// RTX 4070 Ti SUPER (sm_89) Parallel-Tempering + Dimensional-Cascade + Memetic Solver for P102
// Supports n in [32, 256] in < 12 MiB VRAM (safe alongside inference servers).
//
// Usage:
//   p102_gpu_pt.exe <n> <seconds> [--replicas 128] [--steps 1500] [--seed <01str>] [--out <json>]

#include "nvrtc_sm89.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <random>
#include <string>
#include <vector>

static int exact_energy_cpu(const std::vector<int8_t>& b) {
    int m = (int)b.size();
    int e = 0;
    for (int k = 1; k < m; ++k) {
        int c = 0;
        for (int i = 0; i < m - k; ++i) c += (int)b[i] * (int)b[i + k];
        e += c * c;
    }
    return e;
}

static int exact_del_energy_cpu(const std::vector<int8_t>& s) {
    int n = (int)s.size();
    std::vector<int8_t> b(n - 1);
    int worst = 0;
    for (int p = 0; p < n; ++p) {
        int idx = 0;
        for (int i = 0; i < n; ++i)
            if (i != p) b[idx++] = s[i];
        int e = exact_energy_cpu(b);
        if (e > worst) worst = e;
    }
    return worst;
}

static std::string seq_to_str(const std::vector<int8_t>& s) {
    std::string out(s.size(), '0');
    for (size_t i = 0; i < s.size(); ++i) out[i] = (s[i] > 0) ? '1' : '0';
    return out;
}

static std::vector<int8_t> str_to_seq(const std::string& st) {
    std::vector<int8_t> s(st.size());
    for (size_t i = 0; i < st.size(); ++i) s[i] = (st[i] == '1') ? 1 : -1;
    return s;
}

static std::vector<int8_t> gen_fresnel_chirp(int n, double w1, double phi, double gamma = 2.0, bool rev = false) {
    std::vector<int8_t> s(n);
    constexpr double PI = 3.14159265358979323846;
    for (int j = 0; j < n; ++j) {
        double u = (j + 0.5) / (double)n;
        double phase = PI * (double)n * (w1 / gamma) * std::pow(u, gamma) + phi;
        s[j] = (std::cos(phase) >= 0.0) ? 1 : -1;
    }
    if (rev) std::reverse(s.begin(), s.end());
    if (s[0] < 0) for (auto& v : s) v = -v;
    return s;
}

static uint64_t splitmix64_hash(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr,
            "Usage: %s <n> <seconds> [--replicas 128] [--steps 1200] [--seed <01str>] [--out <json>] [--rng-seed 42]\n",
            argv[0]);
        return 1;
    }
    int n = std::atoi(argv[1]);
    double budget_sec = std::atof(argv[2]);
    if (n < 16 || n > 256) {
        std::fprintf(stderr, "n must be in [16, 256]\n");
        return 1;
    }

    int num_replicas = (n <= 128) ? 128 : 64;
    int steps_per_epoch = (n <= 100) ? 1200 : 600;
    uint64_t base_seed = 20261214ULL ^ ((uint64_t)n * 0x517cc1b727220a95ULL);
    std::vector<std::string> seed_strs;
    std::string out_json;

    for (int i = 3; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--replicas" && i + 1 < argc) num_replicas = std::atoi(argv[++i]);
        else if (a == "--steps" && i + 1 < argc) steps_per_epoch = std::atoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed_strs.push_back(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
        else if (a == "--rng-seed" && i + 1 < argc) base_seed = std::strtoull(argv[++i], nullptr, 10);
    }

    int m = n - 1;
    int block_dim = (n <= 64) ? 64 : ((n <= 128) ? 128 : 256);
    int use_shared_c = (n <= 128) ? 1 : 0;

    // 1. Compile sm_89 PT kernel via NVRTC 13.0
    sm89::CudaApi cu;
    cu.init();
    cu.check_cu(cu.cuInit(0), "cuInit");
    sm89::CUdevice dev = 0;
    cu.check_cu(cu.cuDeviceGet(&dev, 0), "cuDeviceGet");
    sm89::CUcontext ctx = nullptr;
    cu.check_cu(cu.cuCtxCreate_v2(&ctx, 0, dev), "cuCtxCreate_v2");

    std::filesystem::path exe_dir = std::filesystem::path(argv[0]).parent_path();
    std::string src = sm89::read_text_file((exe_dir / "p102_gpu_pt.cu").string());
    std::vector<std::string> opts = {
        "-DFIXED_N=" + std::to_string(n),
        "-DFIXED_M=" + std::to_string(m),
        "-DBLOCK_DIM=" + std::to_string(block_dim),
        "-DUSE_SHARED_C=" + std::to_string(use_shared_c),
    };
    auto t_comp0 = std::chrono::steady_clock::now();
    std::vector<char> cubin = cu.compile_cubin(src, "p102_gpu_pt.cu", opts);
    sm89::CUmodule mod = nullptr;
    sm89::CUfunction fn = nullptr;
    cu.check_cu(cu.cuModuleLoadData(&mod, cubin.data()), "cuModuleLoadData");
    cu.check_cu(cu.cuModuleGetFunction(&fn, mod, "p102_pt_epoch_kernel"), "cuModuleGetFunction");
    double comp_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_comp0).count();

    // 2. Build initial population: phase-diverse Fresnel chirps + optional warm/cascade seeds + perturbations
    std::mt19937_64 host_rng(base_seed);
    std::vector<int8_t> h_seqs((size_t)num_replicas * n);
    std::vector<int8_t> h_best_seqs((size_t)num_replicas * n);
    std::vector<int32_t> h_cur_E(num_replicas, 1000000000);
    std::vector<int32_t> h_cur_sumE(num_replicas, 0);
    std::vector<int32_t> h_best_E(num_replicas, 1000000000);
    std::vector<float> h_temps(num_replicas);
    std::vector<float> h_lambdas(num_replicas);
    std::vector<uint64_t> h_rng(num_replicas);

    // 75% Full-Neighborhood Tabu walkers (diverse lambda_avg in [0.0, 0.25]), 25% geometric PT ladder!
    int n_cold = (num_replicas * 3) / 4;
    double T_min = 2.0;
    double T_max = std::max(20.0, 0.40 * (double)n);
    for (int r = 0; r < num_replicas; ++r) {
        if (r < n_cold) {
            h_temps[r] = 0.05f;
            // Diverse L4 smooth-minimax blend across [0.10 .. 0.90]!
            h_lambdas[r] = (float)(0.10 + 0.80 * (double)(r % 9) / 8.0);
        } else {
            double frac = (double)(r - n_cold) / (double)std::max(1, num_replicas - 1 - n_cold);
            h_temps[r] = (float)(T_min * std::pow(T_max / T_min, frac));
            h_lambdas[r] = 0.50f;
        }
        h_rng[r] = splitmix64_hash(base_seed ^ ((uint64_t)(r + 1) * 0x9e3779b97f4a7c15ULL));
    }

    // Seed pool (supports exact length n, OR n-1 via best insertion, OR n+1 via best deletion!)
    std::vector<std::vector<int8_t>> warm_pool;
    for (const auto& st : seed_strs) {
        auto sv = str_to_seq(st);
        if ((int)sv.size() == n) {
            warm_pool.push_back(sv);
        } else if ((int)sv.size() == n - 1) {
            // Dimensional cascade n-1 -> n: pick top 4 best single-bit insertions!
            std::vector<std::pair<int, std::vector<int8_t>>> cands;
            for (int pos = 0; pos <= n - 1; ++pos) {
                for (int8_t val : {(int8_t)1, (int8_t)-1}) {
                    std::vector<int8_t> ext;
                    ext.reserve(n);
                    ext.insert(ext.end(), sv.begin(), sv.begin() + pos);
                    ext.push_back(val);
                    ext.insert(ext.end(), sv.begin() + pos, sv.end());
                    cands.push_back({exact_del_energy_cpu(ext), std::move(ext)});
                }
            }
            std::sort(cands.begin(), cands.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
            for (size_t k = 0; k < std::min<size_t>(6, cands.size()); ++k) warm_pool.push_back(cands[k].second);
        } else if ((int)sv.size() == n + 1) {
            // Dimensional cascade n+1 -> n: pick top 4 best single-bit deletions!
            std::vector<std::pair<int, std::vector<int8_t>>> cands;
            for (int pos = 0; pos < n + 1; ++pos) {
                std::vector<int8_t> red;
                red.reserve(n);
                for (int i = 0; i < n + 1; ++i) if (i != pos) red.push_back(sv[i]);
                cands.push_back({exact_del_energy_cpu(red), std::move(red)});
            }
            std::sort(cands.begin(), cands.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
            for (size_t k = 0; k < std::min<size_t>(6, cands.size()); ++k) warm_pool.push_back(cands[k].second);
        }
    }

    constexpr double PI = 3.14159265358979323846;
    for (int r = 0; r < num_replicas; ++r) {
        std::vector<int8_t> init_s;
        if (!warm_pool.empty() && r < (num_replicas / 2)) {
            init_s = warm_pool[r % warm_pool.size()];
            // Perturb copies beyond first few with random bit-flips or bit-slides to explore adjacent basins!
            if (r >= (int)warm_pool.size()) {
                int n_pert = 2 + (r % std::max(3, n / 10));
                for (int k = 0; k < n_pert; ++k) {
                    int idx = (int)(host_rng() % (uint64_t)n);
                    init_s[idx] = -init_s[idx];
                }
            }
        } else if (r < (3 * num_replicas) / 4) {
            double w1 = 0.88 + 0.16 * (double)(r % 11) / 10.0;
            double phi = PI * (double)(r % 16) / 16.0;
            double gamma = 1.90 + 0.25 * (double)((r / 11) % 3) / 2.0;
            init_s = gen_fresnel_chirp(n, w1, phi, gamma, (r & 1) != 0);
        } else {
            init_s.resize(n);
            for (int i = 0; i < n; ++i) init_s[i] = (host_rng() & 1ULL) ? 1 : -1;
        }
        int e0 = exact_del_energy_cpu(init_s);
        h_cur_E[r] = e0;
        h_best_E[r] = e0;
        std::memcpy(h_seqs.data() + (size_t)r * n, init_s.data(), n);
        std::memcpy(h_best_seqs.data() + (size_t)r * n, init_s.data(), n);
    }

    int global_best_E = 1000000000;
    std::vector<int8_t> global_best_seq(n);
    for (int r = 0; r < num_replicas; ++r) {
        if (h_best_E[r] < global_best_E) {
            global_best_E = h_best_E[r];
            global_best_seq.assign(h_best_seqs.begin() + (size_t)r * n, h_best_seqs.begin() + (size_t)(r + 1) * n);
        }
    }
    int init_best_E = global_best_E;

    // 3. Allocate GPU buffers (< 12 MiB!)
    size_t seq_bytes = (size_t)num_replicas * n;
    size_t cbuf_bytes = use_shared_c ? 16 : ((size_t)num_replicas * n * m * sizeof(int16_t));
    sm89::CUdeviceptr d_seqs = 0, d_best_seqs = 0, d_cur_E = 0, d_cur_sumE = 0, d_best_E = 0, d_temps = 0, d_lambdas = 0, d_rng = 0, d_C_buf = 0;
    cu.check_cu(cu.cuMemAlloc_v2(&d_seqs, seq_bytes), "alloc d_seqs");
    cu.check_cu(cu.cuMemAlloc_v2(&d_best_seqs, seq_bytes), "alloc d_best_seqs");
    cu.check_cu(cu.cuMemAlloc_v2(&d_cur_E, (size_t)num_replicas * sizeof(int32_t)), "alloc d_cur_E");
    cu.check_cu(cu.cuMemAlloc_v2(&d_cur_sumE, (size_t)num_replicas * sizeof(int32_t)), "alloc d_cur_sumE");
    cu.check_cu(cu.cuMemAlloc_v2(&d_best_E, (size_t)num_replicas * sizeof(int32_t)), "alloc d_best_E");
    cu.check_cu(cu.cuMemAlloc_v2(&d_temps, (size_t)num_replicas * sizeof(float)), "alloc d_temps");
    cu.check_cu(cu.cuMemAlloc_v2(&d_lambdas, (size_t)num_replicas * sizeof(float)), "alloc d_lambdas");
    cu.check_cu(cu.cuMemAlloc_v2(&d_rng, (size_t)num_replicas * sizeof(uint64_t)), "alloc d_rng");
    cu.check_cu(cu.cuMemAlloc_v2(&d_C_buf, cbuf_bytes), "alloc d_C_buf");

    cu.check_cu(cu.cuMemcpyHtoD_v2(d_seqs, h_seqs.data(), seq_bytes), "htod seqs");
    cu.check_cu(cu.cuMemcpyHtoD_v2(d_best_seqs, h_best_seqs.data(), seq_bytes), "htod best_seqs");
    cu.check_cu(cu.cuMemcpyHtoD_v2(d_cur_E, h_cur_E.data(), (size_t)num_replicas * sizeof(int32_t)), "htod cur_E");
    cu.check_cu(cu.cuMemcpyHtoD_v2(d_best_E, h_best_E.data(), (size_t)num_replicas * sizeof(int32_t)), "htod best_E");
    cu.check_cu(cu.cuMemcpyHtoD_v2(d_temps, h_temps.data(), (size_t)num_replicas * sizeof(float)), "htod temps");
    cu.check_cu(cu.cuMemcpyHtoD_v2(d_lambdas, h_lambdas.data(), (size_t)num_replicas * sizeof(float)), "htod lambdas");
    cu.check_cu(cu.cuMemcpyHtoD_v2(d_rng, h_rng.data(), (size_t)num_replicas * sizeof(uint64_t)), "htod rng");

    std::printf("P102 sm_89 GPU PT+Memetic | n=%d budget=%.1fs replicas=%d block=%d sharedC=%d (cubin %.1fms) | init_best_E=%d\n",
                n, budget_sec, num_replicas, block_dim, use_shared_c, comp_ms, init_best_E);
    std::fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    int epoch = 0;
    uint64_t total_moves = 0;
    uint64_t total_swaps = 0;
    float lambda_avg = 0.08f;
    int tabu_steps = std::max(800, steps_per_epoch);
    int pt_steps = tabu_steps * 12;
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::vector<std::vector<int8_t>> elite_archive;
    elite_archive.push_back(global_best_seq);

    // Helper: fast exact CPU 1-slide (Delete-Reinsert) local polish on any new global best!
    auto cpu_slide_polish = [&](std::vector<int8_t>& seq, int& bestE) {
        bool improved = true;
        while (improved) {
            improved = false;
            std::vector<int8_t> cand(n);
            for (int u = 0; u < n && !improved; ++u) {
                for (int v = 0; v < n; ++v) {
                    if (u == v) continue;
                    int idx = 0;
                    for (int i = 0; i < n; ++i) if (i != u) cand[idx++] = seq[i];
                    cand.insert(cand.begin() + v, seq[u]);
                    cand.resize(n);
                    int e = exact_del_energy_cpu(cand);
                    if (e < bestE) {
                        bestE = e;
                        seq = cand;
                        improved = true;
                        break;
                    }
                }
            }
        }
    };

    while (true) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= budget_sec) break;

        void* params[] = {
            &d_seqs, &d_best_seqs, &d_cur_E, &d_cur_sumE, &d_best_E,
            &d_temps, &d_lambdas, &d_rng, &d_C_buf, &tabu_steps, &pt_steps
        };
        cu.check_cu(cu.cuLaunchKernel(fn, (unsigned)num_replicas, 1, 1, (unsigned)block_dim, 1, 1, 0, nullptr, params, nullptr), "launch pt");
        cu.check_cu(cu.cuCtxSynchronize(), "sync pt");
        total_moves += (uint64_t)n_cold * (uint64_t)tabu_steps * (uint64_t)n + (uint64_t)(num_replicas - n_cold) * (uint64_t)pt_steps;
        epoch++;

        // Pull energies & bests for Parallel-Tempering replica exchange + memetic elite restart
        cu.check_cu(cu.cuMemcpyDtoH_v2(h_cur_E.data(), d_cur_E, (size_t)num_replicas * sizeof(int32_t)), "dtoh cur_E");
        cu.check_cu(cu.cuMemcpyDtoH_v2(h_cur_sumE.data(), d_cur_sumE, (size_t)num_replicas * sizeof(int32_t)), "dtoh cur_sumE");
        cu.check_cu(cu.cuMemcpyDtoH_v2(h_best_E.data(), d_best_E, (size_t)num_replicas * sizeof(int32_t)), "dtoh best_E");

        // Check for new global best (with exact CPU verification + Delete-Reinsert polish!)
        int best_r = -1;
        for (int r = 0; r < num_replicas; ++r) {
            if (h_best_E[r] < global_best_E) {
                global_best_E = h_best_E[r];
                best_r = r;
            }
        }
        if (best_r >= 0) {
            cu.check_cu(cu.cuMemcpyDtoH_v2(h_best_seqs.data(), d_best_seqs, seq_bytes), "dtoh best_seqs");
            global_best_seq.assign(h_best_seqs.begin() + (size_t)best_r * n,
                                   h_best_seqs.begin() + (size_t)(best_r + 1) * n);
            int verify_E = exact_del_energy_cpu(global_best_seq);
            if (verify_E != global_best_E) {
                std::fprintf(stderr, "FATAL GPU/CPU ENERGY DRIFT: gpu=%d cpu=%d\n", global_best_E, verify_E);
                return 3;
            }
            if (n <= 90) cpu_slide_polish(global_best_seq, global_best_E);
            elite_archive.push_back(global_best_seq);
            if (elite_archive.size() > 16) elite_archive.erase(elite_archive.begin());
            double now_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            double f_del = (double)(m * m) / (2.0 * (double)global_best_E);
            std::printf("  [t=%5.1fs ep=%4d moves=%.1fM] NEW BEST E_del=%d (F_del=%.4f)\n",
                        now_s, epoch, (double)total_moves / 1e6, global_best_E, f_del);
            std::fflush(stdout);
        }

        // Pull current sequences for PT replica exchange + multi-start / memetic Tabu diversification!
        cu.check_cu(cu.cuMemcpyDtoH_v2(h_seqs.data(), d_seqs, seq_bytes), "dtoh seqs");
        int start_parity = epoch & 1;
        for (int r = n_cold + start_parity; r + 1 < num_replicas; r += 2) {
            double E1 = (double)h_cur_E[r] + (double)lambda_avg * (double)h_cur_sumE[r] / (double)n;
            double E2 = (double)h_cur_E[r + 1] + (double)lambda_avg * (double)h_cur_sumE[r + 1] / (double)n;
            double beta1 = 1.0 / std::max(0.05, (double)h_temps[r]);
            double beta2 = 1.0 / std::max(0.05, (double)h_temps[r + 1]);
            double log_acc = (beta1 - beta2) * (E1 - E2);
            if (log_acc >= 0.0 || u01(host_rng) < std::exp(log_acc)) {
                for (int i = 0; i < n; ++i) {
                    std::swap(h_seqs[(size_t)r * n + i], h_seqs[(size_t)(r + 1) * n + i]);
                }
                std::swap(h_cur_E[r], h_cur_E[r + 1]);
                std::swap(h_cur_sumE[r], h_cur_sumE[r + 1]);
                total_swaps++;
            }
        }

        // Diversify Tabu pool every epoch: keep top 25% of Tabu walkers, re-seed bottom 75% with
        // (a) ILS elite kicks (slides + 3..6 flips), (b) memetic 2-pt crossovers, (c) fresh chirps/random!
        std::vector<int> t_idx(n_cold);
        for (int r = 0; r < n_cold; ++r) t_idx[r] = r;
        std::sort(t_idx.begin(), t_idx.end(), [&](int a, int b) { return h_best_E[a] < h_best_E[b]; });
        int keep = std::max(4, n_cold / 4);
        for (int k = keep; k < n_cold; ++k) {
            int r = t_idx[k];
            int mode = k % 4;
            if (mode == 0) {
                // Elite ILS kick: random Delete-Reinsert + 3..6 bit flips from elite archive!
                const auto& base = elite_archive[host_rng() % elite_archive.size()];
                std::vector<int8_t> s = base;
                int n_slides = 1 + (int)(host_rng() % 2);
                for (int sl = 0; sl < n_slides; ++sl) {
                    int u = (int)(host_rng() % (uint64_t)n);
                    int v = (int)(host_rng() % (uint64_t)n);
                    int8_t val = s[u];
                    s.erase(s.begin() + u);
                    s.insert(s.begin() + v, val);
                }
                int flips = 2 + (int)(host_rng() % std::max(3, n / 12));
                for (int f = 0; f < flips; ++f) {
                    int pos = (int)(host_rng() % (uint64_t)n);
                    s[pos] = -s[pos];
                }
                std::memcpy(h_seqs.data() + (size_t)r * n, s.data(), n);
            } else if (mode == 1) {
                // Memetic 2-point crossover between 2 top Tabu walkers (or PT export)
                int pA = t_idx[host_rng() % (uint64_t)keep];
                int pB = (host_rng() & 1ULL) ? (n_cold + (int)(host_rng() % (uint64_t)std::max(1, num_replicas - n_cold)))
                                             : t_idx[host_rng() % (uint64_t)keep];
                int c1 = (int)(host_rng() % (uint64_t)n);
                int c2 = (int)(host_rng() % (uint64_t)n);
                if (c1 > c2) std::swap(c1, c2);
                for (int i = 0; i < n; ++i) {
                    int src_r = (i >= c1 && i <= c2) ? pB : pA;
                    h_seqs[(size_t)r * n + i] = h_seqs[(size_t)src_r * n + i];
                }
            } else if (mode == 2) {
                // Fresh perturbed Fresnel binary chirp!
                double w1 = 0.85 + 0.20 * u01(host_rng);
                double phi = PI * u01(host_rng);
                double gamma = 1.85 + 0.30 * u01(host_rng);
                auto s = gen_fresnel_chirp(n, w1, phi, gamma, (host_rng() & 1ULL) != 0);
                int flips = 1 + (int)(host_rng() % std::max(3, n / 15));
                for (int f = 0; f < flips; ++f) s[host_rng() % (uint64_t)n] *= -1;
                std::memcpy(h_seqs.data() + (size_t)r * n, s.data(), n);
            } else {
                // Pure random multi-start!
                for (int i = 0; i < n; ++i) h_seqs[(size_t)r * n + i] = (host_rng() & 1ULL) ? 1 : -1;
            }
            h_best_E[r] = global_best_E + 200; // reset replica local best so aspiration works cleanly on new basin
        }

        cu.check_cu(cu.cuMemcpyHtoD_v2(d_seqs, h_seqs.data(), seq_bytes), "htod seqs swap");
        cu.check_cu(cu.cuMemcpyHtoD_v2(d_best_E, h_best_E.data(), (size_t)num_replicas * sizeof(int32_t)), "htod best_E");
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int final_verify = exact_del_energy_cpu(global_best_seq);
    if (final_verify != global_best_E) {
        std::fprintf(stderr, "FATAL FINAL VERIFY MISMATCH: gpu=%d cpu=%d\n", global_best_E, final_verify);
        return 3;
    }
    if (global_best_seq[0] < 0) {
        for (auto& v : global_best_seq) v = -v;
    }
    std::string best_str = seq_to_str(global_best_seq);
    double f_del = (double)(m * m) / (2.0 * (double)global_best_E);
    double f_int = (double)(n * n) / (2.0 * (double)exact_energy_cpu(global_best_seq));

    std::printf("  DONE n=%d | time=%.2fs epochs=%d moves=%.2fM (%.2f Mmoves/s) swaps=%llu | E_del=%d (F_del=%.4f, F_int=%.4f)\n",
                n, total_s, epoch, (double)total_moves / 1e6, (double)total_moves / 1e6 / std::max(1e-6, total_s),
                (unsigned long long)total_swaps, global_best_E, f_del, f_int);
    std::printf("  BEST_SEQ: %s\n", best_str.c_str());

    if (!out_json.empty()) {
        std::filesystem::path op(out_json);
        if (op.has_parent_path()) std::filesystem::create_directories(op.parent_path());
        std::ofstream fout(out_json);
        fout << "{\n"
             << "  \"n\": " << n << ",\n"
             << "  \"E_del\": " << global_best_E << ",\n"
             << "  \"F_del\": " << f_del << ",\n"
             << "  \"F_int\": " << f_int << ",\n"
             << "  \"init_best_E\": " << init_best_E << ",\n"
             << "  \"elapsed_s\": " << total_s << ",\n"
             << "  \"total_moves\": " << total_moves << ",\n"
             << "  \"sequence\": \"" << best_str << "\"\n"
             << "}\n";
    }

    cu.cuMemFree_v2(d_seqs);
    cu.cuMemFree_v2(d_best_seqs);
    cu.cuMemFree_v2(d_cur_E);
    cu.cuMemFree_v2(d_cur_sumE);
    cu.cuMemFree_v2(d_best_E);
    cu.cuMemFree_v2(d_temps);
    cu.cuMemFree_v2(d_lambdas);
    cu.cuMemFree_v2(d_rng);
    cu.cuMemFree_v2(d_C_buf);
    cu.cuCtxDestroy_v2(ctx);
    return 0;
}
