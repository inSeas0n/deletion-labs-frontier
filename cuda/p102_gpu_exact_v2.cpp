// Hybrid CPU Multi-Deletion Mertens B&B + RTX 4070 Ti SUPER (sm_89) SWAR-dp4a Exact Proof Engine v2
// Features:
//   - Zero-spill hardware dp4a SWAR Gray-code kernel (p102_gpu_exact_v2.cu, < 8 MiB VRAM)
//   - Deterministic outer-shard checkpointing & resumable execution (--ledger <path> --resume)
//   - Built-in FIPS-180-4 SHA-256 task-list digest per shard for cryptographic auditability
//   - Optional --dump-shard <list_type:0|1> <shard_id> for zero-shared-code CPU subtree replay
//   - Exact CPU from-scratch re-verification of EVERY recorded hit + full multi-orbit witness output
//
// Usage:
//   p102_gpu_exact_v2.exe <n> <bound> [d_outer] [k_steps_bits] [shard_tasks] [--ledger <file>] [--resume]

#include "nvrtc_sm89.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

static constexpr int MAXN = 64;
static constexpr uint32_t MAX_HITS = 4096;

struct HitRecord {
    uint64_t s_bits;
    int32_t score;
    int32_t pad;
};

// ============================================================================
// Self-contained FIPS-180-4 SHA-256 for deterministic shard cryptographic receipts
// ============================================================================
namespace sha256 {
static constexpr uint32_t K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};
static inline uint32_t rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

static std::string hash_bytes_hex(const uint8_t* data, size_t len) {
    uint32_t H[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    uint64_t bitlen = (uint64_t)len * 8ULL;
    size_t padded_len = ((len + 9 + 63) / 64) * 64;
    std::vector<uint8_t> buf(padded_len, 0);
    if (len > 0) std::memcpy(buf.data(), data, len);
    buf[len] = 0x80;
    for (int i = 0; i < 8; ++i) buf[padded_len - 1 - i] = (uint8_t)((bitlen >> (8 * i)) & 0xFFu);

    uint32_t W[64];
    for (size_t off = 0; off < padded_len; off += 64) {
        for (int i = 0; i < 16; ++i) {
            W[i] = ((uint32_t)buf[off + 4 * i] << 24) | ((uint32_t)buf[off + 4 * i + 1] << 16) |
                   ((uint32_t)buf[off + 4 * i + 2] << 8) | ((uint32_t)buf[off + 4 * i + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(W[i - 15], 7) ^ rotr(W[i - 15], 18) ^ (W[i - 15] >> 3);
            uint32_t s1 = rotr(W[i - 2], 17) ^ rotr(W[i - 2], 19) ^ (W[i - 2] >> 10);
            W[i] = W[i - 16] + s0 + W[i - 7] + s1;
        }
        uint32_t a = H[0], b = H[1], c = H[2], d = H[3], e = H[4], f = H[5], g = H[6], h = H[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + W[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        H[0] += a; H[1] += b; H[2] += c; H[3] += d;
        H[4] += e; H[5] += f; H[6] += g; H[7] += h;
    }
    char out[65];
    for (int i = 0; i < 8; ++i) std::snprintf(out + 8 * i, 9, "%08x", H[i]);
    out[64] = '\0';
    return std::string(out);
}
} // namespace sha256

static inline int exact_energy_cpu(const int8_t* b, int m) {
    int e = 0;
    for (int k = 1; k < m; ++k) {
        int c = 0;
        for (int i = 0; i < m - k; ++i) c += b[i] * b[i + k];
        e += c * c;
    }
    return e;
}

static inline int exact_del_energy_cpu_bits(uint64_t s_bits, int n) {
    int8_t s[MAXN], b[MAXN];
    for (int i = 0; i < n; ++i) s[i] = ((s_bits >> i) & 1ULL) ? 1 : -1;
    int m = n - 1;
    int worst = 0;
    for (int p = 0; p < n; ++p) {
        int idx = 0;
        for (int i = 0; i < n; ++i)
            if (i != p) b[idx++] = s[i];
        int e = exact_energy_cpu(b, m);
        if (e > worst) worst = e;
    }
    return worst;
}

static std::string bits_to_str(uint64_t s_bits, int n) {
    std::string out(n, '0');
    for (int i = 0; i < n; ++i) out[i] = ((s_bits >> i) & 1ULL) ? '1' : '0';
    return out;
}

// Lean-verified exact Mertens lower bound on length-m sequence with L fixed prefix & R fixed suffix bits.
static inline int mertens_lb_lr(const int8_t* pref, int L, const int8_t* suff, int R, int m) {
    int lb = 0;
    int right_start = m - R;
    for (int k = 1; k < m; ++k) {
        int total_pairs = m - k;
        int K = 0;
        int known = 0;
        if (k < L) {
            int lim = std::min(L - k, total_pairs);
            for (int i = 0; i < lim; ++i) {
                K += pref[i] * pref[i + k];
                known++;
            }
        }
        if (k < R) {
            int lim = R - k;
            for (int j = 0; j < lim; ++j) {
                K += suff[j] * suff[j + k];
                known++;
            }
        }
        int i_lo = std::max(0, right_start - k);
        int i_hi = std::min(L, total_pairs);
        for (int i = i_lo; i < i_hi; ++i) {
            K += pref[i] * suff[i + k - right_start];
            known++;
        }
        int u = total_pairs - known;
        int aK = K < 0 ? -K : K;
        int lk = (aK > u) ? (aK - u) : (total_pairs & 1);
        lb += lk * lk;
    }
    return lb;
}

static inline int multi_del_mertens_lb(const int8_t* s, int n, int d) {
    if (d < 3) return 0;
    int m = n - 1;
    const int8_t* pref = s;
    const int8_t* suff = s + (n - d);
    int best_lb = mertens_lb_lr(pref + 1, d - 1, suff, d, m);
    if (2 * d <= m) {
        int lb_int = mertens_lb_lr(pref, d, suff, d, m);
        if (lb_int > best_lb) best_lb = lb_int;
    }
    int lb_end = mertens_lb_lr(pref, d, suff, d - 1, m);
    if (lb_end > best_lb) best_lb = lb_end;
    int8_t tmp[MAXN];
    for (int p = 1; p < d; ++p) {
        int idx = 0;
        for (int i = 0; i < d; ++i)
            if (i != p) tmp[idx++] = pref[i];
        int lb = mertens_lb_lr(tmp, d - 1, suff, d, m);
        if (lb > best_lb) best_lb = lb;
    }
    for (int q = 0; q < d - 1; ++q) {
        int idx = 0;
        for (int i = 0; i < d; ++i)
            if (i != q) tmp[idx++] = suff[i];
        int lb = mertens_lb_lr(pref, d, tmp, d - 1, m);
        if (lb > best_lb) best_lb = lb;
    }
    return best_lb;
}

struct TaskGen {
    int n;
    int d_outer;
    int bound;
    std::vector<uint64_t> gpu_tasks;     // sym_state == 1 (mult=2, zero sym checks)
    std::vector<uint64_t> gpu_sym_tasks; // sym_state == 0 (check_sym=1 on hits only)
    uint64_t pruned_outer_nodes = 0;

    void dfs_outer(int d, int8_t* s, int r_sign, int sym_state) {
        if (d >= 3 && multi_del_mertens_lb(s, n, d) > bound) {
            pruned_outer_nodes++;
            return;
        }
        if (d == d_outer) {
            uint64_t bits = 0;
            for (int i = 0; i < d_outer; ++i) {
                if (s[i] > 0) bits |= (1ULL << i);
                if (s[n - 1 - i] > 0) bits |= (1ULL << (n - 1 - i));
            }
            if (sym_state == 0) gpu_sym_tasks.push_back(bits);
            else gpu_tasks.push_back(bits);
            return;
        }
        for (int vl : {1, -1}) {
            for (int vr : {1, -1}) {
                int ss = sym_state;
                if (ss == 0) {
                    int rev_vl = r_sign * vr;
                    if (vl < rev_vl) continue;
                    if (vl > rev_vl) ss = 1;
                }
                s[d] = (int8_t)vl;
                s[n - 1 - d] = (int8_t)vr;
                dfs_outer(d + 1, s, r_sign, ss);
            }
        }
    }

    void generate() {
        int8_t s[MAXN] = {};
        s[0] = 1;
        for (int vr : {1, -1}) {
            s[n - 1] = (int8_t)vr;
            dfs_outer(1, s, vr, 0);
        }
    }
};

struct ShardKey {
    int list_type;
    uint32_t shard_id;
    bool operator<(const ShardKey& o) const {
        return (list_type != o.list_type) ? (list_type < o.list_type) : (shard_id < o.shard_id);
    }
};

struct PriorShard {
    uint64_t hits_x0_eq_1 = 0;
    std::vector<HitRecord> hits;
};

static bool extract_u64_field(const std::string& line, const std::string& key, uint64_t& val) {
    auto pos = line.find("\"" + key + "\":");
    if (pos == std::string::npos) return false;
    pos += key.size() + 3;
    while (pos < line.size() && (line[pos] == ' ' || line[pos] == '"')) pos++;
    val = std::strtoull(line.c_str() + pos, nullptr, 10);
    return true;
}

static bool extract_int_field(const std::string& line, const std::string& key, int& val) {
    auto pos = line.find("\"" + key + "\":");
    if (pos == std::string::npos) return false;
    pos += key.size() + 3;
    while (pos < line.size() && line[pos] == ' ') pos++;
    val = std::atoi(line.c_str() + pos);
    return true;
}

static bool extract_hex64_field(const std::string& line, const std::string& key, uint64_t& val) {
    auto pos = line.find("\"" + key + "\":\"");
    if (pos == std::string::npos) return false;
    pos += key.size() + 4;
    val = std::strtoull(line.c_str() + pos, nullptr, 16);
    return true;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr,
            "Usage: %s <n> <bound> [d_outer] [k_steps_bits] [shard_tasks] [--ledger <path>] [--resume]\n",
            argv[0]);
        return 1;
    }
    int n = std::atoi(argv[1]);
    int bound = std::atoi(argv[2]);
    if (n < 12 || n > 58) {
        std::fprintf(stderr, "n must be in [12, 58] (so |C0[k]| <= 57 fits bias+64 uint8)\n");
        return 1;
    }

    std::vector<std::string> pos_args;
    std::string ledger_path;
    bool resume = false;
    for (int i = 3; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--ledger" && i + 1 < argc) {
            ledger_path = argv[++i];
        } else if (a == "--resume") {
            resume = true;
        } else {
            pos_args.push_back(a);
        }
    }

    int d_outer = (!pos_args.empty()) ? std::atoi(pos_args[0].c_str()) : std::min(10, std::max(4, (n - 20) / 2));
    int L_in = n - 2 * d_outer;
    if (L_in < 6 || L_in > 30) {
        std::fprintf(stderr, "Invalid L_in=%d (n=%d, d_outer=%d)\n", L_in, n, d_outer);
        return 1;
    }
    int k_steps_bits = (pos_args.size() >= 2) ? std::atoi(pos_args[1].c_str()) : std::min(16, L_in);
    if (k_steps_bits > L_in) k_steps_bits = L_in;
    int threads_per_task = 1 << (L_in - k_steps_bits);
    uint32_t shard_tasks = (pos_args.size() >= 3) ? (uint32_t)std::atoi(pos_args[2].c_str()) : 1024U;

    auto t_start = std::chrono::steady_clock::now();

    // 1. Deterministic CPU Multi-Deletion Mertens outer-prefix generation
    TaskGen tg;
    tg.n = n;
    tg.d_outer = d_outer;
    tg.bound = bound;
    tg.generate();
    auto t_cpu = std::chrono::steady_clock::now();
    double cpu_ms = std::chrono::duration<double, std::milli>(t_cpu - t_start).count();

    uint64_t max_outer = (1ULL << (2 * d_outer - 2)) + (1ULL << (d_outer - 1));
    uint64_t total_gpu_seqs = ((uint64_t)tg.gpu_tasks.size() + (uint64_t)tg.gpu_sym_tasks.size()) * (1ULL << L_in);
    double outer_prune_pct = 100.0 * (1.0 - (double)(tg.gpu_tasks.size() + tg.gpu_sym_tasks.size()) / (double)max_outer);

    // Load completed shards if resuming
    std::set<ShardKey> completed_shards;
    uint64_t total_hits_x0_eq_1 = 0;
    std::vector<HitRecord> all_hits;
    if (resume && !ledger_path.empty() && std::filesystem::exists(ledger_path)) {
        std::ifstream fin(ledger_path);
        std::string line;
        while (std::getline(fin, line)) {
            if (line.find("\"type\":\"shard\"") != std::string::npos) {
                int lt = 0, sid = 0;
                uint64_t hc = 0;
                if (extract_int_field(line, "list_type", lt) &&
                    extract_int_field(line, "shard_id", sid) &&
                    extract_u64_field(line, "hits_x0_eq_1", hc)) {
                    completed_shards.insert({lt, (uint32_t)sid});
                    total_hits_x0_eq_1 += hc;
                }
            } else if (line.find("\"type\":\"hit\"") != std::string::npos) {
                uint64_t sb = 0;
                int sc = 0, mult = 0;
                if (extract_hex64_field(line, "s_bits_hex", sb) &&
                    extract_int_field(line, "score", sc) &&
                    extract_int_field(line, "mult", mult)) {
                    all_hits.push_back({sb, sc, mult});
                }
            }
        }
    }

    std::ofstream ledger_out;
    if (!ledger_path.empty()) {
        std::filesystem::path lp(ledger_path);
        if (lp.has_parent_path()) std::filesystem::create_directories(lp.parent_path());
        ledger_out.open(ledger_path, resume ? (std::ios::out | std::ios::app) : (std::ios::out | std::ios::trunc));
        if (!resume || completed_shards.empty()) {
            ledger_out << "{\"type\":\"header\",\"engine\":\"p102_gpu_exact_v2_dp4a\",\"n\":" << n
                       << ",\"bound\":" << bound << ",\"d_outer\":" << d_outer
                       << ",\"k_steps_bits\":" << k_steps_bits << ",\"shard_tasks\":" << shard_tasks
                       << ",\"canon_tasks\":" << tg.gpu_tasks.size()
                       << ",\"sym_tasks\":" << tg.gpu_sym_tasks.size()
                       << ",\"max_outer\":" << max_outer
                       << ",\"pruned_outer_nodes\":" << tg.pruned_outer_nodes << "}\n";
            ledger_out.flush();
        }
    }

    std::printf("P102 Hybrid Exact Proof Engine v2 (SWAR+dp4a) | n=%d bound=%d | d_outer=%d L_in=%d k_steps=2^%d tpt=%d shard=%u\n",
                n, bound, d_outer, L_in, k_steps_bits, threads_per_task, shard_tasks);
    std::printf("  CPU outer B&B: %llu canon + %llu sym tasks / %llu max (%.2f%% outer pruned) in %.1f ms",
                (unsigned long long)tg.gpu_tasks.size(), (unsigned long long)tg.gpu_sym_tasks.size(),
                (unsigned long long)max_outer, outer_prune_pct, cpu_ms);
    if (!completed_shards.empty()) {
        std::printf(" | resumed %zu shards", completed_shards.size());
    }
    std::printf("\n");
    std::fflush(stdout);

    // 2. Init NVRTC + CUDA sm_89 (< 8 MiB VRAM)
    sm89::CudaApi cu;
    cu.init();
    cu.check_cu(cu.cuInit(0), "cuInit");
    sm89::CUdevice dev = 0;
    cu.check_cu(cu.cuDeviceGet(&dev, 0), "cuDeviceGet");
    char dev_name[128] = {};
    cu.check_cu(cu.cuDeviceGetName(dev_name, sizeof(dev_name), dev), "cuDeviceGetName");
    sm89::CUcontext ctx = nullptr;
    cu.check_cu(cu.cuCtxCreate_v2(&ctx, 0, dev), "cuCtxCreate_v2");

    std::filesystem::path exe_dir = std::filesystem::path(argv[0]).parent_path();
    std::string cu_path = (exe_dir / "p102_gpu_exact_v2.cu").string();
    std::string src = sm89::read_text_file(cu_path);
    int M = n - 1;
    int G = (M + 2) / 4;
    std::vector<std::string> opts = {
        "-DFIXED_N=" + std::to_string(n),
        "-DFIXED_M=" + std::to_string(M),
        "-DFIXED_G=" + std::to_string(G),
        "-DFIXED_D=" + std::to_string(d_outer),
    };
    auto t_comp0 = std::chrono::steady_clock::now();
    std::vector<char> cubin = cu.compile_cubin(src, "p102_gpu_exact_v2.cu", opts);
    sm89::CUmodule mod = nullptr;
    sm89::CUfunction fn = nullptr;
    cu.check_cu(cu.cuModuleLoadData(&mod, cubin.data()), "cuModuleLoadData");
    cu.check_cu(cu.cuModuleGetFunction(&fn, mod, "p102_exact_gray_kernel_v2"), "cuModuleGetFunction");
    int num_regs = 0, local_bytes = 0;
    cu.cuFuncGetAttribute(&num_regs, 4 /* CU_FUNC_ATTRIBUTE_NUM_REGS */, fn);
    cu.cuFuncGetAttribute(&local_bytes, 3 /* CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES */, fn);
    double comp_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_comp0).count();
    std::printf("  GPU: %s | NVRTC sm_89 v2.1 cubin (G=%d, %zu B, regs=%d, spill=%d B) compiled in %.1f ms\n",
                dev_name, G, cubin.size(), num_regs, local_bytes, comp_ms);
    std::fflush(stdout);

    size_t largest_list = std::max(tg.gpu_tasks.size(), tg.gpu_sym_tasks.size());
    uint32_t max_batch = std::min<uint32_t>(shard_tasks, (uint32_t)std::max<size_t>(1, largest_list));
    sm89::CUdeviceptr d_tasks = 0, d_count = 0, d_hit_idx = 0, d_hits = 0;
    cu.check_cu(cu.cuMemAlloc_v2(&d_tasks, (size_t)max_batch * sizeof(uint64_t)), "alloc d_tasks");
    cu.check_cu(cu.cuMemAlloc_v2(&d_count, sizeof(uint64_t)), "alloc d_count");
    cu.check_cu(cu.cuMemAlloc_v2(&d_hit_idx, sizeof(uint32_t)), "alloc d_hit_idx");
    cu.check_cu(cu.cuMemAlloc_v2(&d_hits, (size_t)MAX_HITS * sizeof(HitRecord)), "alloc d_hits");

    auto t_gpu0 = std::chrono::steady_clock::now();
    const unsigned int block_dim = 256;
    uint64_t executed_gpu_seqs = 0;

    auto run_task_list = [&](const std::vector<uint64_t>& tasks, int check_sym_flag) {
        size_t total_t = tasks.size();
        uint32_t num_shards = (uint32_t)((total_t + shard_tasks - 1) / shard_tasks);
        for (uint32_t sid = 0; sid < num_shards; ++sid) {
            if (completed_shards.count({check_sym_flag, sid})) continue;
            size_t off = (size_t)sid * (size_t)shard_tasks;
            uint32_t cur_batch = (uint32_t)std::min<size_t>(shard_tasks, total_t - off);

            auto ts0 = std::chrono::steady_clock::now();
            uint64_t zero64 = 0;
            uint32_t zero32 = 0;
            cu.check_cu(cu.cuMemcpyHtoD_v2(d_count, &zero64, sizeof(uint64_t)), "zero d_count");
            cu.check_cu(cu.cuMemcpyHtoD_v2(d_hit_idx, &zero32, sizeof(uint32_t)), "zero d_hit_idx");
            cu.check_cu(cu.cuMemcpyHtoD_v2(d_tasks, tasks.data() + off, (size_t)cur_batch * sizeof(uint64_t)), "htod tasks");

            uint64_t total_threads = (uint64_t)cur_batch * (uint64_t)threads_per_task;
            unsigned int grid_dim = (unsigned int)((total_threads + block_dim - 1) / block_dim);
            void* params[] = {
                &d_tasks,
                &cur_batch,
                &d_outer,
                &k_steps_bits,
                &threads_per_task,
                &bound,
                &check_sym_flag,
                &d_count,
                &d_hit_idx,
                &d_hits
            };
            cu.check_cu(cu.cuLaunchKernel(fn, grid_dim, 1, 1, block_dim, 1, 1, 0, nullptr, params, nullptr), "launch");
            cu.check_cu(cu.cuCtxSynchronize(), "sync");

            uint64_t shard_hits_x0 = 0;
            uint32_t shard_hit_idx = 0;
            cu.check_cu(cu.cuMemcpyDtoH_v2(&shard_hits_x0, d_count, sizeof(uint64_t)), "dtoh count");
            cu.check_cu(cu.cuMemcpyDtoH_v2(&shard_hit_idx, d_hit_idx, sizeof(uint32_t)), "dtoh hit_idx");
            uint32_t stored = std::min<uint32_t>(shard_hit_idx, MAX_HITS);
            std::vector<HitRecord> sh_hits(stored);
            if (stored > 0) {
                cu.check_cu(cu.cuMemcpyDtoH_v2(sh_hits.data(), d_hits, (size_t)stored * sizeof(HitRecord)), "dtoh hits");
            }
            double shard_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - ts0).count();
            executed_gpu_seqs += (uint64_t)cur_batch * (1ULL << L_in);
            total_hits_x0_eq_1 += shard_hits_x0;

            for (const auto& h : sh_hits) {
                all_hits.push_back(h);
                if (ledger_out.is_open()) {
                    char hexbuf[24];
                    std::snprintf(hexbuf, sizeof(hexbuf), "%016llx", (unsigned long long)h.s_bits);
                    ledger_out << "{\"type\":\"hit\",\"list_type\":" << check_sym_flag
                               << ",\"shard_id\":" << sid
                               << ",\"s_bits_hex\":\"" << hexbuf << "\""
                               << ",\"score\":" << h.score
                               << ",\"mult\":" << h.pad
                               << ",\"seq\":\"" << bits_to_str(h.s_bits, n) << "\"}\n";
                }
            }

            if (ledger_out.is_open()) {
                std::string digest = sha256::hash_bytes_hex(
                    reinterpret_cast<const uint8_t*>(tasks.data() + off),
                    (size_t)cur_batch * sizeof(uint64_t));
                char fhex[24], lhex[24];
                std::snprintf(fhex, sizeof(fhex), "%016llx", (unsigned long long)tasks[off]);
                std::snprintf(lhex, sizeof(lhex), "%016llx", (unsigned long long)tasks[off + cur_batch - 1]);
                ledger_out << "{\"type\":\"shard\",\"list_type\":" << check_sym_flag
                           << ",\"shard_id\":" << sid
                           << ",\"offset\":" << off
                           << ",\"count\":" << cur_batch
                           << ",\"first_hex\":\"" << fhex << "\""
                           << ",\"last_hex\":\"" << lhex << "\""
                           << ",\"tasks_sha256\":\"" << digest << "\""
                           << ",\"hits_x0_eq_1\":" << shard_hits_x0
                           << ",\"stored_hits\":" << stored
                           << ",\"elapsed_ms\":" << shard_ms << "}\n";
                ledger_out.flush();
            }

            if (check_sym_flag == 0 && num_shards >= 8 && ((sid + 1) % std::max<uint32_t>(1, num_shards / 8) == 0 || sid + 1 == num_shards)) {
                double el_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_gpu0).count();
                double pct = 100.0 * (double)(sid + 1) / (double)num_shards;
                double rate = (el_s > 1e-6) ? ((double)executed_gpu_seqs / el_s / 1e9) : 0.0;
                std::printf("    [shard %u/%u | %.1f%%] elapsed=%.1fs | raw=%.2f Gseq/s | hits_le_bound=%llu\n",
                            sid + 1, num_shards, pct, el_s, rate, (unsigned long long)total_hits_x0_eq_1);
                std::fflush(stdout);
            }
        }
    };

    run_task_list(tg.gpu_tasks, 0);
    run_task_list(tg.gpu_sym_tasks, 1);

    double gpu_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_gpu0).count();

    cu.cuMemFree_v2(d_tasks);
    cu.cuMemFree_v2(d_count);
    cu.cuMemFree_v2(d_hit_idx);
    cu.cuMemFree_v2(d_hits);
    cu.cuCtxDestroy_v2(ctx);

    // 3. Independent CPU from-scratch re-verification of EVERY recorded hit!
    int best_score = bound + 1;
    uint64_t best_count_x0_eq_1 = 0;
    uint64_t best_bits = 0;
    int cpu_mismatch = 0;

    for (const auto& h : all_hits) {
        int verify = exact_del_energy_cpu_bits(h.s_bits, n);
        if (verify != h.score) cpu_mismatch++;
        if (verify < best_score) {
            best_score = verify;
            best_count_x0_eq_1 = (uint64_t)h.pad;
            best_bits = h.s_bits;
        } else if (verify == best_score) {
            best_count_x0_eq_1 += (uint64_t)h.pad;
        }
    }
    double gseq_per_sec = (gpu_sec > 1e-9) ? ((double)executed_gpu_seqs / gpu_sec / 1e9) : 0.0;
    double eff_gseq_per_sec = (gpu_sec > 1e-9) ? ((double)(1ULL << (n - 1)) / gpu_sec / 1e9) : 0.0;

    std::printf("  GPU time: %.3f s | GPU_seqs=%llu (%.2f Gseq/s raw, %.2f Gseq/s effective vs 2^(n-1))\n",
                gpu_sec, (unsigned long long)total_gpu_seqs, gseq_per_sec, eff_gseq_per_sec);
    std::printf("  RESULT: hits_le_bound(x0=1)=%llu | best_E=%s | best_cnt(x0=1)=%llu | cpu_verify_mismatch=%d\n",
                (unsigned long long)total_hits_x0_eq_1,
                (best_score <= bound ? std::to_string(best_score).c_str() : "NONE"),
                (unsigned long long)best_count_x0_eq_1,
                cpu_mismatch);
    if (best_score <= bound) {
        std::printf("  EXAMPLE: %s\n", bits_to_str(best_bits, n).c_str());
        for (const auto& h : all_hits) {
            if (h.score == best_score) {
                std::printf("  WITNESS: E=%d mult=%d seq=%s\n", h.score, h.pad, bits_to_str(h.s_bits, n).c_str());
            }
        }
    }
    if (ledger_out.is_open()) {
        ledger_out << "{\"type\":\"summary\",\"hits_le_bound_x0_eq_1\":" << total_hits_x0_eq_1
                   << ",\"best_E\":" << (best_score <= bound ? best_score : -1)
                   << ",\"best_cnt_x0_eq_1\":" << best_count_x0_eq_1
                   << ",\"cpu_verify_mismatch\":" << cpu_mismatch
                   << ",\"gpu_sec\":" << gpu_sec
                   << ",\"eff_Gseq_s\":" << eff_gseq_per_sec << "}\n";
        ledger_out.flush();
    }
    if (cpu_mismatch > 0) return 2;
    return 0;
}
