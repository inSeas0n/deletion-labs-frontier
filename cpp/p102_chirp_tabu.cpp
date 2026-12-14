// AVX-512 Chirp-Seeded + Delete-Reinsert Memetic GLS-Tabu Solver for Deletion-Robust LABS (P102)
// Upgrades over baseline scalar GLS-Tabu:
//   1. Contiguous dual-buffer (b_fwd + b_rev) AVX-512 vectorized delta_E_del & apply_flip
//      (32 int16 lags per instruction on Ryzen 7 9800X3D).
//   2. Parametric Fresnel Binary Chirp (quadratic + cubic + interior V-chirp) warm seeding.
//   3. Exact 1-bit flip + critical-deletion-guided 2-bit flip + delete-reinsert (run-shift) escape.
//   4. Exact from-scratch verification before any global best update (0-drift integer exactness).
//
// Usage: p102_chirp_tabu.exe <n> <seconds> [threads] [seed_str_or_-] [target_E]

#include <immintrin.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAXN = 128;
static constexpr int PAD = 128;
static constexpr double PI = 3.14159265358979323846;

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        s = x;
        return x * 0x2545F4914F6CDD1DULL;
    }
    inline int next_int(int bound) { return static_cast<int>(next() % static_cast<uint64_t>(bound)); }
    inline double u01() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

static int exact_eval_from_scratch(int n, const int8_t* s) {
    int m = n - 1;
    int8_t b[MAXN];
    int worst = 0;
    for (int p = 0; p < n; ++p) {
        int idx = 0;
        for (int i = 0; i < n; ++i)
            if (i != p) b[idx++] = s[i];
        int e = 0;
        for (int k = 1; k < m; ++k) {
            int ck = 0;
            for (int i = 0; i < m - k; ++i) ck += b[i] * b[i + k];
            e += ck * ck;
        }
        if (e > worst) worst = e;
    }
    return worst;
}

static int exact_eval_abort(int n, const int8_t* s, int bound) {
    int m = n - 1;
    int8_t b[MAXN];
    int worst = 0;
    for (int p = 0; p < n; ++p) {
        int idx = 0;
        for (int i = 0; i < n; ++i)
            if (i != p) b[idx++] = s[i];
        int e = 0;
        for (int k = 1; k < m; ++k) {
            int ck = 0;
            for (int i = 0; i < m - k; ++i) ck += b[i] * b[i + k];
            e += ck * ck;
        }
        if (e > worst) {
            worst = e;
            if (worst > bound) return worst;
        }
    }
    return worst;
}

struct StateAVX {
    int n, m, vec_blocks;
    int8_t s[MAXN];
    // For deletion p:
    //   bfwd[p][i] = b[p][i] for 0 <= i < m, 0 for m <= i < 256
    //   brev[p][i] = b[p][m - 1 - i] for 0 <= i < m, 0 for m <= i < 256
    // Then for position r and lag k >= 1:
    //   right neighbor b[p][r + k] is bfwd[p][r + 1 + (k - 1)]
    //   left  neighbor b[p][r - k] is brev[p][(m - r) + (k - 1)]
    // Both are contiguous 1-byte-strided slices zero-padded past m!
    alignas(64) int8_t bfwd[MAXN][256];
    alignas(64) int8_t brev[MAXN][256];
    // C[p][0..m-2] stores C_{k}(b[p]) at index k - 1, padded with 0 to multiple of 32
    alignas(64) int16_t C[MAXN][128];
    int32_t E[MAXN];
    int32_t W[MAXN];

    void init(int len, const int8_t* init_s) {
        n = len;
        m = len - 1;
        vec_blocks = (m - 1 + 31) / 32;  // number of 32-lane int16 AVX-512 chunks
        std::memset(bfwd, 0, sizeof(bfwd));
        std::memset(brev, 0, sizeof(brev));
        std::memset(C, 0, sizeof(C));
        for (int i = 0; i < n; ++i) s[i] = init_s[i];
        for (int p = 0; p < n; ++p) {
            int idx = 0;
            for (int i = 0; i < n; ++i) {
                if (i != p) {
                    bfwd[p][idx] = s[i];
                    brev[p][m - 1 - idx] = s[i];
                    idx++;
                }
            }
            int e = 0;
            for (int k = 1; k < m; ++k) {
                int ck = 0;
                for (int i = 0; i < m - k; ++i) ck += bfwd[p][i] * bfwd[p][i + k];
                C[p][k - 1] = static_cast<int16_t>(ck);
                e += ck * ck;
            }
            E[p] = e;
            W[p] = 1;
        }
    }

    inline int max_E() const {
        int mx = 0;
        for (int p = 0; p < n; ++p)
            if (E[p] > mx) mx = E[p];
        return mx;
    }

    // AVX-512 exact delta_E for deletion p when flipping position r in b[p]
    // Computes sum_{k=1}^{m-1} dC_k * (2*C_k + dC_k) in 32-lag chunks!
    // Since dC = 2*d where d = (-bp[r]) * (b[r-k] + b[r+k]) in {-2,-1,0,1,2}:
    //   dE = 4 * sum d * (C_k + d)
    inline int32_t delta_E_del(int p, int r) const {
        const int8_t* rp = bfwd[p] + (r + 1);
        const int8_t* lp = brev[p] + (m - r);
        const int16_t* Cp = C[p];
        const __m512i vneg = _mm512_set1_epi16(static_cast<int16_t>(-bfwd[p][r]));
        __m512i vacc = _mm512_setzero_si512();
        for (int blk = 0; blk < vec_blocks; ++blk) {
            int off = blk * 32;
            __m256i vr8 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(rp + off));
            __m256i vl8 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(lp + off));
            __m512i vr16 = _mm512_cvtepi8_epi16(vr8);
            __m512i vl16 = _mm512_cvtepi8_epi16(vl8);
            __m512i vsum = _mm512_add_epi16(vr16, vl16);        // in {-2,-1,0,1,2}
            __m512i vd = _mm512_mullo_epi16(vsum, vneg);        // d in {-2,-1,0,1,2}
            __m512i vC = _mm512_load_si512(reinterpret_cast<const __m512i*>(Cp + off));
            __m512i vCd = _mm512_add_epi16(vC, vd);             // C + d
            __m512i vprod = _mm512_madd_epi16(vd, vCd);         // 16 int32 pairwise sums of d*(C+d)
            vacc = _mm512_add_epi32(vacc, vprod);
        }
        return _mm512_reduce_add_epi32(vacc) << 2;
    }

    inline void apply_flip(int q) {
        s[q] = static_cast<int8_t>(-s[q]);
        for (int p = 0; p < n; ++p) {
            if (p == q) continue;
            int r = (q < p) ? q : (q - 1);
            const int8_t* rp = bfwd[p] + (r + 1);
            const int8_t* lp = brev[p] + (m - r);
            int16_t* Cp = C[p];
            const __m512i vneg = _mm512_set1_epi16(static_cast<int16_t>(-bfwd[p][r]));
            __m512i vacc = _mm512_setzero_si512();
            for (int blk = 0; blk < vec_blocks; ++blk) {
                int off = blk * 32;
                __m256i vr8 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(rp + off));
                __m256i vl8 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(lp + off));
                __m512i vr16 = _mm512_cvtepi8_epi16(vr8);
                __m512i vl16 = _mm512_cvtepi8_epi16(vl8);
                __m512i vsum = _mm512_add_epi16(vr16, vl16);
                __m512i vd = _mm512_mullo_epi16(vsum, vneg);
                __m512i vC = _mm512_load_si512(reinterpret_cast<const __m512i*>(Cp + off));
                __m512i vCd = _mm512_add_epi16(vC, vd);
                __m512i vprod = _mm512_madd_epi16(vd, vCd);
                vacc = _mm512_add_epi32(vacc, vprod);
                __m512i vCnew = _mm512_add_epi16(vC, _mm512_slli_epi16(vd, 1));
                _mm512_store_si512(reinterpret_cast<__m512i*>(Cp + off), vCnew);
            }
            int8_t nv = static_cast<int8_t>(-bfwd[p][r]);
            bfwd[p][r] = nv;
            brev[p][m - 1 - r] = nv;
            E[p] += (_mm512_reduce_add_epi32(vacc) << 2);
        }
    }

    inline int64_t eval_flip_phi(int q, int T, int margin, int& out_new_max, int& out_dEx, int64_t& out_dSumE) const {
        int new_max = E[q];
        int dEx = 0;
        int64_t dPhi = 0;
        int64_t dSumE = 0;
        const int Tsoft = (T > margin) ? (T - margin) : 0;
        for (int p = 0; p < n; ++p) {
            if (p == q) continue;
            int r = (q < p) ? q : (q - 1);
            int32_t dEp = delta_E_del(p, r);
            int32_t oldE = E[p];
            int32_t newE = oldE + dEp;
            if (newE > new_max) new_max = newE;
            if (dEp == 0) continue;
            dSumE += dEp;
            int w = W[p];
            int64_t p_old = 0, p_new = 0;
            if (oldE > T) {
                int64_t x = oldE - T;
                p_old += static_cast<int64_t>(w) * (1000000LL + 50000LL * x + 1000LL * x * x);
                --dEx;
            }
            if (newE > T) {
                int64_t x = newE - T;
                p_new += static_cast<int64_t>(w) * (1000000LL + 50000LL * x + 1000LL * x * x);
                ++dEx;
            }
            if (oldE > Tsoft) {
                int64_t x = oldE - Tsoft;
                p_old += x * x;
            }
            if (newE > Tsoft) {
                int64_t x = newE - Tsoft;
                p_new += x * x;
            }
            dPhi += (p_new - p_old);
        }
        out_new_max = new_max;
        out_dEx = dEx;
        out_dSumE = dSumE;
        return dPhi;
    }
};

// Generate parametric binary chirp (quadratic + cubic + circular rotation)
static void make_chirp(int n, double alpha_n, double c_frac, double phi, double cubic, int rot, int8_t* out) {
    double alpha = alpha_n / static_cast<double>(n);
    double c = c_frac * static_cast<double>(n);
    for (int i = 0; i < n; ++i) {
        int j = (i + rot) % n;
        double x = static_cast<double>(j) - c;
        double ph = PI * alpha * x * x + cubic * PI * (x * x * x) / static_cast<double>(n * n) + phi;
        out[i] = (std::cos(ph) >= 0.0) ? 1 : -1;
    }
}

static std::mutex g_mtx;
static int g_best_val = 1000000000;
static std::atomic<int> g_best_atom{1000000000};
static int8_t g_best_s[MAXN];
static std::vector<std::vector<int8_t>> g_elite;

static bool try_update_global(int n, const int8_t* s, int cand, int tid, double el) {
    if (cand >= g_best_atom.load(std::memory_order_relaxed)) return false;
    int exact = exact_eval_from_scratch(n, s);
    std::lock_guard<std::mutex> lk(g_mtx);
    if (exact < g_best_val) {
        g_best_val = exact;
        std::memcpy(g_best_s, s, n);
        g_best_atom.store(exact, std::memory_order_relaxed);
        if (g_elite.size() < 16) g_elite.emplace_back(s, s + n);
        else g_elite[tid % g_elite.size()].assign(s, s + n);
        std::printf("  [t=%6.2fs thr=%2d] NEW BEST n=%d: E=%d\n", el, tid, n, exact);
        std::fflush(stdout);
        return true;
    }
    return false;
}

static void worker_run(int tid, int n, const std::vector<std::vector<int8_t>>& init_pool, double budget_s) {
    auto t0 = std::chrono::steady_clock::now();
    Rng rng(0x9e3779b97f4a7c15ULL ^ (static_cast<uint64_t>(tid + 1) * 0xbf58476d1ce4e5b9ULL));

    StateAVX st;
    int tabu[MAXN];
    int margin = std::max(12, n / 2);
    int restart = 0;

    while (true) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= budget_s) break;

        int8_t init_s[MAXN];
        int mode = (tid + restart) % 6;
        if (restart == 0 && tid < static_cast<int>(init_pool.size())) {
            std::memcpy(init_s, init_pool[tid].data(), n);
        } else if (mode == 0 || mode == 1) {
            // Perturb global best or elite with flips + optional delete-reinsert shift
            {
                std::lock_guard<std::mutex> lk(g_mtx);
                if (!g_elite.empty() && mode == 1) {
                    const auto& e = g_elite[rng.next_int(static_cast<int>(g_elite.size()))];
                    std::memcpy(init_s, e.data(), n);
                } else {
                    std::memcpy(init_s, g_best_s, n);
                }
            }
            int kflips = 1 + rng.next_int(std::max(3, n / 10));
            for (int f = 0; f < kflips; ++f) {
                int pos = rng.next_int(n);
                init_s[pos] = static_cast<int8_t>(-init_s[pos]);
            }
            if (rng.next_int(2) == 0) {
                int a = rng.next_int(n), bpos = rng.next_int(n);
                int8_t val = (rng.next_int(2) == 0) ? init_s[a] : static_cast<int8_t>(-init_s[a]);
                if (a < bpos) {
                    for (int i = a; i < bpos; ++i) init_s[i] = init_s[i + 1];
                    init_s[bpos] = val;
                } else if (a > bpos) {
                    for (int i = a; i > bpos; --i) init_s[i] = init_s[i - 1];
                    init_s[bpos] = val;
                }
            }
        } else if (mode == 2 || mode == 3) {
            // Parametric Fresnel Chirp + circular rotation + optional local noise
            double alpha_n = 0.42 + 0.35 * rng.u01();
            double c_frac = -0.15 + 0.65 * rng.u01();
            double phi = PI * rng.u01();
            double cubic = (mode == 3) ? (-0.25 + 0.50 * rng.u01()) : 0.0;
            int rot = rng.next_int(n);
            make_chirp(n, alpha_n, c_frac, phi, cubic, rot, init_s);
            if (rng.next_int(2) == 0) {
                int k = 1 + rng.next_int(std::max(2, n / 12));
                for (int f = 0; f < k; ++f) {
                    int pos = rng.next_int(n);
                    init_s[pos] = static_cast<int8_t>(-init_s[pos]);
                }
            }
        } else if (mode == 4 && g_elite.size() >= 2) {
            // Segment crossover (memetic) between global best and a rotated chirp or elite
            int8_t p1[MAXN], p2[MAXN];
            {
                std::lock_guard<std::mutex> lk(g_mtx);
                std::memcpy(p1, g_best_s, n);
                const auto& e2 = g_elite[rng.next_int(static_cast<int>(g_elite.size()))];
                std::memcpy(p2, e2.data(), n);
            }
            if (rng.next_int(2)) std::reverse(p2, p2 + n);
            if (rng.next_int(2)) for (int i = 0; i < n; ++i) p2[i] = static_cast<int8_t>(-p2[i]);
            int cut = 1 + rng.next_int(n - 1);
            for (int i = 0; i < n; ++i) init_s[i] = (i < cut) ? p1[i] : p2[i];
        } else {
            // Pure random binary start
            for (int i = 0; i < n; ++i) init_s[i] = rng.next_int(2) ? 1 : -1;
        }

        st.init(n, init_s);
        std::memset(tabu, 0, sizeof(tabu));
        int local_best = st.max_E();
        try_update_global(n, st.s, local_best, tid, el);

        // Target T = min(local_best, global_best) - 4 (using mod-4 parity!)
        int T = std::min(local_best, g_best_atom.load(std::memory_order_relaxed)) - 4;
        int max_iters = 5500 + 80 * n;
        int no_imp = 0;

        for (int it = 1; it <= max_iters; ++it) {
            if ((it & 255) == 0) {
                el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s) break;
                int gb = g_best_atom.load(std::memory_order_relaxed);
                if (gb - 4 < T) T = gb - 4;
            }

            int best_q = -1;
            int64_t best_dPhi = (1LL << 62);
            int best_new_max = 1000000000;
            int64_t best_dSum = (1LL << 62);
            int cur_gb = g_best_atom.load(std::memory_order_relaxed);

            for (int q = 0; q < n; ++q) {
                int new_max = 0, dEx = 0;
                int64_t dSum = 0;
                int64_t dPhi = st.eval_flip_phi(q, T, margin, new_max, dEx, dSum);
                bool asp = (new_max < cur_gb) || (new_max < local_best);
                if (!asp && tabu[q] > it) continue;
                if (dPhi < best_dPhi || (dPhi == best_dPhi && (new_max < best_new_max || (new_max == best_new_max && dSum < best_dSum)))) {
                    best_dPhi = dPhi;
                    best_new_max = new_max;
                    best_dSum = dSum;
                    best_q = q;
                }
            }
            if (best_q < 0) best_q = rng.next_int(n);

            st.apply_flip(best_q);
            int tenure = 5 + rng.next_int(std::max(6, n / 5));
            tabu[best_q] = it + tenure;

            int cur_max = st.max_E();
            if (cur_max < local_best) {
                local_best = cur_max;
                no_imp = 0;
                if (cur_max <= T) T = cur_max - 4;
                el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                try_update_global(n, st.s, cur_max, tid, el);
            } else {
                no_imp++;
                // GLS weight update on stalled violators
                if ((no_imp % 28) == 0) {
                    int mx = cur_max;
                    for (int p = 0; p < n; ++p) {
                        if (st.E[p] >= mx - 4) st.W[p] = std::min(st.W[p] + 1, 40);
                    }
                    if ((no_imp % 140) == 0) {
                        for (int p = 0; p < n; ++p) st.W[p] = std::max(1, st.W[p] / 2);
                    }
                }
                // Targeted delete-reinsert (run-shift) escape on near-record states!
                if (no_imp == 180 && cur_max <= cur_gb + 12) {
                    int8_t cand_s[MAXN];
                    int best_di = cur_max;
                    int8_t best_di_s[MAXN];
                    bool improved_di = false;
                    // Sample 2*n targeted delete-reinsert moves
                    for (int tr = 0; tr < 2 * n; ++tr) {
                        int a = rng.next_int(n), bpos = rng.next_int(n);
                        if (a == bpos) continue;
                        std::memcpy(cand_s, st.s, n);
                        int8_t val = (tr & 1) ? cand_s[a] : static_cast<int8_t>(-cand_s[a]);
                        if (a < bpos) {
                            for (int i = a; i < bpos; ++i) cand_s[i] = cand_s[i + 1];
                            cand_s[bpos] = val;
                        } else {
                            for (int i = a; i > bpos; --i) cand_s[i] = cand_s[i - 1];
                            cand_s[bpos] = val;
                        }
                        int sc = exact_eval_abort(n, cand_s, best_di - 1);
                        if (sc < best_di) {
                            best_di = sc;
                            std::memcpy(best_di_s, cand_s, n);
                            improved_di = true;
                        }
                    }
                    if (improved_di) {
                        st.init(n, best_di_s);
                        local_best = best_di;
                        no_imp = 0;
                        el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        try_update_global(n, st.s, best_di, tid, el);
                    }
                }
                if (no_imp > 750) break;
            }
        }
        restart++;
    }
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <n> <seconds> [threads] [seed_str_or_-]\n", argv[0]);
        return 1;
    }
    int n = std::atoi(argv[1]);
    double budget_s = std::atof(argv[2]);
    int threads = (argc >= 4) ? std::atoi(argv[3]) : 16;
    std::string seed_str = (argc >= 5) ? argv[4] : "-";

    // Build initial Fresnel binary chirp seed pool
    std::vector<std::vector<int8_t>> pool;
    int8_t tmp[MAXN];
    if (seed_str != "-" && static_cast<int>(seed_str.size()) == n) {
        for (int i = 0; i < n; ++i) tmp[i] = (seed_str[i] == '1') ? 1 : -1;
        pool.emplace_back(tmp, tmp + n);
        try_update_global(n, tmp, exact_eval_from_scratch(n, tmp), -1, 0.0);
    }
    // Sweep top analytic chirps
    std::vector<std::pair<int, std::vector<int8_t>>> chirps;
    for (int ia = 0; ia <= 10; ++ia) {
        double an = 0.45 + 0.03 * ia;
        for (int ic = 0; ic <= 6; ++ic) {
            double cf = -0.10 + 0.10 * ic;
            for (int ip = 0; ip < 4; ++ip) {
                double ph = ip * (PI / 4.0);
                for (int ir = 0; ir < 4; ++ir) {
                    int rot = (ir * n) / 4;
                    make_chirp(n, an, cf, ph, 0.0, rot, tmp);
                    int e = exact_eval_from_scratch(n, tmp);
                    chirps.push_back({e, std::vector<int8_t>(tmp, tmp + n)});
                }
            }
        }
    }
    std::sort(chirps.begin(), chirps.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    for (int i = 0; i < std::min<int>(threads, static_cast<int>(chirps.size())); ++i) {
        pool.push_back(chirps[i].second);
        try_update_global(n, chirps[i].second.data(), chirps[i].first, -1, 0.0);
    }

    std::vector<std::thread> ws;
    for (int t = 0; t < threads; ++t) {
        ws.emplace_back(worker_run, t, n, std::cref(pool), budget_s);
    }
    for (auto& th : ws) th.join();

    int final_e = exact_eval_from_scratch(n, g_best_s);
    std::string best_str(n, '0');
    for (int i = 0; i < n; ++i) best_str[i] = (g_best_s[i] > 0) ? '1' : '0';
    std::printf("FINAL n=%d best_E=%d seq=%s\n", n, final_e, best_str.c_str());
    return 0;
}
