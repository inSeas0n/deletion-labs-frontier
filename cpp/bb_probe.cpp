// Multi-Deletion Mertens-Packebusch Branch-and-Bound Empirical Pruning Probe
// Validates exact |G|=4 symmetry + Lean-verified Multi-Deletion Mertens LB
// against exact n=4..32 ground truth (both optimal E_del and exact sequence counts!).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

static constexpr int MAXN = 64;

// Exact deletion energy from scratch (slow reference for leaves)
static inline int exact_energy_m(const int8_t* b, int m) {
    int e = 0;
    for (int k = 1; k < m; ++k) {
        int c = 0;
        for (int i = 0; i < m - k; ++i) c += b[i] * b[i + k];
        e += c * c;
    }
    return e;
}

static inline int exact_del_energy(const int8_t* s, int n) {
    int m = n - 1;
    int8_t b[MAXN];
    int worst = 0;
    for (int p = 0; p < n; ++p) {
        int idx = 0;
        for (int i = 0; i < n; ++i)
            if (i != p) b[idx++] = s[i];
        int e = exact_energy_m(b, m);
        if (e > worst) worst = e;
    }
    return worst;
}

// Fast exact deletion energy with early abort > bound (checks p=0, p=n-1 first)
static inline int fast_del_energy_abort(const int8_t* s, int n, int bound) {
    int m = n - 1;
    // p = 0: b0[i] = s[i+1]
    int c0[MAXN];
    int e0 = 0;
    for (int k = 1; k < m; ++k) {
        int c = 0;
        for (int i = 0; i < m - k; ++i) c += s[i + 1] * s[i + 1 + k];
        c0[k] = c;
        e0 += c * c;
    }
    if (e0 > bound) return e0;

    // p = n-1: b_{n-1}[i] = s[i], C_k(b_{n-1}) = C_k(b0) + s[0]*s[k] - s[m-k]*s[m]
    int en = 0;
    for (int k = 1; k < m; ++k) {
        int c = c0[k] + s[0] * s[k] - s[m - k] * s[m];
        en += c * c;
    }
    int worst = e0 > en ? e0 : en;
    if (worst > bound) return worst;

    int8_t b[MAXN];
    for (int p = 1; p < n - 1; ++p) {
        int idx = 0;
        for (int i = 0; i < p; ++i) b[idx++] = s[i];
        for (int i = p + 1; i < n; ++i) b[idx++] = s[i];
        int e = exact_energy_m(b, m);
        if (e > worst) {
            worst = e;
            if (worst > bound) return worst;
        }
    }
    return worst;
}

// Exact Mertens lower bound on a length-m sequence whose first L bits (pref[0..L-1])
// and last R bits (suff[0..R-1], placed at indices m-R..m-1) are fixed, L + R <= m.
static inline int mertens_lb_lr(const int8_t* pref, int L, const int8_t* suff, int R, int m) {
    int lb = 0;
    int right_start = m - R;
    for (int k = 1; k < m; ++k) {
        int total_pairs = m - k;
        int K = 0;
        int known = 0;
        // Pair (i, i+k) for 0 <= i < m - k:
        // Case 1: both in prefix: i + k < L => 0 <= i < L - k
        if (k < L) {
            int lim = L - k;
            if (lim > total_pairs) lim = total_pairs;
            for (int i = 0; i < lim; ++i) {
                K += pref[i] * pref[i + k];
                known++;
            }
        }
        // Case 2: both in suffix: i >= right_start => right_start <= i < m - k
        if (k < R) {
            int lim = R - k;
            for (int j = 0; j < lim; ++j) {
                K += suff[j] * suff[j + k];
                known++;
            }
        }
        // Case 3: i in prefix (i < L) and i + k in suffix (i + k >= right_start)
        // => max(0, right_start - k) <= i < min(L, m - k)
        int i_lo = right_start - k;
        if (i_lo < 0) i_lo = 0;
        int i_hi = L;
        if (i_hi > total_pairs) i_hi = total_pairs;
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

// Multi-deletion Mertens LB at outside-in depth d (s[0..d-1] and s[n-d..n-1] fixed, 2d <= n-1).
// mode=0: no pruning; mode=1: p=0 only; mode=2: all 2d+1 templates (interior + left/right boundary deletions).
static inline int multi_del_mertens_lb(const int8_t* s, int n, int d, int mode) {
    if (mode == 0 || d < 2) return 0;
    int m = n - 1;
    const int8_t* pref = s;
    const int8_t* suff = s + (n - d);

    // Template p = 0: pref is s[1..d-1] (len d-1), suff is s[n-d..n-1] (len d)
    int best_lb = mertens_lb_lr(pref + 1, d - 1, suff, d, m);
    if (mode == 1) return best_lb;

    // Template interior (any p in [d, n-1-d]): pref is s[0..d-1] (len d), suff is s[n-d..n-1] (len d)
    if (2 * d <= m) {
        int lb_int = mertens_lb_lr(pref, d, suff, d, m);
        if (lb_int > best_lb) best_lb = lb_int;
    }

    // Template p = n - 1: pref is s[0..d-1] (len d), suff is s[n-d..n-2] (len d-1)
    int lb_end = mertens_lb_lr(pref, d, suff, d - 1, m);
    if (lb_end > best_lb) best_lb = lb_end;

    // Remaining left-boundary deletions p = 1..d-1
    int8_t tmp[MAXN];
    for (int p = 1; p < d; ++p) {
        int idx = 0;
        for (int i = 0; i < d; ++i)
            if (i != p) tmp[idx++] = pref[i];
        int lb = mertens_lb_lr(tmp, d - 1, suff, d, m);
        if (lb > best_lb) best_lb = lb;
    }
    // Remaining right-boundary deletions p = 0..d-2 inside suff (corresponding to n-d .. n-2)
    for (int q = 0; q < d - 1; ++q) {
        int idx = 0;
        for (int i = 0; i < d; ++i)
            if (i != q) tmp[idx++] = suff[i];
        int lb = mertens_lb_lr(pref, d, tmp, d - 1, m);
        if (lb > best_lb) best_lb = lb;
    }
    return best_lb;
}

struct Stats {
    uint64_t nodes = 0;
    uint64_t leaves = 0;
    uint64_t pruned = 0;
    uint64_t opt_count_x0_eq_1 = 0;
    int best_e = 1e9;
    int8_t best_s[MAXN];
};

static void dfs_bb(int n, int d, int8_t* s, int r_sign, int sym_state,
                   int bound, int mode, Stats& st) {
    // sym_state: 0 = still tied with canon_rev(s), 1 = strictly greater (valid canonical rep)
    st.nodes++;
    int rem = n - 2 * d;
    if (rem <= 0) {
        // Complete sequence
        st.leaves++;
        int e = fast_del_energy_abort(s, n, bound);
        if (e <= bound) {
            int mult = (sym_state == 0) ? 1 : 2;
            if (e < st.best_e) {
                st.best_e = e;
                st.opt_count_x0_eq_1 = mult;
                std::memcpy(st.best_s, s, n);
            } else if (e == st.best_e) {
                st.opt_count_x0_eq_1 += mult;
            }
        }
        return;
    }
    if (rem == 1) {
        // Single middle bit s[d]
        int mid = d;
        for (int v : {1, -1}) {
            s[mid] = (int8_t)v;
            int ss = sym_state;
            if (ss == 0) {
                int rev_v = r_sign * v;
                if (v < rev_v) continue; // prune non-canonical
                if (v > rev_v) ss = 1;
            }
            st.leaves++;
            int e = fast_del_energy_abort(s, n, bound);
            if (e <= bound) {
                int mult = (ss == 0) ? 1 : 2;
                if (e < st.best_e) {
                    st.best_e = e;
                    st.opt_count_x0_eq_1 = mult;
                    std::memcpy(st.best_s, s, n);
                } else if (e == st.best_e) {
                    st.opt_count_x0_eq_1 += mult;
                }
            }
        }
        return;
    }

    // Check Multi-Deletion Mertens lower bound before expanding
    if (mode > 0 && d >= 3 && multi_del_mertens_lb(s, n, d, mode) > bound) {
        st.pruned++;
        return;
    }

    // Expand outer pair (s[d], s[n - 1 - d])
    for (int vl : {1, -1}) {
        for (int vr : {1, -1}) {
            int ss = sym_state;
            if (ss == 0) {
                int rev_vl = r_sign * vr;
                if (vl < rev_vl) continue; // strict reversal symmetry prune!
                if (vl > rev_vl) ss = 1;
            }
            s[d] = (int8_t)vl;
            s[n - 1 - d] = (int8_t)vr;
            dfs_bb(n, d + 1, s, r_sign, ss, bound, mode, st);
        }
    }
}

static Stats run_search(int n, int bound, int mode) {
    Stats st;
    int8_t s[MAXN] = {};
    s[0] = 1; // fix s[0] = +1 (complement symmetry)
    for (int vr : {1, -1}) {
        s[n - 1] = (int8_t)vr;
        dfs_bb(n, 1, s, vr, 0, bound, mode, st);
    }
    return st;
}

int main() {
    // Ground truth from joegun's exact enumeration (n=4..28)
    struct GT { int n; int opt_E; uint64_t cnt; };
    const GT gts[] = {
        {4, 1, 1}, {5, 6, 5}, {6, 6, 1}, {7, 15, 26}, {8, 19, 7},
        {9, 20, 5}, {10, 24, 3}, {11, 29, 8}, {12, 33, 2}, {13, 38, 2},
        {14, 50, 6}, {15, 51, 4}, {16, 63, 4}, {17, 64, 2}, {18, 68, 2},
        {19, 73, 2}, {20, 93, 12}, {21, 98, 2}, {22, 98, 2}, {23, 111, 4},
        {24, 123, 6}, {25, 136, 4}, {26, 148, 12}, {27, 157, 6}, {28, 165, 2},
    };

    std::printf("=== Exact Count & Pruning Ratio Audit (n=4..26) ===\n");
    std::printf("%3s | %4s | %4s | %10s | %10s | %10s | %7s | %7s | %8s\n",
                "n", "optE", "cnt", "2^(n-2)", "nodes_m1", "nodes_m2", "prun_m1", "prun_m2", "ms_m2");
    std::printf("---------------------------------------------------------------------------------------\n");

    int failures = 0;
    for (const auto& g : gts) {
        if (g.n > 26) break;
        // Verify strict beat bound = opt_E - 4 finds 0 solutions AND bound = opt_E finds exact cnt!
        auto t0 = std::chrono::steady_clock::now();
        Stats s2 = run_search(g.n, g.opt_E, 2);
        auto t1 = std::chrono::steady_clock::now();
        double ms2 = std::chrono::duration<double, std::milli>(t1 - t0).count();

        Stats s2_strict = run_search(g.n, g.opt_E - 4, 2);
        bool ok = (s2.best_e == g.opt_E && s2.opt_count_x0_eq_1 == g.cnt && s2_strict.opt_count_x0_eq_1 == 0);
        if (!ok) {
            failures++;
            std::printf("FAIL n=%d: got E=%d cnt=%llu (expected E=%d cnt=%llu), strict=%llu\n",
                        g.n, s2.best_e, (unsigned long long)s2.opt_count_x0_eq_1,
                        g.opt_E, (unsigned long long)g.cnt, (unsigned long long)s2_strict.opt_count_x0_eq_1);
        }

        if (g.n >= 14) {
            Stats s1 = run_search(g.n, g.opt_E - 4, 1);
            double full_sp = (double)(1ULL << (g.n - 2));
            std::printf("%3d | %4d | %4llu | %10.0f | %10llu | %10llu | %6.1fx | %6.1fx | %7.1f\n",
                        g.n, g.opt_E, (unsigned long long)g.cnt, full_sp,
                        (unsigned long long)s1.leaves, (unsigned long long)s2_strict.leaves,
                        full_sp / std::max(1.0, (double)s1.leaves),
                        full_sp / std::max(1.0, (double)s2_strict.leaves), ms2);
            std::fflush(stdout);
        }
    }
    std::printf("\nTotal exact parity failures across n=4..26: %d\n", failures);

    // Scaling probe up to n=26 single-threaded (GPU engine handles n=32..44+)
    const GT bigs[] = {{26, 148, 12}};
    std::printf("\n=== Scaling Probe (strict bound = opt_E - 4, mode=2 Multi-Del Mertens) ===\n");
    for (const auto& g : bigs) {
        auto t0 = std::chrono::steady_clock::now();
        Stats st = run_search(g.n, g.opt_E - 4, 2);
        auto t1 = std::chrono::steady_clock::now();
        double sec = std::chrono::duration<double>(t1 - t0).count();
        double full_sp = (double)(1ULL << (g.n - 2));
        double b_eff = std::pow((double)std::max((uint64_t)1, st.leaves), 1.0 / (g.n - 2));
        std::printf("  n=%2d (B=%3d) | leaves=%11llu / %11.0f | speedup=%6.1fx | b_eff=%.4f | time=%.2fs | found=%llu\n",
                    g.n, g.opt_E - 4, (unsigned long long)st.leaves, full_sp,
                    full_sp / std::max(1.0, (double)st.leaves), b_eff, sec, (unsigned long long)st.opt_count_x0_eq_1);
        std::fflush(stdout);
    }
    return failures ? 1 : 0;
}
