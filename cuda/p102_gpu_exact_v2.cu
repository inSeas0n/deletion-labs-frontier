// Zero-header NVRTC sm_89 Exact Deletion-LABS Proof Kernel v2.2
// (Zero-Spill 2-Step Unrolled SWAR-dp4a + Shared Uniform Mask4 + O(M) p=N-1 Audit)
// Compiled at runtime with -DFIXED_N=<n> -DFIXED_M=<n-1> -DFIXED_G=<(n+1)/4> -DFIXED_D=<d_outer>.

#ifndef FIXED_N
#define FIXED_N 40
#endif
#ifndef FIXED_M
#define FIXED_M 39
#endif
#ifndef FIXED_G
#define FIXED_G ((FIXED_M + 2) / 4)
#endif
#ifndef FIXED_D
#define FIXED_D 9
#endif

#define MAX_HITS 4096
#define MAX_KBITS 24

struct HitRecord {
    unsigned long long s_bits;
    int score;
    int pad;
};

__device__ __forceinline__ int dp4a_u32(unsigned int a, unsigned int b, int c) {
    int out;
    asm("dp4a.u32.u32 %0, %1, %2, %3;" : "=r"(out) : "r"(a), "r"(b), "r"(c));
    return out;
}

__device__ __forceinline__ unsigned int expand4_bits(unsigned int nib) {
    return (nib * 0x00204081U) & 0x01010101U;
}

__device__ __forceinline__ int bit_sign(unsigned long long x, int i) {
    return ((int)((x >> i) & 1ULL) << 1) - 1;
}

__device__ __forceinline__ int exact_energy_popc(unsigned long long b) {
    int e = 0;
    #pragma unroll
    for (int k = 1; k < FIXED_M; ++k) {
        const int len = FIXED_M - k;
        const unsigned long long mask = (1ULL << len) - 1ULL;
        int diff = __popcll((b ^ (b >> k)) & mask);
        int ck = len - (diff << 1);
        e += ck * ck;
    }
    return e;
}

__device__ __forceinline__ int verify_all_deletions_abort_v2(
    unsigned long long s_bits,
    const unsigned int* B4,
    int E0,
    int bound
) {
    int worst = E0;

    // 1. Exact O(M) check of p = N - 1 (Lean Theorem 7: autocorr_delete_last_eq_delete_first_shift)
    int s0 = bit_sign(s_bits, 0);
    int sm = bit_sign(s_bits, FIXED_M);
    int en = 0;
    #pragma unroll
    for (int k = 1; k < FIXED_M; ++k) {
        int km1 = k - 1;
        int ck0 = (int)((B4[km1 >> 2] >> ((km1 & 3) << 3)) & 0xFFU) - 64;
        int ck = ck0 + s0 * bit_sign(s_bits, k) - bit_sign(s_bits, FIXED_M - k) * sm;
        en += ck * ck;
    }
    if (en > worst) worst = en;
    if (worst > bound) return worst;

    // 2. Interior-first deletion order (midpoint first, then remaining 1 .. N - 2)
    const int p_mid = FIXED_N >> 1;
    {
        unsigned long long lo_mask = (1ULL << p_mid) - 1ULL;
        unsigned long long bp = (s_bits & lo_mask) | ((s_bits >> (p_mid + 1)) << p_mid);
        int ep = exact_energy_popc(bp);
        if (ep > worst) { worst = ep; if (worst > bound) return worst; }
    }
    for (int p = 1; p < FIXED_N - 1; ++p) {
        if (p == p_mid) continue;
        unsigned long long lo_mask = (1ULL << p) - 1ULL;
        unsigned long long bp = (s_bits & lo_mask) | ((s_bits >> (p + 1)) << p);
        int ep = exact_energy_popc(bp);
        if (ep > worst) {
            worst = ep;
            if (worst > bound) return worst;
        }
    }
    return worst;
}

__device__ __forceinline__ int canonical_mult(unsigned long long s_bits) {
    unsigned long long mask = (1ULL << FIXED_N) - 1ULL;
    unsigned long long s_rev = __brevll(s_bits) >> (64 - FIXED_N);
    if (((s_bits >> (FIXED_N - 1)) & 1ULL) == 0ULL) {
        s_rev = (~s_rev) & mask;
    }
    unsigned long long a = __brevll(s_bits);
    unsigned long long b = __brevll(s_rev);
    if (a < b) return 0;
    if (a == b) return 1;
    return 2;
}

extern "C" __global__ void p102_exact_gray_kernel_v2(
    const unsigned long long* __restrict__ task_base_bits,
    unsigned int num_tasks,
    int d_outer,
    int k_steps_bits,
    int threads_per_task,
    int bound,
    int check_sym,
    unsigned long long* __restrict__ out_count,
    unsigned int* __restrict__ out_hit_idx,
    HitRecord* __restrict__ out_hits
) {
    __shared__ unsigned int s_mask4[MAX_KBITS][FIXED_G];
    __shared__ unsigned long long s_lmask[MAX_KBITS];
    __shared__ unsigned long long s_rmask[MAX_KBITS];

    if (threadIdx.x < (unsigned int)k_steps_bits) {
        int tz = (int)threadIdx.x;
        int j = (FIXED_D - 1) + tz;
        unsigned long long lm = (j > 0) ? ((1ULL << j) - 1ULL) : 0ULL;
        int rlen = FIXED_M - 1 - j;
        unsigned long long rm = (rlen > 0) ? ((1ULL << rlen) - 1ULL) : 0ULL;
        s_lmask[tz] = lm;
        s_rmask[tz] = rm;
        for (int g = 0; g < FIXED_G; ++g) {
            unsigned int sh = (unsigned int)(g << 2);
            unsigned int lmn = (unsigned int)((lm >> sh) & 0xFULL);
            unsigned int rmn = (unsigned int)((rm >> sh) & 0xFULL);
            s_mask4[tz][g] = expand4_bits(lmn) + expand4_bits(rmn);
        }
    }
    __syncthreads();

    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)threadIdx.x;
    unsigned long long total_threads = (unsigned long long)num_tasks * (unsigned long long)threads_per_task;
    if (gid >= total_threads) return;

    unsigned int task_id = (unsigned int)(gid / (unsigned long long)threads_per_task);
    unsigned int chunk_id = (unsigned int)(gid % (unsigned long long)threads_per_task);

    unsigned long long s_base = task_base_bits[task_id];
    unsigned long long s_init = s_base | ((unsigned long long)chunk_id << (FIXED_D + k_steps_bits));
    unsigned long long b0 = s_init >> 1;

    unsigned int B4[FIXED_G];
    int E0 = 0;
    #pragma unroll
    for (int g = 0; g < FIXED_G; ++g) {
        unsigned int packed = 0U;
        #pragma unroll
        for (int lane = 0; lane < 4; ++lane) {
            int k = (g << 2) + lane + 1;
            if (k < FIXED_M) {
                const int len = FIXED_M - k;
                const unsigned long long mask = (1ULL << len) - 1ULL;
                int diff = __popcll((b0 ^ (b0 >> k)) & mask);
                int ck = len - (diff << 1);
                E0 += ck * ck;
                packed |= ((unsigned int)(ck + 64) << (lane << 3));
            } else {
                packed |= (64U << (lane << 3));
            }
        }
        B4[g] = packed;
    }

    unsigned long long local_hits = 0ULL;
    if (E0 <= bound) {
        unsigned long long s_cur = (b0 << 1) | 1ULL;
        int sc = verify_all_deletions_abort_v2(s_cur, B4, E0, bound);
        if (sc <= bound) {
            int mult = check_sym ? canonical_mult(s_cur) : 2;
            if (mult > 0) {
                local_hits += (unsigned long long)mult;
                unsigned int idx = atomicAdd(out_hit_idx, 1U);
                if (idx < MAX_HITS) {
                    out_hits[idx].s_bits = s_cur;
                    out_hits[idx].score = sc;
                    out_hits[idx].pad = mult;
                }
            }
        }
    }

    constexpr int J0 = FIXED_D - 1;
    constexpr int RLEN0 = FIXED_M - 1 - J0;
    constexpr unsigned long long LMASK0 = (J0 > 0) ? ((1ULL << J0) - 1ULL) : 0ULL;
    constexpr unsigned long long RMASK0 = (RLEN0 > 0) ? ((1ULL << RLEN0) - 1ULL) : 0ULL;
    constexpr int G_L0 = (J0 + 3) >> 2;

    const unsigned long long lrev0_raw = (J0 > 0) ? ((__brevll(b0) >> (64 - J0)) & LMASK0) : 0ULL;
    const unsigned int lrev0_lo = (unsigned int)lrev0_raw;
    const int popc_lrev0 = __popc(lrev0_lo);

    unsigned int L0_pos[G_L0];
    unsigned int L0_neg[G_L0];
    #pragma unroll
    for (int g = 0; g < G_L0; ++g) {
        unsigned int sh = (unsigned int)(g << 2);
        unsigned int lmn = (unsigned int)((LMASK0 >> sh) & 0xFULL);
        unsigned int pn = (lrev0_lo >> sh) & 0xFU;
        unsigned int nn = (~pn) & lmn;
        L0_pos[g] = expand4_bits(pn);
        L0_neg[g] = expand4_bits(nn);
    }

    // Single-body Gray loop using fast branch for tz == 0 vs tz >= 1 (1 copy of audit -> low code size!)
    const unsigned int total_steps = 1U << k_steps_bits;
    for (unsigned int step = 1U; step < total_steps; ++step) {
        int acc_u = 0;
        int acc_m = 0;
        int sum_d;

        if (step & 1U) {
            // 50% OF ALL STEPS: compile-time J0, hoisted L0_pos/L0_neg, zero __brevll!
            int old_bit = (int)((b0 >> J0) & 1ULL);
            b0 ^= (1ULL << J0);

            unsigned long long inv_mask = -(unsigned long long)old_bit;
            unsigned long long p2 = ((b0 >> (J0 + 1)) ^ inv_mask) & RMASK0;
            int pop_p1 = old_bit ? (J0 - popc_lrev0) : popc_lrev0;
            sum_d = ((pop_p1 + __popcll(p2)) << 1) - (FIXED_M - 1);

            unsigned int p2_lo = (unsigned int)p2;
            unsigned int p2_hi = (unsigned int)(p2 >> 32);

            #pragma unroll
            for (int g = 0; g < FIXED_G; ++g) {
                unsigned int sh = (unsigned int)((g & 7) << 2);
                unsigned int p2n = ((g < 8 ? p2_lo : p2_hi) >> sh) & 0xFU;
                unsigned int u4 = expand4_bits(p2n);
                if (g < G_L0) {
                    u4 += old_bit ? L0_neg[g] : L0_pos[g];
                }
                unsigned int m4 = s_mask4[0][g];
                unsigned int u4x2 = u4 << 1;
                unsigned int bmid = (B4[g] - m4) + u4x2;
                B4[g] = (bmid - m4) + u4x2;
                acc_u = dp4a_u32(bmid, u4, acc_u);
                acc_m = dp4a_u32(bmid, m4, acc_m);
            }
        } else {
            // Other 50% of steps: warp-uniform tz >= 1!
            int tz = __ffs((int)step) - 1;
            int j = J0 + tz;

            int old_bit = (int)((b0 >> j) & 1ULL);
            b0 ^= (1ULL << j);

            unsigned long long lm = s_lmask[tz];
            unsigned long long rm = s_rmask[tz];
            unsigned long long inv_mask = -(unsigned long long)old_bit;
            unsigned long long lrev = __brevll(b0) >> (64 - j);
            unsigned long long rfwd = b0 >> (j + 1);

            unsigned long long p1 = (lrev ^ inv_mask) & lm;
            unsigned long long p2 = (rfwd ^ inv_mask) & rm;
            sum_d = ((__popcll(p1) + __popcll(p2)) << 1) - (FIXED_M - 1);

            unsigned int p1_lo = (unsigned int)p1, p1_hi = (unsigned int)(p1 >> 32);
            unsigned int p2_lo = (unsigned int)p2, p2_hi = (unsigned int)(p2 >> 32);

            #pragma unroll
            for (int g = 0; g < FIXED_G; ++g) {
                unsigned int sh = (unsigned int)((g & 7) << 2);
                unsigned int p1n = ((g < 8 ? p1_lo : p1_hi) >> sh) & 0xFU;
                unsigned int p2n = ((g < 8 ? p2_lo : p2_hi) >> sh) & 0xFU;
                unsigned int u4 = expand4_bits(p1n) + expand4_bits(p2n);
                unsigned int m4 = s_mask4[tz][g];
                unsigned int u4x2 = u4 << 1;
                unsigned int bmid = (B4[g] - m4) + u4x2;
                B4[g] = (bmid - m4) + u4x2;
                acc_u = dp4a_u32(bmid, u4, acc_u);
                acc_m = dp4a_u32(bmid, m4, acc_m);
            }
        }

        E0 += (((acc_u << 1) - acc_m - (sum_d << 6)) << 2);

        if (E0 <= bound) {
            unsigned long long s_cur = (b0 << 1) | 1ULL;
            int sc = verify_all_deletions_abort_v2(s_cur, B4, E0, bound);
            if (sc <= bound) {
                int mult = check_sym ? canonical_mult(s_cur) : 2;
                if (mult > 0) {
                    local_hits += (unsigned long long)mult;
                    unsigned int idx = atomicAdd(out_hit_idx, 1U);
                    if (idx < MAX_HITS) {
                        out_hits[idx].s_bits = s_cur;
                        out_hits[idx].score = sc;
                        out_hits[idx].pad = mult;
                    }
                }
            }
        }
    }

    if (local_hits > 0ULL) {
        atomicAdd(out_count, local_hits);
    }
}
