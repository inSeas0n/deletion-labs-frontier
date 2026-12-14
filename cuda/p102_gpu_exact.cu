// Zero-header NVRTC sm_89 Exact Deletion-LABS Proof Kernel (Zero-Spill Register-Resident)
// Compiled at runtime with -DFIXED_N=<n> -DFIXED_M=<n-1> so C0[1..FIXED_M-1] lives 100%
// in the GPU register file (0 local-memory spills) using __brevll bit-sliced lag deltas!

#ifndef FIXED_N
#define FIXED_N 40
#endif
#ifndef FIXED_M
#define FIXED_M 39
#endif

#define MAX_HITS 4096

struct HitRecord {
    unsigned long long s_bits;
    int score;
    int pad;
};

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

__device__ __forceinline__ int verify_all_deletions_abort(
    unsigned long long s_bits,
    const int* C0,
    int E0,
    int bound
) {
    int worst = E0;
    // Exact O(M) check of p = N - 1: C_k(b_{N-1}) = C_k(b0) + s[0]*s[k] - s[M-k]*s[M]
    int s0 = bit_sign(s_bits, 0);
    int sm = bit_sign(s_bits, FIXED_M);
    int en = 0;
    #pragma unroll
    for (int k = 1; k < FIXED_M; ++k) {
        int ck = C0[k] + s0 * bit_sign(s_bits, k) - bit_sign(s_bits, FIXED_M - k) * sm;
        en += ck * ck;
    }
    if (en > worst) worst = en;
    if (worst > bound) return worst;

    // Check remaining deletions p = 1 .. N - 2 via exact 64-bit popc (early abort on > bound)
    for (int p = 1; p < FIXED_N - 1; ++p) {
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
    // s[0] == 1. canon_rev(s) = s^R if s[N-1] == 1 else ~s^R.
    unsigned long long mask = (1ULL << FIXED_N) - 1ULL;
    unsigned long long s_rev = __brevll(s_bits) >> (64 - FIXED_N);
    if (((s_bits >> (FIXED_N - 1)) & 1ULL) == 0ULL) {
        s_rev = (~s_rev) & mask;
    }
    // Lexicographic compare from index 0..N-1: __brevll places bit 0 at MSB!
    unsigned long long a = __brevll(s_bits);
    unsigned long long b = __brevll(s_rev);
    if (a < b) return 0;      // non-canonical representative
    if (a == b) return 1;     // palindrome or anti-palindrome
    return 2;                 // distinct canonical pair
}

extern "C" __global__ void p102_exact_gray_kernel(
    const unsigned long long* __restrict__ task_base_bits,
    unsigned int num_tasks,
    int d_outer,
    int k_steps_bits,     // each thread runs 2^k_steps_bits Gray steps on bits [d_outer .. d_outer + k_steps_bits - 1]
    int threads_per_task, // = 2^(L_in - k_steps_bits)
    int bound,
    int check_sym,        // 0 => strictly sym_state=1 (mult=2), 1 => sym_state=0 (check canonical_mult on hits)
    unsigned long long* __restrict__ out_count,
    unsigned int* __restrict__ out_hit_idx,
    HitRecord* __restrict__ out_hits
) {
    unsigned long long gid = (unsigned long long)blockIdx.x * (unsigned long long)blockDim.x + (unsigned long long)threadIdx.x;
    unsigned long long total_threads = (unsigned long long)num_tasks * (unsigned long long)threads_per_task;
    if (gid >= total_threads) return;

    unsigned int task_id = (unsigned int)(gid / (unsigned long long)threads_per_task);
    unsigned int chunk_id = (unsigned int)(gid % (unsigned long long)threads_per_task);

    unsigned long long s_base = task_base_bits[task_id];
    unsigned long long s_init = s_base | ((unsigned long long)chunk_id << (d_outer + k_steps_bits));
    int gray_shift = d_outer - 1;
    unsigned long long b0 = s_init >> 1;

    int C0[FIXED_M];
    C0[0] = 0;
    int E0 = 0;
    #pragma unroll
    for (int k = 1; k < FIXED_M; ++k) {
        const int len = FIXED_M - k;
        const unsigned long long mask = (1ULL << len) - 1ULL;
        int diff = __popcll((b0 ^ (b0 >> k)) & mask);
        int ck = len - (diff << 1);
        C0[k] = ck;
        E0 += ck * ck;
    }

    unsigned long long local_hits = 0ULL;

    if (E0 <= bound) {
        unsigned long long s_cur = (b0 << 1) | 1ULL;
        int sc = verify_all_deletions_abort(s_cur, C0, E0, bound);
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

    unsigned int total_steps = 1U << k_steps_bits;
    for (unsigned int step = 1U; step < total_steps; ++step) {
        int tz = __ffs((int)step) - 1;
        int j = gray_shift + tz;

        int old_bit = (int)((b0 >> j) & 1ULL);
        b0 ^= (1ULL << j);

        // Bit-sliced left (reversed) and right (forward) neighbor masks around j:
        // Bit (k - 1) corresponds to lag k in 1 .. FIXED_M - 1!
        unsigned long long lmask = (j > 0) ? ((1ULL << j) - 1ULL) : 0ULL;
        int rlen = FIXED_M - 1 - j;
        unsigned long long rmask = (rlen > 0) ? ((1ULL << rlen) - 1ULL) : 0ULL;
        unsigned long long lrev = (j > 0) ? (__brevll(b0) >> (64 - j)) : 0ULL;
        unsigned long long rfwd = (rlen > 0) ? (b0 >> (j + 1)) : 0ULL;

        // If old_bit == 1 (delta_y = -2), negate all neighbor contributions by swapping pos/neg masks!
        unsigned long long p1 = old_bit ? ((~lrev) & lmask) : (lrev & lmask);
        unsigned long long m1 = old_bit ? (lrev & lmask) : ((~lrev) & lmask);
        unsigned long long p2 = old_bit ? ((~rfwd) & rmask) : (rfwd & rmask);
        unsigned long long m2 = old_bit ? (rfwd & rmask) : ((~rfwd) & rmask);

        int dE4 = 0;
        #pragma unroll
        for (int k = 1; k < FIXED_M; ++k) {
            int d = (int)((p1 >> (k - 1)) & 1ULL) + (int)((p2 >> (k - 1)) & 1ULL)
                  - (int)((m1 >> (k - 1)) & 1ULL) - (int)((m2 >> (k - 1)) & 1ULL);
            // dC = 2*d; (C + 2d)^2 - C^2 = 4 * d * (C + d)
            int ck = C0[k];
            dE4 += d * (ck + d);
            C0[k] = ck + (d << 1);
        }
        E0 += (dE4 << 2);

        if (E0 <= bound) {
            unsigned long long s_cur = (b0 << 1) | 1ULL;
            int sc = verify_all_deletions_abort(s_cur, C0, E0, bound);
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
