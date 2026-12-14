// Zero-header NVRTC sm_89 Hybrid Full-Neighborhood Tabu + Parallel-Tempering + Delete-Reinsert Kernel
// Architecture: 1 CUDA Block (blockDim = BLOCK_DIM >= FIXED_N) = 1 Independent Walker/Replica!
//   - Cold/Tabu pool (T <= 0.15f, ~75% of blocks):
//       Exact Full-Neighborhood Steepest-Descent Tabu Search (lssOrel-style) scanning ALL n
//       1-bit neighbors in parallel on every step, with aspiration, randomized tenure,
//       smooth tie-breaking (E_del + lambda_r * avg_E), and automatic Delete-Reinsert /
//       2-flip basin-escape kicks on stagnation!
//   - Warm/Hot PT pool (T > 0.15f, ~25% of blocks):
//       Metropolis Parallel Tempering over 1-flip, 2-flip, Delete-Reinsert, and Subsegment-Reversal
//       moves across a geometric temperature ladder, feeding fresh basins to the Tabu pool!

#ifndef FIXED_N
#define FIXED_N 80
#endif
#ifndef FIXED_M
#define FIXED_M (FIXED_N - 1)
#endif
#ifndef BLOCK_DIM
#define BLOCK_DIM 128
#endif
#ifndef USE_SHARED_C
#define USE_SHARED_C 1
#endif

__device__ __forceinline__ unsigned long long splitmix64_next(unsigned long long* state) {
    unsigned long long z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

__device__ __forceinline__ float rng_uniform01(unsigned long long* state) {
    return (float)(splitmix64_next(state) >> 40) * (1.0f / 16777216.0f);
}

__device__ __forceinline__ int compute_full_deletion_C(
    const signed char* seq,
    int p,
    short* C_out
) {
    int e = 0;
    for (int k = 1; k < FIXED_M; ++k) {
        int c = 0;
        const int lim = FIXED_M - k;
        for (int i = 0; i < lim; ++i) {
            int i0 = (i < p) ? i : (i + 1);
            int i1 = (i + k < p) ? (i + k) : (i + k + 1);
            c += (int)seq[i0] * (int)seq[i1];
        }
        if (C_out != nullptr) C_out[k] = (short)c;
        e += c * c;
    }
    return e;
}

__device__ __forceinline__ int compute_1flip_dE(
    const signed char* seq,
    const short* C_p,
    int p,
    int flip_i
) {
    if (p == flip_i) return 0;
    int j = (flip_i < p) ? flip_i : (flip_i - 1);
    int sj = (int)seq[flip_i];
    int dE4 = 0;
    for (int k = 1; k < FIXED_M; ++k) {
        int neigh = 0;
        if (j >= k) {
            int l = j - k;
            int idxL = (l < p) ? l : (l + 1);
            neigh += (int)seq[idxL];
        }
        if (j + k < FIXED_M) {
            int r = j + k;
            int idxR = (r < p) ? r : (r + 1);
            neigh += (int)seq[idxR];
        }
        int d = -sj * neigh;
        int ck = (int)C_p[k];
        dE4 += d * (ck + d);
    }
    return dE4 << 2;
}

__device__ __forceinline__ void apply_1flip_C(
    const signed char* seq_before_flip,
    short* C_p,
    int p,
    int flip_i
) {
    if (p == flip_i) return;
    int j = (flip_i < p) ? flip_i : (flip_i - 1);
    int sj = (int)seq_before_flip[flip_i];
    for (int k = 1; k < FIXED_M; ++k) {
        int neigh = 0;
        if (j >= k) {
            int l = j - k;
            int idxL = (l < p) ? l : (l + 1);
            neigh += (int)seq_before_flip[idxL];
        }
        if (j + k < FIXED_M) {
            int r = j + k;
            int idxR = (r < p) ? r : (r + 1);
            neigh += (int)seq_before_flip[idxR];
        }
        int d = -sj * neigh;
        C_p[k] = (short)((int)C_p[k] + (d << 1));
    }
}

__device__ __forceinline__ void block_reduce_max_l4(
    int val_max,
    float val_l4,
    int* s_warp_max,
    float* s_warp_l4,
    int* out_max,
    float* out_l4
) {
    unsigned int mask = 0xFFFFFFFFU;
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        int om = __shfl_xor_sync(mask, val_max, off);
        float ol = __shfl_xor_sync(mask, val_l4, off);
        if (om > val_max) val_max = om;
        val_l4 += ol;
    }
    int lane = threadIdx.x & 31;
    int wid = threadIdx.x >> 5;
    if (lane == 0) {
        s_warp_max[wid] = val_max;
        s_warp_l4[wid] = val_l4;
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        int nw = BLOCK_DIM >> 5;
        int bm = s_warp_max[0];
        float bl = s_warp_l4[0];
        for (int w = 1; w < nw; ++w) {
            if (s_warp_max[w] > bm) bm = s_warp_max[w];
            bl += s_warp_l4[w];
        }
        *out_max = bm;
        *out_l4 = bl;
    }
    __syncthreads();
}

extern "C" __global__ void p102_pt_epoch_kernel(
    signed char* __restrict__ g_seqs,
    signed char* __restrict__ g_best_seqs,
    int* __restrict__ g_cur_E,
    int* __restrict__ g_cur_sumE,
    int* __restrict__ g_best_E,
    const float* __restrict__ g_temps,
    const float* __restrict__ g_lambdas,
    unsigned long long* __restrict__ g_rng,
    short* __restrict__ g_C_buf,
    int tabu_steps_per_epoch,
    int pt_steps_per_epoch
) {
    const int r = (int)blockIdx.x;
    const int p = (int)threadIdx.x;

    __shared__ signed char s_seq[FIXED_N];
    __shared__ signed char s_prop[FIXED_N];
    __shared__ int s_warp_max[8];
    __shared__ float s_warp_l4[8];
    __shared__ int s_max_E;
    __shared__ float s_l4_E;
    __shared__ int s_cur_max;
    __shared__ float s_cur_l4;
    __shared__ int s_best_E;
    __shared__ int s_move_type;
    __shared__ int s_arg1;
    __shared__ int s_arg2;
    __shared__ int s_accept;
    __shared__ int s_tabu[FIXED_N];
    __shared__ int s_is_tabu;
    __shared__ int s_best_cand;
    __shared__ int s_best_cand_max;
    __shared__ float s_best_cand_l4;
    __shared__ int s_stagnant;

#if USE_SHARED_C
    __shared__ short s_C[FIXED_N * FIXED_M];
    short* my_C = (p < FIXED_N) ? (s_C + p * FIXED_M) : nullptr;
#else
    short* my_C = (p < FIXED_N) ? (g_C_buf + ((size_t)r * FIXED_N + (size_t)p) * FIXED_M) : nullptr;
#endif

    if (p < FIXED_N) {
        s_seq[p] = g_seqs[r * FIXED_N + p];
        s_tabu[p] = 0;
    }
    unsigned long long rng_state = 0ULL;
    float inv_T = 0.0f;
    float lam = 0.08f;
    int min_tenure = 5;
    int tenure_span = 8;

    if (p == 0) {
        rng_state = g_rng[r];
        s_best_E = g_best_E[r];
        float T = g_temps[r];
        lam = g_lambdas[r];
        inv_T = (T > 1e-6f) ? (1.0f / T) : 1e9f;
        s_is_tabu = (T <= 0.15f) ? 1 : 0;
        s_stagnant = 0;
        min_tenure = (FIXED_N / 10) + (r % 5);
        if (min_tenure < 4) min_tenure = 4;
        tenure_span = (FIXED_N / 8) + 3;
    }
    __syncthreads();

    // Scale factor for smooth L4 norm: s = 1 / (expected E ~ M^2 / 5.5) so (E/scale)^4 stays well-conditioned in float32!
    const float inv_scale = 5.5f / (float)(FIXED_M * FIXED_M);
    auto l4_term = [&](int e) -> float {
        float x = (float)e * inv_scale;
        float x2 = x * x;
        return x2 * x2;
    };

    int my_E = (p < FIXED_N) ? compute_full_deletion_C(s_seq, p, my_C) : 0;
    block_reduce_max_l4(p < FIXED_N ? my_E : 0, p < FIXED_N ? l4_term(my_E) : 0.0f, s_warp_max, s_warp_l4, &s_cur_max, &s_cur_l4);
    if (p == 0 && s_cur_max < s_best_E) s_best_E = s_cur_max;
    __syncthreads();
    if (s_cur_max == s_best_E && p < FIXED_N) g_best_seqs[r * FIXED_N + p] = s_seq[p];
    __syncthreads();

    const float inv_N = 1.0f / (float)FIXED_N;
    const float scale_back = (float)(FIXED_M * FIXED_M) / 5.5f;

    if (s_is_tabu) {
        // ====================================================================
        // DEEP FULL-NEIGHBORHOOD L4-GUIDED TABU + DELETE-REINSERT ESCAPE
        // ====================================================================
        for (int step = 1; step <= tabu_steps_per_epoch; ++step) {
            float best_obj = 1e30f;
            if (p == 0) {
                s_best_cand = -1;
                s_best_cand_max = 1000000000;
                s_best_cand_l4 = 1e30f;
            }
            __syncthreads();

            for (int cand = 0; cand < FIXED_N; ++cand) {
                int dE = (p < FIXED_N) ? compute_1flip_dE(s_seq, my_C, p, cand) : 0;
                int prop_E = my_E + dE;
                block_reduce_max_l4(p < FIXED_N ? prop_E : 0, p < FIXED_N ? l4_term(prop_E) : 0.0f,
                                    s_warp_max, s_warp_l4, &s_max_E, &s_l4_E);
                if (p == 0) {
                    bool asp = (s_max_E < s_best_E);
                    bool allowed = asp || (s_tabu[cand] <= step);
                    if (allowed) {
                        // Smooth L4 norm: ( (1/N) * sum_p (E_p / scale)^4 )^(1/4) * scale
                        float l4_norm = sqrtf(sqrtf(s_l4_E * inv_N)) * scale_back;
                        // Blend pure minimax + smooth L4 (diverse across walkers via lam in [0.05..0.95]!)
                        float obj = (1.0f - lam) * (float)s_max_E + lam * l4_norm + 0.002f * rng_uniform01(&rng_state);
                        if (asp && s_max_E < s_best_cand_max) {
                            best_obj = -1e9f + (float)s_max_E;
                            s_best_cand = cand;
                            s_best_cand_max = s_max_E;
                            s_best_cand_l4 = s_l4_E;
                        } else if (obj < best_obj) {
                            best_obj = obj;
                            s_best_cand = cand;
                            s_best_cand_max = s_max_E;
                            s_best_cand_l4 = s_l4_E;
                        }
                    }
                }
                __syncthreads();
            }

            if (p == 0 && s_best_cand < 0) {
                s_best_cand = (int)(splitmix64_next(&rng_state) % (unsigned long long)FIXED_N);
            }
            __syncthreads();

            int chosen = s_best_cand;
            int dE_chosen = (p < FIXED_N) ? compute_1flip_dE(s_seq, my_C, p, chosen) : 0;
            if (p < FIXED_N) {
                apply_1flip_C(s_seq, my_C, p, chosen);
                my_E += dE_chosen;
            }
            __syncthreads();
            if (p == 0) {
                s_seq[chosen] = (signed char)(-s_seq[chosen]);
                s_cur_max = s_best_cand_max;
                s_cur_l4 = s_best_cand_l4;
                int ten = min_tenure + (int)(splitmix64_next(&rng_state) % (unsigned long long)tenure_span);
                s_tabu[chosen] = step + ten;
                if (s_cur_max < s_best_E) {
                    s_best_E = s_cur_max;
                    s_stagnant = 0;
                } else {
                    s_stagnant++;
                }
            }
            __syncthreads();

            if (s_cur_max == s_best_E && s_stagnant == 0 && p < FIXED_N) {
                g_best_seqs[r * FIXED_N + p] = s_seq[p];
            }
            __syncthreads();

            // Periodic Delete-Reinsert structural probe every 60 steps (or forced escape on stagnation >= 4*N)!
            if (s_stagnant >= (4 * FIXED_N) || (step % 60 == 0)) {
                if (p == 0) {
                    int i1 = (int)(splitmix64_next(&rng_state) % (unsigned long long)FIXED_N);
                    int i2 = (int)(splitmix64_next(&rng_state) % (unsigned long long)(FIXED_N - 1));
                    if (i2 >= i1) i2++;
                    s_arg1 = i1;
                    s_arg2 = i2;
                    s_move_type = (splitmix64_next(&rng_state) & 3ULL) ? 2 : 3;
                }
                __syncthreads();

                if (p < FIXED_N) {
                    int i1 = s_arg1, i2 = s_arg2;
                    if (s_move_type == 2) {
                        if (i1 < i2) {
                            if (p < i1 || p > i2) s_prop[p] = s_seq[p];
                            else if (p == i2) s_prop[p] = s_seq[i1];
                            else s_prop[p] = s_seq[p + 1];
                        } else {
                            if (p < i2 || p > i1) s_prop[p] = s_seq[p];
                            else if (p == i2) s_prop[p] = s_seq[i1];
                            else s_prop[p] = s_seq[p - 1];
                        }
                    } else {
                        int a = (i1 < i2) ? i1 : i2;
                        int b = (i1 < i2) ? i2 : i1;
                        if (b - a > FIXED_N / 3) b = a + FIXED_N / 3;
                        if (p >= a && p <= b) s_prop[p] = s_seq[a + b - p];
                        else s_prop[p] = s_seq[p];
                    }
                }
                __syncthreads();

                int prop_E = (p < FIXED_N) ? compute_full_deletion_C(s_prop, p, nullptr) : 0;
                block_reduce_max_l4(p < FIXED_N ? prop_E : 0, p < FIXED_N ? l4_term(prop_E) : 0.0f,
                                    s_warp_max, s_warp_l4, &s_max_E, &s_l4_E);
                if (p == 0) {
                    bool do_acc = (s_max_E < s_best_E) || (s_max_E < s_cur_max) || (s_stagnant >= (4 * FIXED_N));
                    s_accept = do_acc ? 1 : 0;
                    if (do_acc) {
                        s_cur_max = s_max_E;
                        s_cur_l4 = s_l4_E;
                        if (s_max_E < s_best_E) {
                            s_best_E = s_max_E;
                            s_stagnant = 0;
                        } else if (s_stagnant >= (4 * FIXED_N)) {
                            s_stagnant = 0;
                        }
                    }
                }
                __syncthreads();
                if (s_accept) {
                    if (p < FIXED_N) {
                        s_seq[p] = s_prop[p];
                        s_tabu[p] = 0;
                    }
                    __syncthreads();
                    if (p < FIXED_N) my_E = compute_full_deletion_C(s_seq, p, my_C);
                    if (s_cur_max == s_best_E && p < FIXED_N) g_best_seqs[r * FIXED_N + p] = s_seq[p];
                    __syncthreads();
                }
            }
        }
    } else {
        // ====================================================================
        // PARALLEL TEMPERING POOL (L4-GUIDED 1-FLIP + 2-FLIP + DELETE-REINSERT)
        // ====================================================================
        for (int step = 1; step <= pt_steps_per_epoch; ++step) {
            if (p == 0) {
                float u = rng_uniform01(&rng_state);
                if (u < 0.70f) {
                    s_move_type = 0;
                    s_arg1 = (int)(splitmix64_next(&rng_state) % (unsigned long long)FIXED_N);
                } else if (u < 0.85f) {
                    s_move_type = 1;
                    int i1 = (int)(splitmix64_next(&rng_state) % (unsigned long long)FIXED_N);
                    int i2 = (int)(splitmix64_next(&rng_state) % (unsigned long long)(FIXED_N - 1));
                    if (i2 >= i1) i2++;
                    s_arg1 = i1;
                    s_arg2 = i2;
                } else if (u < 0.96f) {
                    s_move_type = 2;
                    int i1 = (int)(splitmix64_next(&rng_state) % (unsigned long long)FIXED_N);
                    int i2 = (int)(splitmix64_next(&rng_state) % (unsigned long long)(FIXED_N - 1));
                    if (i2 >= i1) i2++;
                    s_arg1 = i1;
                    s_arg2 = i2;
                } else {
                    s_move_type = 3;
                    int a = (int)(splitmix64_next(&rng_state) % (unsigned long long)FIXED_N);
                    int len = 3 + (int)(splitmix64_next(&rng_state) % (unsigned long long)(FIXED_N / 3));
                    int b = a + len;
                    if (b >= FIXED_N) b = FIXED_N - 1;
                    s_arg1 = a;
                    s_arg2 = b;
                }
                s_accept = 0;
            }
            __syncthreads();

            int mtype = s_move_type;
            if (mtype == 0) {
                int i1 = s_arg1;
                int dE = (p < FIXED_N) ? compute_1flip_dE(s_seq, my_C, p, i1) : 0;
                int prop_E = my_E + dE;
                block_reduce_max_l4(p < FIXED_N ? prop_E : 0, p < FIXED_N ? l4_term(prop_E) : 0.0f,
                                    s_warp_max, s_warp_l4, &s_max_E, &s_l4_E);
                if (p == 0) {
                    float cur_obj = (1.0f - lam) * (float)s_cur_max + lam * sqrtf(sqrtf(s_cur_l4 * inv_N)) * scale_back;
                    float prop_obj = (1.0f - lam) * (float)s_max_E + lam * sqrtf(sqrtf(s_l4_E * inv_N)) * scale_back;
                    float delta = prop_obj - cur_obj;
                    bool acc = (s_max_E < s_best_E) || (delta <= 0.0f) || (rng_uniform01(&rng_state) < __expf(-delta * inv_T));
                    s_accept = acc ? 1 : 0;
                    if (acc) { s_cur_max = s_max_E; s_cur_l4 = s_l4_E; }
                }
                __syncthreads();
                if (s_accept) {
                    if (p < FIXED_N) { apply_1flip_C(s_seq, my_C, p, i1); my_E = prop_E; }
                    __syncthreads();
                    if (p == 0) s_seq[i1] = (signed char)(-s_seq[i1]);
                    __syncthreads();
                }
            } else if (mtype == 1) {
                int i1 = s_arg1, i2 = s_arg2;
                int dE1 = (p < FIXED_N) ? compute_1flip_dE(s_seq, my_C, p, i1) : 0;
                if (p < FIXED_N) apply_1flip_C(s_seq, my_C, p, i1);
                __syncthreads();
                if (p == 0) s_seq[i1] = (signed char)(-s_seq[i1]);
                __syncthreads();
                int dE2 = (p < FIXED_N) ? compute_1flip_dE(s_seq, my_C, p, i2) : 0;
                int prop_E = my_E + dE1 + dE2;
                block_reduce_max_l4(p < FIXED_N ? prop_E : 0, p < FIXED_N ? l4_term(prop_E) : 0.0f,
                                    s_warp_max, s_warp_l4, &s_max_E, &s_l4_E);
                if (p == 0) {
                    float cur_obj = (1.0f - lam) * (float)s_cur_max + lam * sqrtf(sqrtf(s_cur_l4 * inv_N)) * scale_back;
                    float prop_obj = (1.0f - lam) * (float)s_max_E + lam * sqrtf(sqrtf(s_l4_E * inv_N)) * scale_back;
                    float delta = prop_obj - cur_obj;
                    bool acc = (s_max_E < s_best_E) || (delta <= 0.0f) || (rng_uniform01(&rng_state) < __expf(-delta * inv_T));
                    s_accept = acc ? 1 : 0;
                    if (acc) { s_cur_max = s_max_E; s_cur_l4 = s_l4_E; }
                }
                __syncthreads();
                if (s_accept) {
                    if (p < FIXED_N) { apply_1flip_C(s_seq, my_C, p, i2); my_E = prop_E; }
                    __syncthreads();
                    if (p == 0) s_seq[i2] = (signed char)(-s_seq[i2]);
                    __syncthreads();
                } else {
                    if (p < FIXED_N) apply_1flip_C(s_seq, my_C, p, i1);
                    __syncthreads();
                    if (p == 0) s_seq[i1] = (signed char)(-s_seq[i1]);
                    __syncthreads();
                }
            } else {
                if (p < FIXED_N) {
                    int i1 = s_arg1, i2 = s_arg2;
                    if (mtype == 2) {
                        if (i1 < i2) {
                            if (p < i1 || p > i2) s_prop[p] = s_seq[p];
                            else if (p == i2) s_prop[p] = s_seq[i1];
                            else s_prop[p] = s_seq[p + 1];
                        } else {
                            if (p < i2 || p > i1) s_prop[p] = s_seq[p];
                            else if (p == i2) s_prop[p] = s_seq[i1];
                            else s_prop[p] = s_seq[p - 1];
                        }
                    } else {
                        if (p >= i1 && p <= i2) s_prop[p] = s_seq[i1 + i2 - p];
                        else s_prop[p] = s_seq[p];
                    }
                }
                __syncthreads();
                int prop_E = (p < FIXED_N) ? compute_full_deletion_C(s_prop, p, nullptr) : 0;
                block_reduce_max_l4(p < FIXED_N ? prop_E : 0, p < FIXED_N ? l4_term(prop_E) : 0.0f,
                                    s_warp_max, s_warp_l4, &s_max_E, &s_l4_E);
                if (p == 0) {
                    float cur_obj = (1.0f - lam) * (float)s_cur_max + lam * sqrtf(sqrtf(s_cur_l4 * inv_N)) * scale_back;
                    float prop_obj = (1.0f - lam) * (float)s_max_E + lam * sqrtf(sqrtf(s_l4_E * inv_N)) * scale_back;
                    float delta = prop_obj - cur_obj;
                    bool acc = (s_max_E < s_best_E) || (delta <= 0.0f) || (rng_uniform01(&rng_state) < __expf(-delta * inv_T));
                    s_accept = acc ? 1 : 0;
                    if (acc) { s_cur_max = s_max_E; s_cur_l4 = s_l4_E; }
                }
                __syncthreads();
                if (s_accept) {
                    if (p < FIXED_N) s_seq[p] = s_prop[p];
                    __syncthreads();
                    if (p < FIXED_N) my_E = compute_full_deletion_C(s_seq, p, my_C);
                    __syncthreads();
                }
            }
            if (s_cur_max < s_best_E) {
                if (p == 0) s_best_E = s_cur_max;
                if (p < FIXED_N) g_best_seqs[r * FIXED_N + p] = s_seq[p];
                __syncthreads();
            }
        }
    }

    if (p < FIXED_N) g_seqs[r * FIXED_N + p] = s_seq[p];
    if (p == 0) {
        g_cur_E[r] = s_cur_max;
        g_cur_sumE[r] = (int)(sqrtf(sqrtf(s_cur_l4 * inv_N)) * scale_back);
        g_best_E[r] = s_best_E;
        g_rng[r] = rng_state;
    }
}
