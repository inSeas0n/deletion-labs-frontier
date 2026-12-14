# [DRAFT — LOCAL ONLY, DO NOT POST WITHOUT APPROVAL]
# P102 (Single-Deletion Autocorrelation): Exact Global Optima Proved for n = 40, 41, 42, 43

**Author:** Jordan D. Endres (`#358`, `https://jordanendres.com`, ORCID `0009-0007-1081-324X`)  
**AI Attribution:** Developed with Gemini 4 Neon (XHigh) assistance; all Lean 4 proofs, GPU/CPU searches, and independent verifiers executed and audited locally.

## 1. Summary of Newly Settled Exact Optima (Extending n = 32..39 to n = 40..43)

All four standing MinMax Arena records for `n = 40, 41, 42, 43` are **exact global optima**, with exact counts of optimal sequences (`x_0 = +1`) and unique `Z_2 x Z_2` orbits:

| `n` | Total `2^n` | Exact Optimum `E_del*` | Optimal Sequences (`x_0 = +1`) | `Z_2 x Z_2` Orbits | Solve Time (RTX 4070 Ti SUPER `sm_89`) | Effective Rate | Optimal Witness |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- |
| **40** | `1,099,511,627,776` | **299** | **2** | 1 | `10.48 s` | `52.45 Gseq/s` | `1111111111000011110010101011001100110101` |
| **41** | `2,199,023,255,552` | **316** | **2** | 1 | `20.79 s` | `52.90 Gseq/s` | `11111111100001111001010101100011001100101` |
| **42** | `4,398,046,511,104` | **320** | **2** | 1 | `41.67 s` | `52.78 Gseq/s` | `101010100000010000111100001001111001100110` |
| **43** | `8,796,093,022,208` | **349** | **4** | 2 | `92.47 s` | `47.56 Gseq/s` | `1011010000010111111101011110001110011001101` |

## 2. Formal Lean 4.36.0 Structural Theorems (`Init`-Only, Zero `sorryAx`)

Machine-checked in `lean/DeletionLabs.lean` (`lean -D warningAsError=true -D warn.sorry=true`, axioms strictly `[propext, Quot.sound]`):
1. **Exact `Z_2 x Z_2` Symmetry (`delEnergy_neg`, `delEnergy_reverse`)**: Both bit complementation `s ↦ -s` and reversal `s ↦ s^R` preserve `E_del(s)`, reducing the exhaustive search space by `4x` (with exact multiplicity `1` for self-symmetric palindromes/anti-palindromes and `2` otherwise).
2. **Symmetry-Breaking Obstruction (`altFlip_breaks_delEnergy`)**: Unlike classic LABS (order-8 invariance), alternating sign flip `s[i] ↦ (-1)^i s[i]` strictly breaks under single deletion (explicit witness `n = 4`: `E_del([1,1,-1,-1]) = 1 != 5 = E_del([1,-1,-1,1])`), proving the invariance group collapses from order 8 to order 4.
3. **Exact Mod-4 Parity Invariant (`delEnergy_mod4`, `strict_beat_drops_by_4`)**: For every `s in {±1}^n`, `E_del(s) ≡ floor((n - 1) / 2) (mod 4)`, so any strict beat of an incumbent `U` must satisfy `E_del(s) <= U - 4`.
4. **Multi-Deletion Mertens Pruning Soundness (`mertens_lag_lb_sound`, `multi_del_prune_sound`)**: Formal soundness of outside-in lower bounds across all `2d + 1` fixed-outer deletion templates.

## 3. Exact Search Method & Independent Verification

- **Engine (`cuda/p102_gpu_exact.cu` + `cuda/p102_gpu_exact.cpp`):** Exact outside-in canonical `Z_2 x Z_2` split at `d_outer = 9`, offloading all canonical `sym_state = 1` tasks (zero symmetry branches, `mult = 2`) and rare `sym_state = 0` tasks (exact `__brevll` canonical check on hits only) to a zero-spill register-resident bit-sliced Gray-code kernel (`__brevll` + compile-time unrolled `C0[1..M-1]`) with exact `O(M)` `p = n - 1` identity (`C_k(b_{n-1}) = C_k(b_0) + s_0 s_k - s_{m-k} s_m`) and exact 64-bit `__popcll` full-deletion audit.
- **Exact Coverage Proof (`bound = 999999`):** Verified `hits(x_0 = 1) == 2^(n-1)` to the single integer for `n = 14 (8192), 15 (16384), 16 (32768), 17 (65536), 18 (131072)`.
- **Baseline Parity (`joegun` table):** Verified 100% exact score and exact optimal-sequence count parity on `n = 19 (73, 2)`, `20 (93, 12)`, `26 (148, 12)`, `32 (195, 2)`, `36 (245, 4)`, and `39 (295, 2)` (solving `n = 39` in `5.24 s`, `149x` faster than 4-core CPU).
- **Cross-Split & Strict-Bound Audits on `n = 40`:** Independently re-solved `n = 40` with a different outer split (`d_outer = 8, k_steps = 2^15`) and with strict beat bound `295` (`0` hits in `10.31 s`), matching identically.
- **Zero-Shared-Code CPU & Python Audits:** Independent C++20 `std::popcount` brute force (`n = 4..20`) + pure-Python arbitrary-precision `int` verifier with 4 mandatory negative controls passed with `0` mismatches.
