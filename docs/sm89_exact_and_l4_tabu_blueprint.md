# Reusable Engineering Blueprint: `sm_89` Zero-Spill SWAR-`dp4a` Exact Search, Cryptographic Shard Auditing & $L_4$-Minimax GPU Tabu

**Origin:** `deletion_labs_frontier` (Deletion-Robust LABS / MinMax Arena `P102`)  
**Target Silicon:** Windows workstation — Ryzen 7 9800X3D + RTX 4070 Ti SUPER (`sm_89`, zero-toolkit Ollama NVRTC 13.0 + `nvcuda.dll`), running in `< 12 MiB` VRAM alongside active local LLM servers.

---

## 1. Zero-Spill Bias-Shifted SWAR + Hardware `dp4a` Gray-Code Exact Kernel (`182 Gseq/s`)

When exhaustively enumerating $2^n$ binary sequences with incremental lag updates $C_k \leftarrow C_k + 2 d_k$ ($`d_k \in \{-2, -1, 0, 1, 2\}`$) and squared-energy updates $E \leftarrow E + 4 d_k (C_k + d_k)$:

1. **4x Register Compression via Bias-$`+64`$ `uint8` Packing (`|C_k| <= 58`):**
   - Pack four signed autocorrelations into one `uint32_t` register `B4[g]` storing $C_k + 64 \in [6, 122]$.
   - Because $`u_k \in \{0, 1, 2\}`$ and $`\text{mask}_k \in \{0, 1, 2\}`$ satisfy $`C_k + 64 + 2 u_k - \text{mask}_k \in [4, 126] \subset [0, 127]`$, regular 32-bit `IADD3` (`(B4[g] - m4) + (u4 << 1)`) executes **exact parallel 4-lane byte arithmetic with zero cross-byte carries or borrows**.
2. **2-Instruction 4-Bit-to-4-Byte Nibble Expansion:**
   - Expand any 4-bit nibble `nib` into 4 bytes `(b3, b2, b1, b0)` via `(nib * 0x00204081U) & 0x01010101U` (provably zero carry into byte positions `0, 8, 16, 24`).
   - Express signed delta $`d_k = 2 u_k - \text{mask}_k`$ using ONLY positive bit masks `p1, p2` (eliminating `m1, m2` shifts and halving `expand4` multiplies), then accumulate exact $`\Delta E / 4`$ in two 1-cycle hardware PTX `dp4a.u32.u32` instructions:

     $$\Delta E = 4 \Big( 2 \cdot \operatorname{dp4a}(b_{\text{mid}}, u_4) - \operatorname{dp4a}(b_{\text{mid}}, m_4) - 64 \big(2(\operatorname{popc}(p_1) + \operatorname{popc}(p_2)) - (M - 1)\big) \Big).$$
3. **Warp-Uniform Shared Mask Table + 50%-Step Compile-Time Odd Unrolling:**
   - Every thread in a warp executes identical Gray step `tz = __ffs(step) - 1`, so `s_mask4[tz][g]` in `__shared__` is a 1-cycle conflict-free uniform broadcast.
   - For the `50%` of steps where `step & 1` (`tz == 0`, compile-time `J0 = FIXED_D - 1`), hoist loop-invariant left neighbor bits `L0_pos`/`L0_neg` outside the entire `2^16`-step loop, eliminating `__brevll` and `p1` expansion on `~80%` of lag groups.
4. **Critical `sm_89` Pitfall — Avoid `__noinline__` Inside Hot Loops:**
   - Marking cold hit-audit helpers `__noinline__` triggers CUDA ABI caller-save spills (`spill > 0 B`) and cut throughput by `~2.5x` (`40 -> 182 Gseq/s` once inlined with zero local spills, verified via `cuFuncGetAttribute(CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES) == 0`).

---

## 2. Cryptographic Outer-Shard Checkpointing & Zero-Shared-Code Auditing

For multi-trillion-state exact proofs that cannot be replayed directly inside Lean's kernel (`Tier 2` verification):

1. **Deterministic Outer-Prefix Shards (`JSONL` Ledger):**
   - Split canonical outside-in prefix tasks (`sym_state = 1` mult=2 vs. `sym_state = 0` canonical-check-on-hit) into fixed-size GPU shards (`~0.6–1.2 s`/shard — zero Windows TDR risk, instant `--resume` recovery).
   - Emit an inline FIPS-180-4 SHA-256 digest of every shard's `uint64_t[]` task array, exact hit count, and every hit's hex bitstring + multiplicity.
2. **Formal-to-Kernel Bridge (`Init`-Only Lean 4.36.0):**
   - Formally prove symmetry invariance, mod-4 parity, pruning lower bounds, AND the exact algebraic update identities used inside the CUDA kernel (`autocorr_flipAt`, `gray_sq_delta`, `autocorr_delete_last_eq_delete_first_shift`) with `lean -D warningAsError=true -D warn.sorry=true` (`0 sorryAx`).
3. **Zero-Shared-Code Independent Auditors + Mandatory Negative Controls:**
   - Re-enumerate outer tasks and recompute `100%` of shard SHA-256 digests in a separate C++20 binary (`std::popcount`, zero shared headers) + replay random inner subtrees on CPU (`0` unrecorded hits).
   - Re-verify all witnesses in pure stdlib Python arbitrary-precision `int` with 4 failing negative controls (impossible mod-4 residue, fabricated lower score, symmetry-breaking witness, and exhaustive 1-bit corruption cliffs).

---

## 3. Block-Per-Replica $L_4$-Smoothed Minimax GPU Tabu + Delete-Reinsert Cliff Jumping

For non-smooth discrete minimax objectives $E_{\text{del}}(s) = \max_{0 \le p < n} E(s^{(-p)})$ where local optima exhibit `+48..+252` 1-flip cliffs and flat `max_p` plateaus:

1. **1 Block = 1 Replica, 1 Thread = 1 Deletion (`p = threadIdx.x`):**
   - Each thread `p < n` owns its deleted autocorrelation vector `C_p[1..m-1]` (`__shared__` for `n <= 128`, L2-resident global `< 8 MiB` for `128 < n <= 256`).
   - Evaluating a 1-bit flip across ALL `n` deletions simultaneously takes `O(n)` parallel ops (`~150 ns` at `n = 80`), enabling **exact full-neighborhood steepest-descent Tabu** (`lssOrel`-style, scanning all `n` neighbors per step) at **`35–61 Mmoves/s`**.
2. **Smooth $L_4$ Minimax Guidance (`(1 - lambda) * max_p + lambda * ||E||_4`):**
   - Pure `max_p` stalls when 2–5 worst deletions tie; blending `(1/N sum_p (E_p/scale)^4)^(1/4)` across diverse `lambda in [0.10, 0.90]` smoothly pulls down the entire worst-deletion tail while keeping aspiration strictly on exact integer `max_p`.
3. **Non-Local Cliff-Jumping Moves & Long Uninterrupted Tabu Trajectories:**
   - Keep Tabu memory uninterrupted for `>= 3n..4n` steps (`tabu_steps = 2,500–4,000` per epoch) before triggering **Delete-and-Reinsert (bit-slide)** or **Subsegment Reversal** escape kicks, paired with a `25%` geometric Parallel-Tempering replica-exchange ladder feeding fresh basins via memetic 2-point crossover.
   - Achieved the first verified single-deletion binary sequence exceeding $F_{\text{del}} > 3.00$ (`n = 200`, `E_del = 6559`, `F_del = 3.0188`, 1-flip cliff `+252`).
