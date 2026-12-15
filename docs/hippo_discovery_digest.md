# Discovery Digest: Deletion-Robust LABS (P102) Breakthroughs & Ada `sm_89` Patterns

- **Date:** 2026-12-14
- **Repository:** `deletion-labs-frontier`
- **Primary Artifacts:** `paper/deletion_labs.tex`, `lean/DeletionLabs.lean`, `lean/neg/`, `python/verify_analytic_breakthroughs.py`, `docs/sm89_exact_and_l4_tabu_blueprint.md`, `results/phase2_v1/phase2_verified_dossier.json`

## Key Mathematical & Algorithmic Findings

1. **Exact Symmetry Collapse, Cross-Cut Parseval & Legendre Algebraic Certificates (Lean 4.36.0, 26 Zero-Sorry Theorems + 3 Negative Controls):**
   - For $`s^{(-p)} = L \,\|\, R`$, $C_k(s^{(-p)}) = C_k(L) + C_k(R) + C_k^{\mathrm{LR}}(L,R)$ (and 3-block `autocorr_three_block_decomp` for $t=2$) where cross-cut pairs come from shifted lags of $s$. Alternating sign flips multiply intact lags by $(-1)^k$ and single-deletion cross-cut lags by $(-1)^{k+1} = -(-1)^k$, collapsing the classical order-8 LABS symmetry group to $`\mathbb{Z}_2 \times \mathbb{Z}_2`$ (`altFlip_breaks_delEnergy` at $n=4$: $1 \neq 5$; `altFlip_breaks_delEnergyT2` at $n=6$: $6 \neq 14$).
   - **Universal Cross-Cut Parseval Identity** (`crossCorr_sq_sum_eq_parseval`): $\sum_{k \ge 1} (C_k^{\mathrm{LR}}(L,R))^2 = |L||R| + 2\sum_{k \ge 1} C_k(L)C_k(R)$.
   - **Generalized $t$-Deletion Mod-4 Parity:** $E_{t\text{-del}}(s) \equiv \lfloor(n-t)/2\rfloor \pmod 4$.
   - **Exact Integer & $\mathbb{Z}[\sqrt{71}]$ Legendre Certificates:** Machine-checked upper/lower bounds for both $t = 1$ ($12/7$) and $t = 2$ ($1.3061$), paired with 3 failing negative `.lean` controls in `lean/neg/`.
2. **Mixed Weil Cross-Shift Bound & Exact General Fixed-$`t`$ Rotated Legendre Ceilings ($t = 1, 2$):**
   - Two-case mixed Weil–Perel'muter bound gives uniform $O(p^{-1/2}\log^4 p)$ cross-shift decay, generalizing Høholdt–Jensen (1988) to arbitrary fixed $t$ deletions.
   - **$t = 1$:** $\sup_r \lim_{p\to\infty} F_{\mathrm{del}}(\chi_p^{(r)}) = 12/7 \approx 1.7143$, uniquely at $`r^{\ast} = 1/4, \tau^{\ast} \in \{1/4, 3/4\}`$ ($`-71.43\%`$ collapse from $6$). Appended Legendre sequences ($F_{\mathrm{int}} \to 6.342$) collapse further to $1.589$ at $p = 1201$.
   - **$t = 2$:** Globally certified across all 13 exact rational polygonal chambers (43 rational Bernstein triangles + 2 strict V-ridge peak triangles + 2-chamber witness): $\sup_r \lim_{p\to\infty} F_{2\text{-del}}(\chi_p^{(r)}) = (326328 - 852\sqrt{71})/244349 \approx 1.3061192$, uniquely at $r^{\ast} = 1/4$ with origin-straddling cuts $\tau^{\ast} = \frac{1}{4} \pm \frac{26-\sqrt{71}}{220}$ ($`-78.23\%`$ collapse; confirmed at $p = 3203$ and $p = 9973$).
3. **Fresnel Chirp $t$-Deletion Laws, $\zeta(5)$ Floor & Diophantine $(1,-3;3,3)$ Resonance:**
   - **Unimodular linear chirps:** $\sqrt{n}/F_{t\text{-del}} \to \frac{2}{\pi}(1 + 2\sum_{r=1}^t \sin^2(\pi\tau_r))$, giving $F_{t\text{-del}}(z) \sim \frac{\pi}{2(2t+1)}\sqrt{n} \to \infty$ (verified to $\le 0.0021$ at $n = 32{,}000$).
   - **Band-limited & hard-clipped binary Fresnel chirps:** Every fixed-$`t`$ deletion leaves the universal incoherent floor $1 - \frac{62}{\pi^4}\zeta(5) \approx 0.340005$ ($F_{\mathrm{incoh}} \approx 2.941134$) invariant; coherent Diophantine quadruples led by $((+1,0),(-3,-1);(+3,0),(+3,1))$ produce an exact $\frac{512}{81\sqrt{3}\pi^4}\sin(8\phi - \frac{4\pi n}{3})$ resonance. Verified through $n = 262{,}144$ ($\le 0.0032$ error), explaining $n \bmod 3$ periodicity, optimal-phase $F_{\mathrm{del}}/F_{\mathrm{int}} \to 0.920 < 1$, analytic $F_{\mathrm{del}} > 3.00$ ($\approx 3.0066$ at $\phi^{\ast} \approx 21.09^{\circ}$), universal multi-deletion floor $F_{t\text{-del}} \ge 2.55$, and $\ell_{\max}(n) \approx \sqrt{2n}$.
4. **Ada `sm_89` Reusable Engineering Patterns:**
   - **Exact Search (`190.25 Gseq/s`, `0 B` spills, `n = 40..47`):** Bias-$`+64`$ `uint8` SWAR (4 lags/register) + PTX `dp4a.u32.u32` + warp-uniform `__shared__` mask table + 50%-step compile-time odd unrolling; avoid `__noinline__` and `__launch_bounds__(256, 4)` (caused `8 B` spills / `2.5x` slowdown).
   - **Minimax Discovery (`n = 200`, $E_{\mathrm{del}} = 6559$, $F_{\mathrm{del}} = 3.0188$):** Block-per-replica `< 12 MiB` VRAM $L_4$-smoothed minimax guidance + uninterrupted `3,000–4,000`-step Tabu + Delete-and-Reinsert + geometric PT.
