# Epistemic Tiers, Analytic Proofs & Layer-by-Layer Verification (`deletion-labs-frontier`)

Offloaded formal proof catalog, analytic theorem derivations, and multi-layer verification commands companion to [`../README.md`](../README.md). See [`FRONTIER.md`](FRONTIER.md) for full `n = 40..47` and `n = 100..200` witness tables.

---

## Problem Formulation

Given $`s \in \{\pm 1\}^n`$, the minimax single-deletion LABS problem (MinMax Arena `P102`, `single-deletion-autocorrelation`) minimizes the worst-case aperiodic sidelobe energy across all $`n`$ single-symbol deletions:

```math
E_{\mathrm{del}}(s) = \max_{0 \le p < n} E\!\left(s^{(-p)}\right), \qquad F_{\mathrm{del}}(s) = \frac{(n - 1)^2}{2\,E_{\mathrm{del}}(s)}.
```

More generally, for $`0 \le t \le n`$, $`E_{t\text{-del}}(s) = \max_{b \in \mathcal{D}_t(s)} E(b)`$ and $`F_{t\text{-del}}(s) = (n - t)^2 / (2\,E_{t\text{-del}}(s))`$.

---

## Three Explicit Epistemic Tiers

### Tier 1 — Machine-Checked Formal Proofs (`lean/DeletionLabs.lean` + `lean/neg/`)

- **26 zero-sorry theorems** in pure `Init`-only Lean 4.36.0 (`-D warningAsError=true -D warn.sorry=true`, zero Mathlib dependencies, zero `sorryAx`) paired with **3 failing negative controls** (`lean/neg/neg_*.lean`) confirmed to be rejected by the Lean kernel.
- Covers:
  - $`\mathbb{Z}_2 \times \mathbb{Z}_2`$ deletion-energy invariance and classic LABS order-8 invariance;
  - 2-block and 3-block ($`t = 2`$) Cross-Cut Lag-Shift Decompositions and alternating-flip symmetry obstruction ($`t = 1`$ witness at $`n = 4`$, $`t = 2`$ witness at $`n = 6`$);
  - Universal Cross-Cut Parseval Identity;
  - Generalized $`t`$-deletion mod-4 parity $`E_{t\text{-del}}(s) \equiv \lfloor (n - t)/2 \rfloor \pmod 4`$;
  - Multi-Deletion Mertens pruning soundness and GPU Gray/endpoint update identities;
  - Exact integer and $`\mathbb{Z}[\sqrt{71}]`$ algebraic certificates for our $`t = 1`$ and $`t = 2`$ Rotated Legendre ceilings.

### Tier 2 — Analytic Theorems & Cryptographically Audited Exhaustive Proofs

- **Airtight Mixed Weil Cross-Shift Bound & General Fixed-$`t`$ Rotated Legendre Surface:** From the block-shift polynomial identity $`b(z) = \sum_{a=0}^t z^{-a} P_a(z)`$ and a two-case mixed Weil–Perel'muter character-sum bound ($`O(p^{-1/2}\log^4 p)`$ uniform cross-shift decay), we generalize Høholdt–Jensen (1988) to arbitrary fixed $`t`$ deletions ([`python/verify_analytic_breakthroughs.py`](../python/verify_analytic_breakthroughs.py)).
- **Exact $`t = 1`$ (`12/7`) and $`t = 2`$ (`1.3061`) Rotated Legendre Ceilings:**
  - For $`t = 1`$, $`\sup_r \lim_{p\to\infty} F_{\mathrm{del}}(\chi_p^{(r)}) = 12/7 \approx 1.7143`$, uniquely at $`r^{\ast} = 1/4, \tau^{\ast} \in \{1/4, 3/4\}`$ (`-71.43%` collapse from classical `6`).
  - For $`t = 2`$, global certification across all 13 exact rational polygonal chambers (43 rational Bernstein triangles + 2 strict V-ridge peak triangles + exact 2-chamber witness) proves $`\sup_r \lim_{p\to\infty} F_{2\text{-del}}(\chi_p^{(r)}) = (326328 - 852\sqrt{71})/244349 \approx 1.3061192`$, uniquely at $`r^{\ast} = 1/4`$ with origin-straddling cuts $`\tau^{\ast} = \frac{1}{4} \pm \frac{26 - \sqrt{71}}{220}`$ (`-78.23%` collapse, confirmed at $`p = 3203`$ and $`p = 9973`$).
- **Unimodular & $`M`$-Harmonic Band-Limited Fresnel Chirp Theorems:**
  - For unimodular linear chirps $`z_j = \exp(i\pi(j + \frac{1}{2})^2 / n)`$, $`\sqrt{n}/F_{t\text{-del}} \to \frac{2}{\pi}(1 + 2\sum_{r=1}^t \sin^2(\pi\tau_r))`$, giving $`F_{t\text{-del}}(z) \sim \frac{\pi}{2(2t+1)}\sqrt{n} \to \infty`$.
  - For $`M`$-harmonic band-limited real Fresnel chirps, stationary phase proves that every fixed-$`t`$ deletion leaves the universal $`\zeta(5)`$ incoherent floor $`1 - \frac{62}{\pi^4}\zeta(5) \approx 0.340005`$ ($`F_{\mathrm{incoh}} \approx 2.941134`$) completely invariant, while coherent Diophantine harmonic quadruples led by $`((+1,0),(-3,-1);(+3,0),(+3,1))`$ produce an exact $`\frac{512}{81\sqrt{3}\pi^4}\sin(8\phi - \frac{4\pi n}{3})`$ resonance.
- **Exact Global Optima Through $`n = 47`$:** Extended 8 consecutive lengths (`256×`) beyond the prior $`n = 39`$ exact frontier using our zero-spill Ada `sm_89` SWAR + hardware `dp4a` Gray-code proof engine ([`cuda/p102_gpu_exact_v2.cu`](../cuda/p102_gpu_exact_v2.cu), peak `190.25 Gseq/s` effective, `< 8 MiB` VRAM), audited across all `1,192/1,192` SHA-256 outer shards by a zero-shared-code C++20 auditor ([`cpp/independent_shard_auditor.cpp`](../cpp/independent_shard_auditor.cpp)) plus `4,194,304` CPU subtree replays and `435` single-bit negative controls ([`python/verify_phase2_all.py`](../python/verify_phase2_all.py)).

### Tier 3 — Hard-Clipped $`M \to \infty`$ Binary Chirp Confirmation & Beyond-Arena Benchmarks

- **Quantized Binary Fresnel Chirps Through $`n = 262{,}144`$:** Matches the $`\zeta(5)`$ + Diophantine `(1, -3; 3, 3)` theory to $`\le 0.0032`$ error across phases and cuts, explaining $`n \bmod 3`$ periodicity, why optimal-phase $`F_{\mathrm{del}}/F_{\mathrm{int}} \to 0.920 < 1`$, explicit analytic $`F_{\mathrm{del}} > 3.00`$ ($`\approx 3.0066`$ at $`\phi^{\ast} \approx 21.09^{\circ}`$; empirically `3.0149` at $`n = 64{,}000`$), universal multi-deletion floor $`F_{t\text{-del}} \ge 2.55`$ (`> 1.95×` above $`t = 2`$ Legendre), and the monotone run-length law $`\ell_{\max}(n) \approx \sqrt{2n}`$. Passing from $`M`$-harmonic band-limited chirps to discontinuous hard-clipped binary chirps involves an $`M \to \infty / n \to \infty`$ limit interchange (explicitly left as Open Problem 2).
- **First Verified $`F_{\mathrm{del}} > 3.00`$ Sequence:** Our `< 12 MiB` VRAM block-per-replica $`L_4`$-smoothed minimax GPU Tabu + Delete-Reinsert + Parallel-Tempering solver ([`cuda/p102_gpu_pt.cu`](../cuda/p102_gpu_pt.cu)) audits 9 dip targets in $`n = 53..80`$ and establishes four blind-discovery open benchmarks at $`n = 100, 128, 150, 200`$, breaking $`F_{\mathrm{del}} > 3.00`$ at $`n = 200`$ ($`E_{\mathrm{del}} = 6559`$, $`F_{\mathrm{del}} = 3.0188`$, `+252` 1-flip cliff).

---

## Layer-by-Layer Reproduction Commands

```bash
# 1. Tier 1: Machine-check all 26 Lean 4.36.0 theorems (0 warnings, 0 sorryAx) + 3 failing negative controls
lean -D warningAsError=true -D warn.sorry=true lean/DeletionLabs.lean
(cd lean && lake build && for f in neg/neg_*.lean; do ! lake env lean "$f"; done)

# 2. Tier 2: Pure-Python independent verification + 4/4 negative controls (435 single-bit flips)
python3 python/verify_phase2_all.py

# 3. Tier 2: Exact SymPy certification of t=1 (12/7), t=2 (13-chamber Bernstein, 1.3061), and Fresnel zeta(5) chirps
python3 python/sympy_proof_and_figures.py
python3 python/verify_analytic_breakthroughs.py

# 4. Tier 2: Zero-shared-code C++20 audit of all 1,192 SHA-256 outer shards (n=40..47)
#    Linux/macOS: g++ -O3 -std=c++20 -o cpp/independent_shard_auditor cpp/independent_shard_auditor.cpp
#    Windows MSVC: cl /O2 /std:c++20 /EHsc cpp/independent_shard_auditor.cpp /Fe:cpp/independent_shard_auditor.exe
python3 verify_all.py --audit-shards --subtree-checks 4

# 5. Optional: Build the 15-page preprint PDF locally (untracked in git)
tectonic --outdir paper paper/deletion_labs.tex
```
