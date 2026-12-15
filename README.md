# Deletion-LABS Frontier (`deletion-labs-frontier`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25193546.svg)](https://doi.org/10.5281/zenodo.25193546) [![CI](https://github.com/inSeas0n/deletion-labs-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/deletion-labs-frontier/actions/workflows/ci.yml)

**Deletion-Robust Low-Autocorrelation Binary Sequences: Exact Symmetry Collapse, General $t$-Deletion Legendre Ceilings, Fresnel Chirp $\zeta(5)$ Resonance Theory, and Exact Optima Through $n = 47$**

- **Author:** Jordan D. Endres (Independent Researcher)
- **Contact & Identity:** `jdendres93@gmail.com` · [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com) · GitHub `@inSeas0n`
- **Archival DOIs (Zenodo):** `v1.0.0`: [`10.5281/zenodo.25193546`](https://doi.org/10.5281/zenodo.25193546) · Concept (all versions): [`10.5281/zenodo.25193545`](https://doi.org/10.5281/zenodo.25193545)
- **Manuscript Source:** [`paper/deletion_labs.tex`](paper/deletion_labs.tex) (16-page arXiv-ready LaTeX source with offline pure-TikZ vector figures in [`paper/figures/`](paper/figures/); compiled `.pdf` binaries are intentionally untracked in git and buildable locally via `tectonic` or `pdflatex`)
- **Benchmark Context:** MinMax Arena `P102` (`single-deletion-autocorrelation`)

---

## Overview & Epistemic Tiers

Given $`s \in \{\pm 1\}^n`$, the minimax single-deletion LABS problem minimizes the worst-case aperiodic sidelobe energy across all $n$ single-symbol deletions:

```math
E_{\mathrm{del}}(s) = \max_{0 \le p < n} E\!\left(s^{(-p)}\right), \qquad F_{\mathrm{del}}(s) = \frac{(n - 1)^2}{2\,E_{\mathrm{del}}(s)}.
```

More generally, for $0 \le t \le n$, $`E_{t\text{-del}}(s) = \max_{b \in \mathcal{D}_t(s)} E(b)`$ and $`F_{t\text{-del}}(s) = (n - t)^2 / (2\,E_{t\text{-del}}(s))`$. This repository separates every claim into three explicit epistemic tiers:

1. **Tier 1 — Machine-Checked Formal Proofs (`lean/DeletionLabs.lean` + `lean/neg/`):** **26 zero-sorry theorems** in pure Init-only Lean 4.36.0 (`-D warningAsError=true -D warn.sorry=true`, zero Mathlib dependencies, zero `sorryAx`) paired with **3 failing negative controls** (`lean/neg/neg_*.lean`) confirmed to be rejected by the Lean kernel. Covers $`\mathbb{Z}_2 \times \mathbb{Z}_2`$ invariance, classic LABS order-8 invariance, 2-block and 3-block ($`t=2`$) Cross-Cut Lag-Shift Decompositions & alternating-flip obstruction ($`t=1`$ witness at $`n=4`$, $`t=2`$ witness at $`n=6`$), the Universal Cross-Cut Parseval Identity, generalized $`t`$-deletion mod-4 parity $`E_{t\text{-del}}(s) \equiv \lfloor (n-t)/2 \rfloor \pmod 4`$, Multi-Deletion Mertens pruning soundness, GPU Gray/endpoint update identities, and exact integer / $`\mathbb{Z}[\sqrt{71}]`$ algebraic certificates for our $`t=1`$ and $`t=2`$ Legendre ceilings.
2. **Tier 2 — Analytic Theorems & Cryptographically Audited Exhaustive Proofs:**
   - **Airtight Mixed Weil Cross-Shift Bound & General Fixed-$`t`$ Rotated Legendre Surface:** From the block-shift polynomial identity $b(z) = \sum_{a=0}^t z^{-a} P_a(z)$ and a two-case mixed Weil–Perel'muter character-sum bound ($O(p^{-1/2}\log^4 p)$ uniform cross-shift decay), we generalize Høholdt–Jensen (1988) to arbitrary fixed $t$ deletions (`python/verify_analytic_breakthroughs.py`).
   - **Exact $t = 1$ ($12/7$) and $t = 2$ ($1.3061$) Rotated Legendre Ceilings:** For $t = 1$, $`\sup_r \lim_{p\to\infty} F_{\mathrm{del}}(\chi_p^{(r)}) = 12/7 \approx 1.7143`$, uniquely at $`r^{\ast} = 1/4, \tau^{\ast} \in \{1/4, 3/4\}`$ ($`-71.43\%`$ collapse from classical $6$). For $t = 2$, global certification across all 13 exact rational polygonal chambers (43 rational Bernstein triangles + 2 strict V-ridge peak triangles + exact 2-chamber witness) proves $`\sup_r \lim_{p\to\infty} F_{2\text{-del}}(\chi_p^{(r)}) = (326328 - 852\sqrt{71})/244349 \approx 1.3061192`$, uniquely at $`r^{\ast} = 1/4`$ with origin-straddling cuts $`\tau^{\ast} = \frac{1}{4} \pm \frac{26 - \sqrt{71}}{220}`$ ($`-78.23\%`$ collapse, confirmed at $p = 3203$ and $p = 9973$).
   - **Unimodular & $M$-Harmonic Band-Limited Fresnel Chirp Theorems:** For unimodular linear chirps $z_j = \exp(i\pi(j+\frac{1}{2})^2/n)$, $\sqrt{n}/F_{t\text{-del}} \to \frac{2}{\pi}(1 + 2\sum_{r=1}^t \sin^2(\pi\tau_r))$, giving $F_{t\text{-del}}(z) \sim \frac{\pi}{2(2t+1)}\sqrt{n} \to \infty$. For $M$-harmonic band-limited real Fresnel chirps, stationary phase proves that every fixed-$`t`$ deletion leaves the universal $\zeta(5)$ incoherent floor $1 - \frac{62}{\pi^4}\zeta(5) \approx 0.340005$ ($F_{\mathrm{incoh}} \approx 2.941134$) completely invariant, while coherent Diophantine harmonic quadruples led by $((+1,0),(-3,-1);(+3,0),(+3,1))$ produce an exact $\frac{512}{81\sqrt{3}\pi^4}\sin(8\phi - \frac{4\pi n}{3})$ resonance.
   - **Exact Global Optima Through $n = 47$:** Extended 8 consecutive lengths ($256\times$) beyond the prior $n = 39$ exact frontier using our zero-spill Ada `sm_89` SWAR + hardware `dp4a` Gray-code proof engine (`cuda/p102_gpu_exact_v2.cu`, peak `190.25 Gseq/s` effective, `< 8 MiB` VRAM), audited across all `1,192/1,192` SHA-256 outer shards by a zero-shared-code C++20 auditor (`cpp/independent_shard_auditor.cpp`) plus `4,194,304` CPU subtree replays and `435` single-bit negative controls (`python/verify_phase2_all.py`).
3. **Tier 3 — Hard-Clipped $M \to \infty$ Binary Chirp Confirmation & Beyond-Arena Benchmarks:**
   - **Quantized Binary Fresnel Chirps Through $n = 262{,}144$:** Matches the $\zeta(5)$ + Diophantine $(1,-3;3,3)$ theory to $\le 0.0032$ error across phases and cuts, explaining $n \bmod 3$ periodicity, why optimal-phase $F_{\mathrm{del}}/F_{\mathrm{int}} \to 0.920 < 1$, explicit analytic $F_{\mathrm{del}} > 3.00$ ($\approx 3.0066$ at $\phi^{\ast} \approx 21.09^{\circ}$; empirically $3.0149$ at $n = 64{,}000$), universal multi-deletion floor $F_{t\text{-del}} \ge 2.55$ ($>1.95\times$ above $t=2$ Legendre), and the monotone run-length law $\ell_{\max}(n) \approx \sqrt{2n}$.
   - **First Verified $F_{\mathrm{del}} > 3.00$ Sequence:** Our `< 12 MiB` VRAM block-per-replica $L_4$-smoothed minimax GPU Tabu + Delete-Reinsert + Parallel-Tempering solver (`cuda/p102_gpu_pt.cu`) audits 9 dip targets in $n = 53..80$ and establishes four blind-discovery open benchmarks at $n = 100, 128, 150, 200$, breaking $F_{\mathrm{del}} > 3.00$ at $n = 200$ ($E_{\mathrm{del}} = 6559$, $F_{\mathrm{del}} = 3.0188$, $+252$ 1-flip cliff).

---

## Certified Exact Global Optima ($n = 40..47$)

| $n$ | $E_{\mathrm{del}}^{\ast}$ | $F_{\mathrm{del}}^{\ast}$ | `#(x_0=1)` | Unique $\mathbb{Z}_2^2$ Orbits | GPU (s) | Eff. Gseq/s | 1-Flip Cliff | Shards | Canonical Witness(es) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 40 | 299 | 2.5435 | 2 | 1 | 3.10 | 177.28 | +88 | 33 | `1111111111000011110010101011001100110101` |
| 41 | 316 | 2.5316 | 2 | 1 | 9.77 | 112.57 | +84 | 33 | `11111111100001111001010101100011001100101` |
| 42 | 320 | 2.6266 | 2 | 1 | 18.34 | 119.89 | +84 | 33 | `101010100000010000111100001001111001100110` |
| 43 | 349 | 2.5272 | 4 | 2 | 39.43 | 111.55 | +48 / +56 | 65 | `1011010000010111111101011110001110011001101`<br>`1010111111111000001110100111001100101100101` |
| 44 | 361 | 2.5609 | 4 | 2 | 80.29 | 109.56 | +100 / +84 | 129 | `10101000101111000001101101111110111100111001`<br>`10011100111010101000000000111100001011001001` |
| 45 | 374 | 2.5882 | 2 | 1 | 154.84 | 113.61 | +60 | 129 | `110011100111010101000000000111100001011001001` |
| 46 | 394 | 2.5698 | 2 | 1 | 193.15 | 182.16 | +72 | 257 | `1010100011001110011111101111110000011011011010` |
| 47 | 411 | 2.5742 | 2 | 1 | 369.87 | 190.25 | +32 | 513 | `10101011100111001100000010000001111100100100101` |

Note that the unique optimal orbit at $n = 45$ is an exact 1-bit prefix extension (`1` prepended) of $n = 44$ Orbit 2.

---

## Verified Beyond-Arena Blind Benchmarks ($n = 100..200$)

| $n$ | $E_{\mathrm{del}}$ | $F_{\mathrm{del}}$ | $F_{\mathrm{int}}$ | Avg. $E(s^{(-p)})$ | 1-Flip Cliff | $\ell_{\max}$ | $\ell_{\max}/\sqrt{2n}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 1769 | 2.7702 | 4.7259 | 1496.08 | +164 | 8\* | 0.566\* |
| 128 | 2819 | 2.8608 | 4.1374 | 2444.34 | +140 | 15 | 0.938 |
| 150 | 3750 | 2.9601 | 4.3420 | 3253.47 | +172 | 16 | 0.924 |
| **200** | **6559** | **3.0188** | **4.7393** | **5551.92** | **+252** | **19** | **0.950** |

\* At $n = 100$, the DC run is notched by a single interior `1` (`00000000100000000`, span 17 $= 1.20\sqrt{2n}$). Full verified bitstrings are in [`results/phase2_v1/phase2_verified_dossier.json`](results/phase2_v1/phase2_verified_dossier.json) and Appendix A of [`paper/deletion_labs.tex`](paper/deletion_labs.tex).

---

## Repository Structure

```text
deletion_labs_frontier/
├── lean/
│   ├── DeletionLabs.lean                        # 26 zero-sorry Init-only Lean 4.36.0 theorems
│   ├── lean-toolchain / lakefile.toml           # Reproducible Lean 4.36.0 Lake project config
│   └── neg/neg_*.lean                           # 3 paired failing negative Lean controls
├── cuda/
│   ├── nvrtc_sm89.hpp                           # Runtime CUDA 13 NVRTC sm_89 driver helper
│   ├── p102_gpu_exact_v2.cu / .cpp              # Zero-spill SWAR + dp4a exact Gray-code proof engine
│   └── p102_gpu_pt.cu / .cpp                    # Block-per-replica L4-smoothed Tabu + Delete-Reinsert + PT
├── cpp/
│   ├── independent_shard_auditor.cpp            # Zero-shared-code C++20 SHA-256 shard & CPU leaf auditor
│   ├── independent_subtree_checker.cpp          # Independent CPU subtree enumerator
│   └── bb_probe.cpp / p102_chirp_tabu.cpp       # Mertens B&B probe and CPU chirp-Tabu baseline
├── python/
│   ├── verify_analytic_breakthroughs.py         # Mixed Weil, 13-chamber t=2 Legendre Bernstein, unimodular & zeta(5) chirps
│   ├── sympy_proof_and_figures.py               # Exact SymPy t=1 12/7 proof + figure .dat export
│   ├── generate_tikz_figures.py                 # Pure-TikZ vector figure generator (offline Tectonic safe)
│   ├── verify_phase2_all.py                     # Pure-Python exact verification & 4/4 negative controls
│   └── compile_phase2_dossier.py                # Consolidated verified JSON dossier generator
├── paper/
│   ├── deletion_labs.tex                        # 16-page arXiv-ready LaTeX source (zero-warning build)
│   ├── data/*.dat                               # Verified figure datasets
│   └── figures/{fig1_legendre,fig2_inversion_runs}.tex
├── docs/
│   ├── sm89_exact_and_l4_tabu_blueprint.md      # Reusable Ada sm_89 SWAR+dp4a & L4-Tabu blueprint
│   └── hippo_discovery_digest.md                # Concise mathematical & algorithmic discovery summary
├── results/phase2_v1/
│   ├── phase2_verified_dossier.json             # Canonical verified summary of all tiers
│   ├── analytic_breakthroughs_verified.json     # Machine-verified t=2 Legendre + Fresnel chirp JSON receipt
│   ├── minmaxarena_proof_packet_n40_47.md       # Local dry-run proof issue packet for MinMax Arena
│   └── shards/p102_n{40..47}_b*.jsonl           # Cryptographic SHA-256 outer-shard ledgers (1,192 shards)
├── .github/workflows/ci.yml                     # Automated Lean 4 + negative controls + Python + C++20 CI
├── verify_all.py                                # Single-command end-to-end verification suite
├── SHA256SUMS.txt                               # LF-only cryptographic checksums of all tracked artifacts
├── LICENSE / LICENSE-DATA-CC0 / LICENSE-DOCS-CC-BY-4.0
└── CITATION.cff / .zenodo.json / codemeta.json
```

---

## Quick Verification

Run the end-to-end verifier from the repository root:

```bash
python verify_all.py
```

Or run each verification layer individually:

```bash
# 1. Tier 1: Machine-check all 26 Lean 4.36.0 theorems (0 warnings, 0 sorryAx) + 3 failing negative controls
lean -D warningAsError=true -D warn.sorry=true lean/DeletionLabs.lean
(cd lean && lake build && for f in neg/neg_*.lean; do ! lake env lean "$f"; done)

# 2. Tier 2: Pure-Python independent verification + 4/4 negative controls (435 single-bit flips)
python python/verify_phase2_all.py

# 3. Tier 2: Exact SymPy certification of t=1 (12/7), t=2 (13-chamber Bernstein, 1.3061), and Fresnel zeta(5) chirps
python python/sympy_proof_and_figures.py
python python/verify_analytic_breakthroughs.py

# 4. Tier 2: Zero-shared-code C++20 audit of all 1,192 SHA-256 outer shards (n=40..47)
#    Linux/macOS: g++ -O3 -std=c++20 -o cpp/independent_shard_auditor cpp/independent_shard_auditor.cpp
#    Windows MSVC: cl /O2 /std:c++20 /EHsc cpp/independent_shard_auditor.cpp /Fe:cpp/independent_shard_auditor.exe
python verify_all.py --audit-shards --subtree-checks 4

# 5. Optional: Build the 16-page preprint PDF locally (untracked in git)
tectonic --outdir paper paper/deletion_labs.tex
```

---

## Hybrid Licensing & AI Assistance Disclosure

| Scope | License | File |
|---|---|---|
| Source code, Lean 4 proofs, CUDA/C++/Python solvers & verifiers | **MIT** | [`LICENSE`](LICENSE) |
| Verified witness sequences, cryptographic shard ledgers, figure datasets | **CC0-1.0** | [`LICENSE-DATA-CC0`](LICENSE-DATA-CC0) |
| Preprint manuscript (`paper/`) and architecture documentation (`docs/`) | **CC-BY-4.0** | [`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0) |

**AI Assistance Disclosure:** Development of formalization scaffolding, CUDA/C++ kernels, symbolic verification scripts, and manuscript drafting used **Gemini 4 Neon xHigh** assistance. All mathematical derivations, Lean 4 proof certificates, independent verification audits, and empirical benchmarks were human-verified and machine-checked.

**Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.
