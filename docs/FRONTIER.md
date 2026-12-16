# Certified Frontier, Exact Witnesses & Repository Layout (`deletion-labs-frontier`)

Offloaded detailed frontier tables, canonical binary witness strings, and repository layout companion to [`../README.md`](../README.md). See [`PROOFS.md`](PROOFS.md) for the complete 3-tier epistemic breakdown and per-layer verification commands.

---

## Certified Exact Global Optima ($`n = 40..47`$)

Extended 8 consecutive lengths (`256×` beyond the prior `n = 39` exact frontier) via our zero-spill Ada `sm_89` SWAR + hardware `dp4a` Gray-code proof engine ([`cuda/p102_gpu_exact_v2.cu`](../cuda/p102_gpu_exact_v2.cu), peak `190.25 Gseq/s` effective, `< 8 MiB` VRAM), cryptographically audited across all `1,192/1,192` SHA-256 outer shards by our zero-shared-code C++20 auditor ([`cpp/independent_shard_auditor.cpp`](../cpp/independent_shard_auditor.cpp)) plus `4,194,304` CPU subtree replays and `435` single-bit negative controls ([`python/verify_phase2_all.py`](../python/verify_phase2_all.py)).

| $`n`$ | $`E_{\mathrm{del}}^{\ast}`$ | $`F_{\mathrm{del}}^{\ast}`$ | `#(x_0=1)` | Unique $`\mathbb{Z}_2^2`$ Orbits | GPU (s) | Eff. Gseq/s | 1-Flip Cliff | Shards | Canonical Witness(es) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 40 | 299 | 2.5435 | 2 | 1 | 3.10 | 177.28 | +88 | 33 | `1111111111000011110010101011001100110101` |
| 41 | 316 | 2.5316 | 2 | 1 | 9.77 | 112.57 | +84 | 33 | `11111111100001111001010101100011001100101` |
| 42 | 320 | 2.6266 | 2 | 1 | 18.34 | 119.89 | +84 | 33 | `101010100000010000111100001001111001100110` |
| 43 | 349 | 2.5272 | 4 | 2 | 39.43 | 111.55 | +48 / +56 | 65 | `10110100000101111111010111110001110011001101`<br>`1010111111111000001110100111001100101100101` |
| 44 | 361 | 2.5609 | 4 | 2 | 80.29 | 109.56 | +100 / +84 | 129 | `10101000101111000001101101111110111100111001`<br>`10011100111010101000000000111100001011001001` |
| 45 | 374 | 2.5882 | 2 | 1 | 154.84 | 113.61 | +60 | 129 | `110011100111010101000000000111100001011001001` |
| 46 | 394 | 2.5698 | 2 | 1 | 193.15 | 182.16 | +72 | 257 | `1010100011001110011111101111110000011011011010` |
| 47 | 411 | 2.5742 | 2 | 1 | 369.87 | 190.25 | +32 | 513 | `10101011100111001100000010000001111100100100101` |

Note that the unique optimal orbit at $`n = 45`$ is an exact 1-bit prefix extension (`1` prepended) of $`n = 44`$ Orbit 2.

---

## Verified Beyond-Arena Blind Benchmarks ($`n = 100..200`$)

Discovered with our `< 12 MiB` VRAM block-per-replica $`L_4`$-smoothed minimax GPU Tabu + Delete-Reinsert + Parallel-Tempering solver ([`cuda/p102_gpu_pt.cu`](../cuda/p102_gpu_pt.cu)), which also audits 9 dip targets in $`n = 53..80`$ and establishes four blind-discovery open benchmarks breaking $`F_{\mathrm{del}} > 3.00`$ at $`n = 200`$.

| $`n`$ | $`E_{\mathrm{del}}`$ | $`F_{\mathrm{del}}`$ | $`F_{\mathrm{int}}`$ | Avg. $`E(s^{(-p)})`$ | 1-Flip Cliff | $`\ell_{\max}`$ | $`\ell_{\max}/\sqrt{2n}`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 1769 | 2.7702 | 4.7259 | 1496.08 | +164 | 8\* | 0.566\* |
| 128 | 2819 | 2.8608 | 4.1374 | 2444.34 | +140 | 15 | 0.938 |
| 150 | 3750 | 2.9601 | 4.3420 | 3253.47 | +172 | 16 | 0.924 |
| **200** | **6559** | **3.0188** | **4.7393** | **5551.92** | **+252** | **19** | **0.950** |

\* At $`n = 100`$, the DC run is notched by a single interior `1` (`00000000100000000`, span 17 = $`1.20\sqrt{2n}`$). Full verified bitstrings are archived in [`results/phase2_v1/phase2_verified_dossier.json`](../results/phase2_v1/phase2_verified_dossier.json) and Appendix A of [`paper/deletion_labs.tex`](../paper/deletion_labs.tex).

---

## Repository Structure

```text
deletion-labs-frontier/
├── assets/
│   ├── hero-{light,dark}.svg                    # Dual-theme GitHub README hero banner
│   └── frontier-chart-{light,dark}.svg          # Dual-theme certified frontier & ceiling chart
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
│   ├── deletion_labs.tex                        # 15-page arXiv-ready LaTeX source (zero-warning build)
│   ├── jdendres-report.sty                      # Sanitized report style file
│   ├── data/*.dat                               # Verified figure datasets
│   └── figures/{fig1_legendre,fig2_inversion_runs}.tex
├── docs/
│   ├── FRONTIER.md                              # Exact n=40..47 optima, n=100..200 witnesses & repo layout
│   ├── PROOFS.md                                # 3-tier epistemic breakdown & per-layer verification guide
│   ├── sm89_exact_and_l4_tabu_blueprint.md      # Reusable Ada sm_89 SWAR+dp4a & L4-Tabu blueprint
│   └── hippo_discovery_digest.md                # Concise mathematical & algorithmic discovery summary
├── results/phase2_v1/
│   ├── phase2_verified_dossier.json             # Canonical verified summary of all tiers
│   ├── analytic_breakthroughs_verified.json     # Machine-verified t=2 Legendre + Fresnel chirp JSON receipt
│   ├── minmaxarena_proof_packet_n40_47.md       # Local dry-run proof issue packet for MinMax Arena
│   └── shards/p102_n{40..47}_b*.jsonl           # Cryptographic SHA-256 outer-shard ledgers (1,192 shards)
├── .github/workflows/ci.yml                     # Automated Lean 4 + negative controls + Python + C++20 CI
├── verify_all.py                                # Single-command end-to-end verification suite
├── llms.txt / AGENTS.md                         # Machine discovery card & agent verification invariants
├── SHA256SUMS.txt                               # LF-only cryptographic checksums of all tracked artifacts
├── LICENSE / LICENSE-DATA-CC0 / LICENSE-DOCS-CC-BY-4.0
└── CITATION.cff / .zenodo.json / codemeta.json
```
