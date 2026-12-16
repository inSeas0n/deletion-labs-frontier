<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Deletion-LABS Frontier (P102) — Exact n=40..47 Optima, t=1,2 Legendre Ceilings, Fresnel zeta(5) Resonance &amp; 26 Lean 4.36.0 Proofs" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/deletion-labs-frontier/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/Release-v1.0.0-1a73e8?style=flat-square" alt="Release v1.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25193546"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25193546-0f9d58?style=flat-square" alt="Zenodo DOI"></a>
  <a href="https://github.com/inSeas0n/deletion-labs-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/deletion-labs-frontier/ci.yml?branch=main&amp;style=flat-square&amp;label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%7C_CC0--1.0_%7C_CC--BY--4.0-5f6368?style=flat-square" alt="Hybrid License"></a>
  <a href="https://jordanendres.com/records#deletion-labs"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7c3aed?style=flat-square" alt="Showcase"></a>
  <a href="https://jordanendres.com/papers/deletion-labs-frontier.pdf"><img src="https://img.shields.io/badge/Preprint-15_pp_PDF-d93025?style=flat-square" alt="Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar I · Geometry](https://jordanendres.com/records) · Related: [`probe-codebook-frontier`](https://github.com/inSeas0n/probe-codebook-frontier) · [`erasure-frames-frontier`](https://github.com/inSeas0n/erasure-frames-frontier) · [`complex-projective-frontier`](https://github.com/inSeas0n/complex-projective-frontier) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# Deletion-LABS Frontier (`P102`)

Formal, analytic, and cryptographically audited study of deletion-robust Low-Autocorrelation Binary Sequences (MinMax Arena `P102`), minimizing worst-case aperiodic sidelobe energy $`E_{\mathrm{del}}(s) = \max_{0 \le p < n} E(s^{(-p)})`$ and maximizing deletion merit factor $`F_{\mathrm{del}}(s) = (n-1)^2 / (2 E_{\mathrm{del}}(s))`$. Combines 26 pure `Init`-only Lean 4.36.0 theorems, exact $`t = 1, 2`$ Rotated Legendre ceilings, Fresnel chirp $`\zeta(5)`$ resonance theory, certified exact global optima through $`n = 47`$ (`256×` beyond `n = 39`), and the first verified $`F_{\mathrm{del}} > 3.00`$ binary witness at $`n = 200`$.

| Claim / Frontier Domain | Epistemic Tier | Verified Result | Primary Artifact |
| :--- | :--- | :--- | :--- |
| **Formal Kernel Proofs** | Tier 1 (`Init`-only Lean 4.36.0) | **26** zero-sorry theorems + **3/3** failing negative controls (`0 sorryAx`) | [`lean/DeletionLabs.lean`](lean/DeletionLabs.lean) |
| **Rotated Legendre Ceilings** | Tier 2 (Mixed Weil + SymPy/Bernstein) | Exact $`t=1`$ **`12/7`** (`1.7143`) & 13-chamber $`t=2`$ **`1.3061`** (`-78.23%`) | [`python/verify_analytic_breakthroughs.py`](python/verify_analytic_breakthroughs.py) |
| **Fresnel Chirp Theory** | Tier 2 / Tier 3 (`n <= 262,144`) | Unimodular $`\sim \frac{\pi}{2(2t+1)}\sqrt{n}`$; universal $`\zeta(5)`$ floor **`2.9411`** + `(1,-3;3,3)` resonance | [`docs/PROOFS.md`](docs/PROOFS.md) |
| **Exact Optima `n = 40..47`** | Tier 2 (SHA-256 Shards + C++20 Audit) | **8/8** exact optima (`E* = 299..411`), **1,192** audited shards, `190.25 Gseq/s` | [`docs/FRONTIER.md`](docs/FRONTIER.md) |
| **Blind Discovery `n = 200`** | Tier 3 (`sm_89` $`L_4`$-Tabu + PT) | First verified $`F_{\mathrm{del}} > 3.00`$: **`3.0188`** ($`E_{\mathrm{del}} = 6559`$, `+252` cliff) | [`results/phase2_v1/phase2_verified_dossier.json`](results/phase2_v1/phase2_verified_dossier.json) |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/frontier-chart-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/frontier-chart-light.svg">
    <img alt="Deletion-LABS Frontier (P102) Exact Optima Through n=47 and Asymptotic Ceilings" src="assets/frontier-chart-light.svg" width="100%">
  </picture>
</p>

---

## 60-Second CPU Verification

Run the complete read-only CPU verification suite (26 Lean 4.36.0 theorems + 3 failing negative controls, pure-Python exact witness & 435 single-bit tamper audit, SymPy $`t = 1, 2`$ Legendre & Fresnel $`\zeta(5)`$ proofs, and LF `SHA256SUMS.txt` check):

```bash
python3 verify_all.py

# Optional: build zero-shared-code C++20 auditor and audit all 1,192 SHA-256 outer shards (n=40..47)
g++ -O3 -std=c++20 -Wall -Wextra -o cpp/independent_shard_auditor cpp/independent_shard_auditor.cpp
python3 verify_all.py --audit-shards --subtree-checks 4
```

---

## Deep-Dive Documentation & Citation

- **Exact Optima (`n = 40..47`), `n = 100..200` Witnesses & Repo Tree:** [`docs/FRONTIER.md`](docs/FRONTIER.md)
- **Epistemic Tiers 1–3, Analytic Theorems & Per-Layer Commands:** [`docs/PROOFS.md`](docs/PROOFS.md)
- **Ada `sm_89` SWAR+`dp4a` & $`L_4`$-Tabu Engineering Blueprint:** [`docs/sm89_exact_and_l4_tabu_blueprint.md`](docs/sm89_exact_and_l4_tabu_blueprint.md)
- **Mathematical & Algorithmic Discovery Digest:** [`docs/hippo_discovery_digest.md`](docs/hippo_discovery_digest.md)
- **Machine Index & Agent Invariants:** [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`SHA256SUMS.txt`](SHA256SUMS.txt)
- **Monograph (`CC-BY-4.0`):** [`paper/deletion_labs.tex`](paper/deletion_labs.tex) · [15-page Open-Access PDF (`jordanendres.com`)](https://jordanendres.com/papers/deletion-labs-frontier.pdf)

<details>
<summary>BibTeX Citation (v1.0.0 · Zenodo DOI 10.5281/zenodo.25193546)</summary>

```bibtex
@software{endres2026deletionlabs,
  author       = {Jordan D. Endres},
  title        = {Deletion-Robust Low-Autocorrelation Binary Sequences: Exact Symmetry Collapse, General t-Deletion Legendre Ceilings, Fresnel Chirp zeta(5) Resonance Theory, and Exact Optima Through n = 47},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25193546},
  url          = {https://doi.org/10.5281/zenodo.25193546}
}
```

</details>

- **Author & Archival Identity:** Jordan D. Endres (`Independent Researcher`, [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com)) · Concept DOI [`10.5281/zenodo.25193545`](https://doi.org/10.5281/zenodo.25193545)
- **Hybrid Licensing:** Code, Lean 4 proofs & solvers — **MIT** ([`LICENSE`](LICENSE)) · Verified witnesses, shard ledgers & datasets — **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)) · Monograph (`paper/`) & docs (`docs/`) — **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0))

---

*AI Assistance Disclosure: Research tooling, formalization scripts, and manuscript drafts are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed.*

*Affiliation Disclaimer: This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.*
