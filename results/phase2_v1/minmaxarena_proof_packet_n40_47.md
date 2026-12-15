<!-- [LOCAL DRY-RUN — DO NOT POST TO MINMAXARENA.COM WITHOUT EXPLICIT HUMAN APPROVAL] -->

# Proof of Exact Global Optimality for P102 (`single-deletion-autocorrelation`), $n = 40..47$

- **Author:** Jordan D. Endres (Independent Researcher, ORCID `0009-0007-1081-324X`, `jdendres93@gmail.com`)
- **Date:** 2026-12-14
- **Permanent Archive (Zenodo):** `v1.0.0` DOI [`10.5281/zenodo.25193546`](https://doi.org/10.5281/zenodo.25193546) (Concept DOI [`10.5281/zenodo.25193545`](https://doi.org/10.5281/zenodo.25193545))
- **Repository (CI-Verified):** [`github.com/inSeas0n/deletion-labs-frontier`](https://github.com/inSeas0n/deletion-labs-frontier)
- **Problem:** MinMax Arena `P102` — Low autocorrelation after one deletion (`single-deletion-autocorrelation`)
- **Scope:** Exhaustive exact global optimality certification across **8 consecutive lengths $n = 40..47$** ($2^{47} \approx 1.41 \times 10^{14}$ binary sequences, $256\times$ beyond the prior $n = 39$ exact frontier), confirming that every standing MinMax Arena record on $n = 40..47$ is globally optimal, alongside exact optimal counts, canonical $\mathbb{Z}_2 \times \mathbb{Z}_2$ orbits, cryptographic SHA-256 shard ledgers, and **26 machine-checked Lean 4.36.0 theorems + 3 failing negative controls**.
- **Status:** Ready for submission (archived under permanent Zenodo DOI; awaiting explicit human submission).

---

## 1. Summary of Newly Certified Exact Global Optima ($n = 40..47$)

All counts `#(x_0 = 1)` follow the exact MinMax Arena baseline convention (number of optimal sequences with leading bit `1`, before dividing out reversal; exact $\mathbb{Z}_2 \times \mathbb{Z}_2$ orbit count is `#(x_0 = 1) / 2` since no optimal witness at $n = 40..47$ is self-reversible or anti-self-reversible).

| $n$ | Certified $E_{\mathrm{del}}^{\ast}$ | $F_{\mathrm{del}}^{\ast}$ | `#(x_0 = 1)` | Unique Orbits | GPU Time (s) | Eff. Gseq/s | 1-Flip Cliff | Shards Audited | Canonical Witness(es) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 40 | **299** | 2.5435 | 2 | 1 | 3.10 | 177.28 | +88 | 33 / 33 | `1111111111000011110010101011001100110101` |
| 41 | **316** | 2.5316 | 2 | 1 | 9.77 | 112.57 | +84 | 33 / 33 | `11111111100001111001010101100011001100101` |
| 42 | **320** | 2.6266 | 2 | 1 | 18.34 | 119.89 | +84 | 33 / 33 | `101010100000010000111100001001111001100110` |
| 43 | **349** | 2.5272 | 4 | 2 | 39.43 | 111.55 | +48 / +56 | 65 / 65 | `1011010000010111111101011110001110011001101`<br>`1010111111111000001110100111001100101100101` |
| 44 | **361** | 2.5609 | 4 | 2 | 80.29 | 109.56 | +100 / +84 | 129 / 129 | `10101000101111000001101101111110111100111001`<br>`10011100111010101000000000111100001011001001` |
| 45 | **374** | 2.5882 | 2 | 1 | 154.84 | 113.61 | +60 | 129 / 129 | `110011100111010101000000000111100001011001001` |
| 46 | **394** | 2.5698 | 2 | 1 | 193.15 | 182.16 | +72 | 257 / 257 | `1010100011001110011111101111110000011011011010` |
| 47 | **411** | 2.5742 | 2 | 1 | 369.87 | 190.25 | +32 | 513 / 513 | `10101011100111001100000010000001111100100100101` |

Notable structural observation: the unique optimal orbit at $n = 45$ is an exact 1-bit prefix extension (`1` prepended) of $n = 44$ Orbit 2.

---

## 2. Proof Method & Machine-Checked Algebra

1. **Formal Verification of Every Algebraic Reduction (`lean/DeletionLabs.lean` + `lean/neg/`):**
   Compiled in Init-only Lean 4.36.0 (`lean -D warningAsError=true -D warn.sorry=true`, zero `sorryAx`, **26 theorems** paired with **3 failing negative `.lean` controls**), directly certifying:
   - Exact order-4 symmetry group $\mathbb{Z}_2 \times \mathbb{Z}_2 = \langle s \mapsto -s, s \mapsto s^R \rangle$, 2-block and 3-block Cross-Cut Lag-Shift Decompositions, and strict alternating-flip breaking (`altFlip_breaks_delEnergy` at $n = 4$: $1 \neq 5$, `altFlip_breaks_delEnergyT2` at $n = 6$: $6 \neq 14$).
   - Exact mod-4 parity $E_{t\text{-del}}(s) \equiv \lfloor(n-t)/2\rfloor \pmod 4$, guaranteeing every strict beat drops $E_{\mathrm{del}}$ by at least $4$.
   - Exact $p = 0 \to p = n-1$ endpoint shift, Gray-code single-bit flip $\Delta E_0$ identity (`autocorr_flipAt`, `gray_sq_delta`), Multi-Deletion Mertens pruning soundness (`multi_del_prune_sound`), and exact integer / $\mathbb{Z}[\sqrt{71}]$ algebraic certificates for the $t = 1$ ($12/7$) and $t = 2$ ($1.3061$) Rotated Legendre ceilings.
2. **Exact Zero-Spill GPU Search Engine (`cuda/p102_gpu_exact_v2.cu`):**
   - Executed on a single NVIDIA RTX 4070 Ti SUPER (`sm_89`, `< 8 MiB` VRAM), compiled via NVRTC 13.0 without `--use_fast_math`, **0 bytes** of local/register spills across all $n \le 47$.
   - Exact $|G|=4$ canonical outside-in partition ($s_0 = +1$, outer pairs $(s_d, s_{n-1-d})$ with reversal symmetry tracking `sym_state`; `sym_state=1` emits exact multiplicity $2$ and `sym_state=0` performs exact `__brevll` canonical tie-break on hits).
   - Bias-$`+64`$ `uint8` SWAR packing (4 lags per `uint32_t`, carry-free for all $n \le 58$) + 1-cycle PTX `dp4a.u32.u32` Gray updates + warp-uniform `__shared__` mask table + 50%-step compile-time odd unrolling.
   - Resumable outer-shard dispatch emitting a deterministic JSONL ledger containing an inline FIPS-180-4 SHA-256 digest of every outer-task `uint64_t[]` shard buffer.

---

## 3. Multi-Layer Independent Audit Summary

| Audit Layer | Tool / Scope | Verified Result |
|---|---|---|
| Full-space conservation (`bound=999999`) | `p102_gpu_exact_v2.exe`, $n = 14..18$ | Exact $2^{n-1}$ hits (`8192`, `16384`, `32768`, `65536`, `131072`) |
| Exact parity vs. MinMax Arena $n=4..39$ table | `p102_gpu_exact_v2.exe`, $`n \in \{19,20,26,32,36,39\}`$ | 100% match on $E_{\mathrm{del}}^{\ast}$, `#(x_0=1)`, and witnesses |
| Cross-engine & `--resume` parity | `v1` vs. `v2.2` ($n=40..42$) + resume replay ($n=40$) | 100% bit-for-bit identical witness sets and counts |
| Zero-shared-code C++20 shard & leaf audit | `cpp/independent_shard_auditor.cpp` (plain `std::popcount`) | **1,192 / 1,192** shard SHA-256 matches, **4,194,304** random CPU leaves replayed, **0** unrecorded hits |
| Pure-Python arbitrary-precision & negative controls | `python/verify_phase2_all.py` | 36/36 baselines, 10/10 $n=40..47$ orbits, **4/4** negative controls (**435/435** single-bit corruptions strictly raise $E_{\mathrm{del}}$) |
| Formal & Analytic Verification Suite | `verify_all.py` (Lean 4 + SymPy) | **26/26** zero-sorry Lean theorems, **3/3** negative `.lean` controls rejected, exact $t=1,2$ Legendre & Fresnel $\zeta(5)$ verified |

---

## 4. Cryptographic Outer-Shard Ledger Digests (`results/phase2_v1/shards/`)

| $n$ | $E_{\mathrm{del}}^{\ast}$ | Shards | Ledger File | File SHA-256 (LF) |
|---:|---:|---:|---|---|
| 40 | 299 | 33 | `p102_n40_b299.jsonl` | `c31f28c284a44bc68d72d982fcdb75fbbf675db3eee9be5a1047292771541eba` |
| 41 | 316 | 33 | `p102_n41_b316.jsonl` | `abb8f2e19b1f545abb0b3d83e1022f624f82c4264557f0783adcb0db1a30a5d6` |
| 42 | 320 | 33 | `p102_n42_b320.jsonl` | `5ce4eec86839fc9a130098cbb8dd60dad315bfa82bbef2e5717e273e61cb3a5b` |
| 43 | 349 | 65 | `p102_n43_b349.jsonl` | `ca9db8a62d1c76f5bfe962d5264e6e7b8b82f95e503a96dc01ab9057c9a1a1f0` |
| 44 | 361 | 129 | `p102_n44_b361.jsonl` | `454fda3f4183739a3e04ed6b4eaca7e558a9ea649c336c8bb82470376191cd93` |
| 45 | 374 | 129 | `p102_n45_b374.jsonl` | `c1f7e5736943ce4ac0fa41d1743ca107bdb36b65e38b987a96c0fedbc19680a3` |
| 46 | 394 | 257 | `p102_n46_b394.jsonl` | `f3d44a9fe3ec904579f9d71edab69b06c8db65cf80f778c9fd6b192ef6d52d1e` |
| 47 | 411 | 513 | `p102_n47_b411.jsonl` | `a08f2282b1a2b650bc5053b1ba1f1243cc9eb38e63d6b877527bc155f2aef11d` |

---

## 5. Additional Scientific Context (Non-Record Contributions)

- **Analytic Theory Highlights:** Proves a two-case mixed Weil–Perel'muter cross-shift lemma and general fixed-$`t`$ Rotated Legendre ceiling ($12/7 \approx 1.7143$ at $t=1$; globally Bernstein-certified $(326328 - 852\sqrt{71})/244349 \approx 1.3061$ at $t=2$), unimodular linear chirp $t$-deletion law $F_{t\text{-del}}(z) \sim \frac{\pi}{2(2t+1)}\sqrt{n}$, and $M$-harmonic Fresnel chirp universal $\zeta(5)$ floor ($F_{\mathrm{incoh}} \approx 2.9411$) + Diophantine $(1,-3;3,3)$ resonance verified through $n = 262{,}144$ (predicting analytic $F_{\mathrm{del}} > 3.00$ at $\phi^{\ast} \approx 21.09^{\circ}$).
- **Hardness Audit of Standing $n = 53..80$ Records:** Over $1.6 \times 10^{10}$ exact GPU moves across the 9 largest negative-residual dip instances ($`n \in \{53, 59, 62, 63, 64, 71, 74, 77, 80\}`$) rediscovered $n = 53$ ($E_{\mathrm{del}} = 514$) blind in $5.4\text{ s}$ and found $0/9$ beats, confirming deep isolated basins.
- **New Open Beyond-Arena Benchmarks ($n = 100..200$):** Blind GPU $L_4$-Tabu + Delete-Reinsert search establishes verified reference baselines at $n = 100$ ($1769$, $F_{\mathrm{del}} = 2.7702$), $n = 128$ ($2819$, $2.8608$), $n = 150$ ($3750$, $2.9601$), and **$n = 200$ ($6559$, $F_{\mathrm{del}} = 3.0188$, first verified $> 3.00$ sequence)**.
- **Full Preprint & Reproducibility Kit:** [`paper/deletion_labs.tex`](../../paper/deletion_labs.tex) and [`verify_all.py`](../../verify_all.py) at [`github.com/inSeas0n/deletion-labs-frontier`](https://github.com/inSeas0n/deletion-labs-frontier) (Zenodo `v1.0.0`: [`10.5281/zenodo.25193546`](https://doi.org/10.5281/zenodo.25193546); code MIT, data CC0-1.0, manuscript CC-BY-4.0; AI assistance by Gemini 4 Neon xHigh, all proofs and results human-verified).
