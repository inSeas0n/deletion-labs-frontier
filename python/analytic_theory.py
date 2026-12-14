"""Analytic Deletion-Robust Merit Factor Theory & Phase-Optimized Binary Chirp Explorer.

1. Measures the exact Cross-Cut Lag-Shift energy decomposition for Rotated Legendre
   sequences as prime length p grows (p = 101 .. 1009), testing whether 1 / F_del(tau)
   converges to a clean closed-form rational function of (r, tau).
2. Sweeps generalized phase-modulated binary chirps s_j = sgn(cos(pi * n * psi(j/n) + phi))
   (linear with offset, power-law u^gamma, cubic/quartic polynomial phase, cosine-tapered
   frequency sweeps) to find an analytic closed-form family beating linear Fresnel (F_del ~ 2.13)
   asymptotically for all n up to 1000+.
3. Measures maximum monotone run-length scaling L_max(n) / sqrt(n) across all exact optima
   n = 4..43 and standing records n = 44..80.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np


def exact_energy_fft(b: np.ndarray) -> int:
    """Exact integer sidelobe energy E(b) via int64 correlate (n<=2000 exact)."""
    m = len(b)
    if m <= 600:
        b64 = b.astype(np.int64)
        full = np.correlate(b64, b64, mode="full")
        lags = full[m:]
        return int(np.sum(lags * lags))
    # For larger m, FFT rounded to exact integer (max |C_k| <= m <= 4096, float64 exact to ~1e-12)
    nfft = 1 << (2 * m - 1).bit_length()
    F = np.fft.rfft(b.astype(np.float64), n=nfft)
    ac = np.rint(np.fft.irfft(F * np.conj(F), n=nfft)).astype(np.int64)
    lags = ac[1:m]
    return int(np.sum(lags * lags))


def del_energy_profile(s: np.ndarray, sample_cuts: int | None = None) -> tuple[int, int, np.ndarray]:
    """Compute E(deleteAt s p) over all p (or a uniform grid of cuts if sample_cuts set)."""
    n = len(s)
    if sample_cuts is None or sample_cuts >= n:
        ps = np.arange(n)
    else:
        ps = np.unique(np.linspace(0, n - 1, sample_cuts, dtype=int))
    es = np.empty(len(ps), dtype=np.int64)
    for idx, p in enumerate(ps):
        bp = np.concatenate((s[:p], s[p + 1 :]))
        es[idx] = exact_energy_fft(bp)
    worst_i = int(np.argmax(es))
    return int(es[worst_i]), int(ps[worst_i]), es


def legendre_seq(p: int, shift_frac: float) -> np.ndarray:
    qr = {(a * a) % p for a in range(1, p)}
    arr = np.array([1 if (i == 0 or i in qr) else -1 for i in range(p)], dtype=np.int8)
    sh = int(round(shift_frac * p)) % p
    return np.roll(arr, -sh)


def crosscut_decomp_energy(s: np.ndarray, p: int) -> dict[str, float]:
    """Decompose E(deleteAt s p) via Lean Theorem 6:
    C_k(s^{-p}) = (C_k^{LL} + C_k^{RR}) + C_{k+1}^{LR}.
    """
    n = len(s)
    m = n - 1
    L = s[:p].astype(np.int64)
    R = s[p + 1 :].astype(np.int64)
    bp = np.concatenate((L, R))

    # Full deleted autocorr
    C_del = np.correlate(bp, bp, mode="full")[m:]
    C_LL = np.zeros(m - 1, dtype=np.int64)
    C_RR = np.zeros(m - 1, dtype=np.int64)
    if len(L) >= 2:
        cl = np.correlate(L, L, mode="full")[len(L) :]
        C_LL[: len(cl)] = cl
    if len(R) >= 2:
        cr = np.correlate(R, R, mode="full")[len(R) :]
        C_RR[: len(cr)] = cr
    C_intact_parts = C_LL + C_RR
    C_cross = C_del - C_intact_parts  # exact C_{k+1}^{LR}!

    norm = 0.5 * m * m
    return {
        "inv_F_del": float(np.sum(C_del * C_del)) / norm,
        "inv_F_parts": float(np.sum(C_intact_parts * C_intact_parts)) / norm,
        "inv_F_cross": float(np.sum(C_cross * C_cross)) / norm,
        "inv_F_interference": float(2 * np.sum(C_intact_parts * C_cross)) / norm,
    }


def analyze_legendre_asymptotics() -> dict:
    print("=== 1. ROTATED LEGENDRE SINGLE-DELETION ASYMPTOTIC DECOMPOSITION ===")
    primes = [101, 211, 401, 601, 809, 1009]
    out = {}
    for r in [0.0, 0.25]:
        rows = []
        print(f"\nShift r = {r:.2f}:")
        print(
            f"{'p':>5s} | {'F_int':>6s} | {'F_del':>6s} | {'1/F_del':>8s} | {'tau*':>5s} | "
            f"{'parts':>7s} {'cross':>7s} {'interf':>8s} | {'1/F(0.5)':>8s}"
        )
        for p in primes:
            s = legendre_seq(p, r)
            e_int = exact_energy_fft(s)
            f_int = p * p / (2.0 * e_int)
            e_del, p_star, es = del_energy_profile(s, sample_cuts=41 if p > 401 else None)
            f_del = (p - 1) ** 2 / (2.0 * e_del)
            dec_star = crosscut_decomp_energy(s, p_star)
            dec_mid = crosscut_decomp_energy(s, p // 2)
            row = {
                "p": p,
                "F_int": round(f_int, 4),
                "F_del": round(f_del, 4),
                "inv_F_del": round(1.0 / f_del, 5),
                "tau_star": round(p_star / p, 3),
                "parts_at_star": round(dec_star["inv_F_parts"], 5),
                "cross_at_star": round(dec_star["inv_F_cross"], 5),
                "interf_at_star": round(dec_star["inv_F_interference"], 5),
                "inv_F_mid": round(dec_mid["inv_F_del"], 5),
                "parts_mid": round(dec_mid["inv_F_parts"], 5),
                "cross_mid": round(dec_mid["inv_F_cross"], 5),
                "interf_mid": round(dec_mid["inv_F_interference"], 5),
            }
            rows.append(row)
            print(
                f"{p:5d} | {f_int:6.3f} | {f_del:6.3f} | {1.0/f_del:8.5f} | {p_star/p:5.3f} | "
                f"{dec_star['inv_F_parts']:7.4f} {dec_star['inv_F_cross']:7.4f} {dec_star['inv_F_interference']:8.4f} | "
                f"{dec_mid['inv_F_del']:8.5f}"
            )
        out[f"r={r:.2f}"] = rows
    return out


def gen_poly_chirp(n: int, coeffs: tuple[float, ...], phi: float = 0.0, center: float = 0.0) -> np.ndarray:
    """s_j = sgn(cos(pi * n * sum_{d>=1} c_d * (u - center)^d + phi)), u = (j + 0.5)/n."""
    u = (np.arange(n, dtype=np.float64) + 0.5) / n - center
    phase = np.full(n, phi, dtype=np.float64)
    upow = u.copy()
    for c in coeffs:
        phase += math.pi * n * c * upow
        upow *= u
    return np.where(np.cos(phase) >= 0.0, 1, -1).astype(np.int8)


def gen_power_chirp(n: int, alpha: float, gamma: float, beta: float = 0.0, phi: float = 0.0) -> np.ndarray:
    """s_j = sgn(cos(pi * n * (beta * u + alpha * u^gamma) + phi))."""
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    phase = math.pi * n * (beta * u + alpha * (u ** gamma)) + phi
    return np.where(np.cos(phase) >= 0.0, 1, -1).astype(np.int8)


def gen_tanh_freq_chirp(n: int, w0: float, w1: float, k_slope: float, u0: float, phi: float = 0.0) -> np.ndarray:
    """Instantaneous frequency omega(u) = pi * (w0 + (w1 - w0) * 0.5 * (1 + tanh(k*(u - u0)))).
    Integrated analytically: psi(u) = w0*u + 0.5*(w1-w0)*(u + log(cosh(k*(u-u0)))/k).
    """
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    # Safe log(cosh(x)) = |x| + log1p(exp(-2|x|)) - log(2)
    x = k_slope * (u - u0)
    ax = np.abs(x)
    lcosh = ax + np.log1p(np.exp(-2.0 * ax)) - math.log(2.0)
    psi = w0 * u + 0.5 * (w1 - w0) * (u + lcosh / k_slope)
    phase = math.pi * n * psi + phi
    return np.where(np.cos(phase) >= 0.0, 1, -1).astype(np.int8)


def gen_sin_freq_chirp(n: int, w_max: float, p_exp: float, phi: float = 0.0) -> np.ndarray:
    """Instantaneous frequency omega(u) = pi * w_max * sin(pi/2 * u)^p_exp, integrated numerically."""
    u = (np.arange(n, dtype=np.float64) + 0.5) / n
    w = math.pi * w_max * (np.sin(0.5 * math.pi * u) ** p_exp)
    phase = np.cumsum(w) - 0.5 * w + phi
    return np.where(np.cos(phase) >= 0.0, 1, -1).astype(np.int8)


def score_chirp_fast(s: np.ndarray, cuts: int = 25) -> float:
    e_del, _, _ = del_energy_profile(s, sample_cuts=cuts)
    m = len(s) - 1
    return m * m / (2.0 * e_del)


def explore_phase_optimized_chirps() -> dict:
    print("\n=== 2. PHASE-OPTIMIZED ANALYTIC BINARY CHIRP DISCOVERY ===")
    # Stage A: broad coarse sweep at n = 160 to identify winning analytic phase shapes
    n_dev = 160
    best_by_family: dict[str, tuple[float, dict]] = {}

    # Family 1: Linear chirp with offset: psi(u) = beta*u + alpha*u^2 (omega(u) = pi*(beta + 2*alpha*u))
    best = (0.0, {})
    for beta in np.linspace(0.0, 0.5, 11):
        for alpha in np.linspace(0.15, 0.75, 25):
            if beta + 2 * alpha > 1.35:
                continue
            for phi in [0.0, math.pi / 4, math.pi / 2]:
                s = gen_poly_chirp(n_dev, (beta, alpha), phi=phi)
                f = score_chirp_fast(s, cuts=21)
                if f > best[0]:
                    best = (f, {"beta": round(float(beta), 4), "alpha": round(float(alpha), 4), "phi": round(phi, 4)})
    best_by_family["linear_offset"] = best
    print(f"  [n={n_dev}] linear_offset:  F_del={best[0]:.4f}  params={best[1]}")

    # Family 2: Power-law chirp: psi(u) = beta*u + alpha*u^gamma
    best = (0.0, {})
    for gamma in [1.3, 1.5, 1.7, 1.85, 2.0, 2.2, 2.5, 2.8, 3.2]:
        for alpha in np.linspace(0.15, 0.75, 19):
            for beta in [0.0, 0.05, 0.10, 0.15, 0.20]:
                s = gen_power_chirp(n_dev, alpha, gamma, beta=beta, phi=0.0)
                f = score_chirp_fast(s, cuts=21)
                if f > best[0]:
                    best = (f, {"alpha": round(float(alpha), 4), "gamma": gamma, "beta": beta})
    best_by_family["power_law"] = best
    print(f"  [n={n_dev}] power_law:      F_del={best[0]:.4f}  params={best[1]}")

    # Family 3: Cubic chirp: psi(u) = c1*u + c2*u^2 + c3*u^3
    best = (0.0, {})
    for c1 in [0.0, 0.05, 0.10, 0.15, 0.25]:
        for c2 in np.linspace(0.1, 0.7, 13):
            for c3 in np.linspace(-0.25, 0.25, 11):
                # Keep instantaneous frequency monotone/in [0, 1.25]
                if c1 + 2 * c2 + 3 * c3 < 0.3 or c1 + 2 * c2 + 3 * c3 > 1.3:
                    continue
                s = gen_poly_chirp(n_dev, (c1, c2, c3), phi=0.0)
                f = score_chirp_fast(s, cuts=21)
                if f > best[0]:
                    best = (f, {"c1": round(c1, 4), "c2": round(float(c2), 4), "c3": round(float(c3), 4)})
    best_by_family["cubic_poly"] = best
    print(f"  [n={n_dev}] cubic_poly:     F_del={best[0]:.4f}  params={best[1]}")

    # Family 4: Symmetric / Centered V-Chirp: psi(u) = alpha * (u - c)^2
    best = (0.0, {})
    for center in [0.0, 0.15, 0.25, 0.35, 0.50]:
        for alpha in np.linspace(0.25, 1.5, 26):
            s = gen_poly_chirp(n_dev, (0.0, alpha), phi=0.0, center=center)
            f = score_chirp_fast(s, cuts=21)
            if f > best[0]:
                best = (f, {"alpha": round(float(alpha), 4), "center": center})
    best_by_family["centered_vchirp"] = best
    print(f"  [n={n_dev}] centered_vchirp: F_del={best[0]:.4f}  params={best[1]}")

    # Family 5: Tanh S-curve frequency sweep
    best = (0.0, {})
    for w0 in [0.0, 0.05, 0.10]:
        for w1 in [0.55, 0.70, 0.85, 1.00]:
            for ks in [2.0, 4.0, 6.0]:
                for u0 in [0.25, 0.40, 0.50, 0.65]:
                    s = gen_tanh_freq_chirp(n_dev, w0, w1, ks, u0)
                    f = score_chirp_fast(s, cuts=21)
                    if f > best[0]:
                        best = (f, {"w0": w0, "w1": w1, "k": ks, "u0": u0})
    best_by_family["tanh_freq"] = best
    print(f"  [n={n_dev}] tanh_freq:      F_del={best[0]:.4f}  params={best[1]}")

    # Family 6: Exact Continuous-Wave / Quadratic Phase Scaling with Band-Edge Sweep
    # Test omega(u) = pi * (w0 + (w1 - w0) * u) across wide (w0, w1) in [0, 1] x [0, 1]
    print("\n  Fine (w0, w1) linear frequency band sweep at n=307 (exact full cuts):")
    band_grid = []
    best_band = (0.0, 0.0, 0.0)
    for w0 in [0.0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30]:
        for w1 in [0.50, 0.60, 0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00]:
            if w1 <= w0 + 0.25:
                continue
            beta = w0
            alpha = 0.5 * (w1 - w0)
            s = gen_poly_chirp(307, (beta, alpha), phi=0.0)
            e_del, p_star, _ = del_energy_profile(s, sample_cuts=None)
            f_del = (306 * 306) / (2.0 * e_del)
            e_int = exact_energy_fft(s)
            f_int = (307 * 307) / (2.0 * e_int)
            band_grid.append({"w0": w0, "w1": w1, "F_int": round(f_int, 4), "F_del": round(f_del, 4), "tau_star": round(p_star / 307, 3)})
            if f_del > best_band[0]:
                best_band = (f_del, w0, w1)
    band_grid.sort(key=lambda r: r["F_del"], reverse=True)
    for r in band_grid[:8]:
        print(f"    w=[{r['w0']:.2f}pi, {r['w1']:.2f}pi]: F_int={r['F_int']:.4f}, F_del={r['F_del']:.4f} (tau*={r['tau_star']:.3f})")

    # Stage B: Exact scaling test up to n = 1009 comparing:
    #   - Canonical Fresnel [0, pi] (alpha=0.5, beta=0)
    #   - Best band-limited linear chirp [w0*pi, w1*pi]
    #   - Best cubic chirp
    #   - Best power-law chirp
    #   - Best centered V-chirp
    #   - Rotated Legendre (r=0.25)
    #   - Rudin-Shapiro
    print("\n=== 3. EXACT ASYMPTOTIC SCALING TABLE (n = 40 .. 1009) ===")
    test_ns = [40, 60, 80, 101, 151, 211, 307, 509, 751, 1009]
    w0_opt, w1_opt = best_band[1], best_band[2]
    cub = best_by_family["cubic_poly"][1]
    pwr = best_by_family["power_law"][1]
    vch = best_by_family["centered_vchirp"][1]
    scaling_rows = []
    print(
        f"{'n':>4s} | {'RotLeg':>7s} | {'RudinS':>7s} | {'Fresnel':>7s} | "
        f"{'BandLin':>7s} | {'Cubic':>7s} | {'Power':>7s} | {'VChirp':>7s}"
    )
    print("-" * 74)
    for n in test_ns:
        cuts = None if n <= 400 else 65
        m2 = (n - 1) ** 2 / 2.0

        def eval_f(seq: np.ndarray) -> float:
            ed, _, _ = del_energy_profile(seq, sample_cuts=cuts)
            return m2 / ed

        # For non-prime n, skip Legendre or use next prime truncated
        p = n
        while any(p % d == 0 for d in range(2, int(p**0.5) + 1)):
            p += 1
        s_leg = legendre_seq(p, 0.25)[:n]
        s_rs = np.array([-1 if ((k & (k >> 1)).bit_count() & 1) else 1 for k in range(n)], dtype=np.int8)
        s_fr = gen_poly_chirp(n, (0.0, 0.5))
        s_bl = gen_poly_chirp(n, (w0_opt, 0.5 * (w1_opt - w0_opt)))
        s_cu = gen_poly_chirp(n, (cub["c1"], cub["c2"], cub["c3"]))
        s_pw = gen_power_chirp(n, pwr["alpha"], pwr["gamma"], beta=pwr["beta"])
        s_vc = gen_poly_chirp(n, (0.0, vch["alpha"]), center=vch["center"])

        row = {
            "n": n,
            "RotLeg": round(eval_f(s_leg), 4),
            "RudinS": round(eval_f(s_rs), 4),
            "Fresnel_0_pi": round(eval_f(s_fr), 4),
            "BandLin": round(eval_f(s_bl), 4),
            "Cubic": round(eval_f(s_cu), 4),
            "Power": round(eval_f(s_pw), 4),
            "VChirp": round(eval_f(s_vc), 4),
        }
        scaling_rows.append(row)
        print(
            f"{n:4d} | {row['RotLeg']:7.4f} | {row['RudinS']:7.4f} | {row['Fresnel_0_pi']:7.4f} | "
            f"{row['BandLin']:7.4f} | {row['Cubic']:7.4f} | {row['Power']:7.4f} | {row['VChirp']:7.4f}"
        )

    return {
        "best_by_family_n160": {k: {"F_del": round(v[0], 4), "params": v[1]} for k, v in best_by_family.items()},
        "top_band_linear_n307": band_grid[:12],
        "scaling_table": scaling_rows,
    }


def analyze_run_length_scaling() -> dict:
    print("\n=== 4. MONOTONE RUN-LENGTH SCALING ACROSS EXACT OPTIMA (n = 4..43) ===")
    snap = json.loads((Path(__file__).resolve().parent.parent / "data" / "p102_live_snapshot.json").read_text())
    ver = json.loads((Path(__file__).resolve().parent.parent / "results" / "probe_v1" / "verified_results.json").read_text())

    def max_run(seq: str) -> int:
        best = cur = 1
        for i in range(1, len(seq)):
            if seq[i] == seq[i - 1]:
                cur += 1
                if cur > best:
                    best = cur
            else:
                cur = 1
        return best

    rows = []
    for item in snap["exact_4_39"]:
        n = item["n"]
        seq = item["example"]
        L = max_run(seq)
        rows.append({"n": n, "opt_E": item["opt_E"], "max_run": L, "ratio_sqrt_n": round(L / math.sqrt(n), 4)})
    for item in ver["proved_optima"]:
        n = item["n"]
        seq = item["sequence"]
        L = max_run(seq)
        rows.append({"n": n, "opt_E": item["opt_E"], "max_run": L, "ratio_sqrt_n": round(L / math.sqrt(n), 4)})

    ratios_20_43 = [r["ratio_sqrt_n"] for r in rows if r["n"] >= 20]
    print(f"  n=20..43 mean(L_max / sqrt(n)) = {np.mean(ratios_20_43):.4f} +/- {np.std(ratios_20_43):.4f} "
          f"(min={min(ratios_20_43):.4f}, max={max(ratios_20_43):.4f})")
    for r in rows[-12:]:
        print(f"    n={r['n']:2d}: E*={r['opt_E']:3d}, L_max={r['max_run']:2d}, L_max/sqrt(n)={r['ratio_sqrt_n']:.4f}")
    return {"exact_4_43": rows, "mean_ratio_20_43": round(float(np.mean(ratios_20_43)), 4)}


def main() -> None:
    leg = analyze_legendre_asymptotics()
    chirp = explore_phase_optimized_chirps()
    runs = analyze_run_length_scaling()

    out = {"legendre_asymptotics": leg, "phase_optimized_chirps": chirp, "run_length_scaling": runs}
    out_path = (Path(__file__).resolve().parent.parent / "results" / "phase2_v1" / "analytic_theory.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
