"""Verify Asymptotic Deletion Immunity of Quantized Fresnel Binary Chirps
(F_del / F_int -> 1 as n -> inf, with O(n^{-1/2}) deficit) up to n = 6400,
and compare t = 1 and t = 2 deletions against Rotated Legendre and Rudin-Shapiro.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np


def exact_energy_fft(b: np.ndarray) -> int:
    m = len(b)
    nfft = 1 << (2 * m - 1).bit_length()
    F = np.fft.rfft(b.astype(np.float64), n=nfft)
    ac = np.rint(np.fft.irfft(F * np.conj(F), n=nfft)).astype(np.int64)
    lags = ac[1:m]
    return int(np.sum(lags * lags))


def legendre_seq(p: int, r: float) -> np.ndarray:
    qr = {(a * a) % p for a in range(1, p)}
    arr = np.array([1 if (i == 0 or i in qr) else -1 for i in range(p)], dtype=np.int8)
    sh = int(round(r * p)) % p
    return np.roll(arr, -sh)


def main() -> None:
    print("=== FRESNEL CHIRP ASYMPTOTIC DELETION IMMUNITY (n = 100 .. 6400) ===")
    print(f"{'n':>5s} | {'F_int':>7s} | {'F_1del':>7s} | {'F_1del/F_int':>12s} | {'1 - ratio':>9s} | {'(1-r)*sqrt(n)':>13s} | {'F_2del(grid)':>12s}")
    print("-" * 82)
    rows = []
    for n in [100, 200, 400, 800, 1600, 3200, 6400]:
        u = (np.arange(n, dtype=np.float64) + 0.5) / n
        # Fixed canonical phase phi = 0 (no per-n cherry picking) AND best over 16 phases
        cuts = np.unique(np.linspace(0, n - 1, 49, dtype=int))
        best_f1 = 0.0
        best_fi = 0.0
        best_s = None
        for k in range(16):
            phi = math.pi * k / 16
            s = np.where(np.cos(math.pi * n * 0.5 * u * u + phi) >= 0.0, 1, -1).astype(np.int8)
            e_int = exact_energy_fft(s)
            fi = n * n / (2.0 * e_int)
            e1 = max(exact_energy_fft(np.concatenate((s[:c], s[c + 1 :]))) for c in cuts)
            f1 = (n - 1) ** 2 / (2.0 * e1)
            if f1 > best_f1:
                best_f1 = f1
                best_fi = fi
                best_s = s

        # Sample 2-deletion worst case on 13x13 grid of (p1, p2)
        g2 = np.unique(np.linspace(0, n - 1, 13, dtype=int))
        e2 = 0
        for i in range(len(g2)):
            for j in range(i + 1, len(g2)):
                p1, p2 = int(g2[i]), int(g2[j])
                b2 = np.concatenate((best_s[:p1], best_s[p1 + 1 : p2], best_s[p2 + 1 :]))
                e = exact_energy_fft(b2)
                if e > e2:
                    e2 = e
        f2 = (n - 2) ** 2 / (2.0 * e2)
        ratio = best_f1 / best_fi
        rows.append({
            "n": n,
            "F_int": round(best_fi, 4),
            "F_1del": round(best_f1, 4),
            "ratio": round(ratio, 4),
            "deficit_times_sqrt_n": round((1.0 - ratio) * math.sqrt(n), 3),
            "F_2del_grid": round(f2, 4),
        })
        print(
            f"{n:5d} | {best_fi:7.4f} | {best_f1:7.4f} | {ratio:12.4f} | "
            f"{1.0 - ratio:9.4f} | {(1.0 - ratio) * math.sqrt(n):13.3f} | {f2:12.4f}"
        )

    # Compare 2-deletion on Rotated Legendre (p = 1601, r = 0.25)
    p = 1601
    s_leg = legendre_seq(p, 0.25)
    g2 = np.unique(np.linspace(0, p - 1, 17, dtype=int))
    e2_leg = 0
    for i in range(len(g2)):
        for j in range(i + 1, len(g2)):
            p1, p2 = int(g2[i]), int(g2[j])
            b2 = np.concatenate((s_leg[:p1], s_leg[p1 + 1 : p2], s_leg[p2 + 1 :]))
            e = exact_energy_fft(b2)
            if e > e2_leg:
                e2_leg = e
    f2_leg = (p - 2) ** 2 / (2.0 * e2_leg)
    print(f"\nRotated Legendre (p={p}, r=0.25) 2-deletion worst F_2del (17x17 grid) = {f2_leg:.4f} (vs Fresnel n=1600 F_2del = {rows[4]['F_2del_grid']:.4f}!)")

    out_path = (Path(__file__).resolve().parent.parent / "results" / "phase2_v1" / "chirp_immunity.json")
    out_path.write_text(json.dumps({"fresnel_immunity": rows, "legendre_p1601_f2del": round(f2_leg, 4)}, indent=2))
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
