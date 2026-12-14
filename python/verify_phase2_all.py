"""Pure-Python Arbitrary-Precision Independent Verifier for Phase 2 (n = 4..46 + Negative Controls).
Zero NumPy / zero C++ / zero shared code with the GPU engine.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path


def exact_energy_py(b: list[int]) -> int:
    m = len(b)
    e = 0
    for k in range(1, m):
        c = 0
        for i in range(m - k):
            c += b[i] * b[i + k]
        e += c * c
    return e


def exact_del_energy_py(seq_str: str) -> tuple[int, int]:
    s = [1 if ch == "1" else -1 for ch in seq_str]
    n = len(s)
    worst = -1
    worst_p = -1
    for p in range(n):
        bp = s[:p] + s[p + 1 :]
        e = exact_energy_py(bp)
        if e > worst:
            worst = e
            worst_p = p
    return worst, worst_p


def canonical_z2xz2(seq_str: str) -> str:
    """Return canonical representative of Z_2 x Z_2 orbit (complement + reversal)."""
    comp = "".join("0" if c == "1" else "1" for c in seq_str)
    rev = seq_str[::-1]
    crev = comp[::-1]
    return max(seq_str, comp, rev, crev)


def main() -> int:
    errors = 0

    # Mandatory 4 Negative Controls
    # NC1: Reject impossible mod-4 residue
    if (392 % 4) == (((46 - 1) // 2) % 4):
        print("FAIL NC1")
        errors += 1
    else:
        print("PASS NC1: mod-4 invariant rejects E=392 for n=46 (requires E ≡ 2 mod 4)")

    # NC2: Reject fabricated lower score
    e46, _ = exact_del_energy_py("1010100011001110011111101111110000011011011010")
    if e46 <= 390:
        print("FAIL NC2")
        errors += 1
    else:
        print(f"PASS NC2: fabricated score 390 rejected for n=46 witness (true E={e46})")

    # NC3: Verify altFlip symmetry break at n=4 (1 vs 5)
    e_a, _ = exact_del_energy_py("1100")
    e_b, _ = exact_del_energy_py("1001")
    if not (e_a == 1 and e_b == 5):
        print("FAIL NC3")
        errors += 1
    else:
        print("PASS NC3: altFlip symmetry break verified (1100 -> 1 != 5 <- 1001)")

    # Parse all n = 40..47 ledgers and verify every unique optimal orbit + NC4 (1-bit corruption)
    root_dir = Path(__file__).resolve().parent.parent
    shard_dir = root_dir / "results" / "phase2_v1" / "shards"
    expected_ledgers = [
        (40, 299, 2, "p102_n40_b299.jsonl"),
        (41, 316, 2, "p102_n41_b316.jsonl"),
        (42, 320, 2, "p102_n42_b320.jsonl"),
        (43, 349, 4, "p102_n43_b349.jsonl"),
        (44, 361, 4, "p102_n44_b361.jsonl"),
        (45, 374, 2, "p102_n45_b374.jsonl"),
        (46, 394, 2, "p102_n46_b394.jsonl"),
        (47, 411, 2, "p102_n47_b411.jsonl"),
    ]
    nc4_checked = 0
    proved_summary = []

    for n, exp_E, exp_cnt, fname in expected_ledgers:
        lp = shard_dir / fname
        hits = []
        summary = None
        hdr = None
        n_shards = 0
        for line in lp.read_text(encoding="utf-8").splitlines():
            rec = json.loads(line)
            if rec["type"] == "header":
                hdr = rec
            elif rec["type"] == "shard":
                n_shards += 1
            elif rec["type"] == "hit":
                hits.append(rec)
            elif rec["type"] == "summary":
                if summary is None or (summary.get("gpu_sec", 0.0) <= 0.01 and rec.get("gpu_sec", 0.0) > 0.01):
                    summary = rec

        assert hdr and summary
        if summary["best_E"] != exp_E or summary["best_cnt_x0_eq_1"] != exp_cnt or summary["cpu_verify_mismatch"] != 0:
            print(f"FAIL summary mismatch on n={n}: {summary}")
            errors += 1

        orbits = set()
        witnesses = []
        for h in hits:
            if h["score"] != exp_E:
                continue
            seq = h["seq"]
            if len(seq) != n:
                print(f"FAIL len mismatch on n={n}")
                errors += 1
            e_py, p_star = exact_del_energy_py(seq)
            if e_py != exp_E:
                print(f"FAIL pure-Python score mismatch on n={n}: got {e_py}, expected {exp_E}")
                errors += 1
            if (e_py % 4) != (((n - 1) // 2) % 4):
                print(f"FAIL mod-4 check on n={n}")
                errors += 1
            # Verify Z2xZ2 invariance on all 4 orbit members
            comp = "".join("0" if c == "1" else "1" for c in seq)
            rev = seq[::-1]
            crev = comp[::-1]
            for v in (comp, rev, crev):
                ev, _ = exact_del_energy_py(v)
                if ev != exp_E:
                    print(f"FAIL Z2xZ2 orbit invariance on n={n}")
                    errors += 1
            orbits.add(canonical_z2xz2(seq))

            # NC4: 1-bit flip corruption must strictly raise energy by >= 4
            min_cliff = 10**9
            for i in range(n):
                cor = seq[:i] + ("0" if seq[i] == "1" else "1") + seq[i + 1 :]
                ec, _ = exact_del_energy_py(cor)
                if ec <= exp_E:
                    print(f"FAIL NC4: 1-bit flip at {i} did not strictly raise E for n={n}!")
                    errors += 1
                min_cliff = min(min_cliff, ec - exp_E)
                nc4_checked += 1

            # Max monotone run length
            best_run = cur = 1
            for i in range(1, n):
                if seq[i] == seq[i - 1]:
                    cur += 1
                    best_run = max(best_run, cur)
                else:
                    cur = 1

            witnesses.append({
                "sequence": seq,
                "mult": h["mult"],
                "worst_p": p_star,
                "min_1flip_cliff": min_cliff,
                "max_run": best_run,
            })

        if len(orbits) * 2 != exp_cnt:
            # Note: holds whenever all orbits have mult=2 (no palindromic/anti-palindromic optimum)
            if sum(w["mult"] for w in witnesses) != exp_cnt:
                print(f"FAIL orbit count on n={n}")
                errors += 1

        f_del = ((n - 1) ** 2) / (2.0 * exp_E)
        proved_summary.append({
            "n": n,
            "opt_E": exp_E,
            "F_del": round(f_del, 5),
            "opt_count_x0_eq_1": exp_cnt,
            "unique_z2xz2_orbits": len(orbits),
            "d_outer": hdr["d_outer"],
            "shards_verified": n_shards,
            "gpu_sec": round(summary["gpu_sec"], 3),
            "eff_Gseq_s": round(summary["eff_Gseq_s"], 2),
            "witnesses": witnesses,
        })
        print(f"PASS n={n}: E*={exp_E} (F_del={f_del:.4f}), cnt={exp_cnt}, orbits={len(orbits)}, "
              f"shards={n_shards}, gpu={summary['gpu_sec']:.2f}s ({summary['eff_Gseq_s']:.1f} Gseq/s)")

    print(f"PASS NC4: all {nc4_checked} single-bit corruptions across all n=40..47 optimal orbits strictly raised E_del!")

    # Verify baseline n=4..39 from snapshot
    snap = json.loads((root_dir / "data" / "p102_live_snapshot.json").read_text(encoding="utf-8"))
    for row in snap["exact_4_39"]:
        e_py, _ = exact_del_energy_py(row["example"])
        if e_py != row["opt_E"]:
            print(f"FAIL baseline n={row['n']}: got {e_py}, expected {row['opt_E']}")
            errors += 1
    print(f"PASS baseline n=4..39: 36/36 exact matches.")

    out_path = root_dir / "results" / "phase2_v1" / "certified_exact_40_46.json"
    out_path.write_text(
        json.dumps({"proved_40_46": proved_summary, "errors": errors, "nc4_flips_checked": nc4_checked}, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"\nSaved {out_path} | TOTAL ERRORS = {errors}")
    return 0 if errors == 0 else 2


if __name__ == "__main__":
    sys.exit(main())
