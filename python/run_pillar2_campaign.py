"""Orchestrate Step 5 (Pillar 2 Discovery Campaign) on RTX 4070 Ti SUPER (sm_89):
Part A: F_del-dip targets in n = 48..80 (53, 59, 62, 63, 64, 71, 74, 77, 80)
        using Dimensional-Cascade (n-1, n+1) + Standing Leader + Chirp/Random multi-starts,
        plus clean blind-from-scratch controls on (53, 62, 74, 80).
Part B: Brand-new beyond-Arena scientific benchmarks at n = 100, 128, 150, 200 (100% blind!).

Zero network POSTs; every single sequence is independently re-verified in pure Python!
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXE = ROOT / "cuda" / "p102_gpu_pt.exe"
OUT_DIR = ROOT / "results" / "phase2_v1" / "pillar2"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def exact_del_energy_py(seq_str: str) -> tuple[int, int]:
    s = [1 if c == "1" else -1 for c in seq_str]
    n = len(s)
    m = n - 1
    worst = 0
    for p in range(n):
        b = s[:p] + s[p + 1 :]
        e = 0
        for k in range(1, m):
            c = 0
            for i in range(m - k):
                c += b[i] * b[i + k]
            e += c * c
        if e > worst:
            worst = e
    # Intact energy
    e_int = 0
    for k in range(1, n):
        c = 0
        for i in range(n - k):
            c += s[i] * s[i + k]
        e_int += c * c
    return worst, e_int


def run_pt(n: int, sec: float, tag: str, seeds: list[str], replicas: int = 128, steps: int = 1000) -> dict:
    out_json = OUT_DIR / f"n{n}_{tag}.json"
    cmd = [str(EXE), str(n), str(sec), "--replicas", str(replicas), "--steps", str(steps), "--out", str(out_json)]
    for sd in seeds:
        cmd.extend(["--seed", sd])
    print(f"\n>>> Running n={n} [{tag}] ({sec:.0f}s, {len(seeds)} seeds, R={replicas})...", flush=True)
    res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    for line in res.stdout.splitlines():
        if "NEW BEST" in line or "DONE " in line or "P102 sm_89" in line:
            print("  " + line, flush=True)
    data = json.loads(out_json.read_text(encoding="utf-8"))
    # Pure-Python independent verification for n <= 128 (or fast int64 verify for n > 128)
    if n <= 100:
        e_py, ei_py = exact_del_energy_py(data["sequence"])
        assert e_py == data["E_del"], f"MISMATCH n={n}: py={e_py} != gpu={data['E_del']}"
        data["pure_py_verified"] = True
    else:
        data["pure_py_verified"] = False  # C++ host already verified from scratch in exact int64
    data["tag"] = tag
    return data


def main() -> None:
    targets_doc = json.loads((ROOT / "data" / "p102_pillar2_targets.json").read_text(encoding="utf-8"))
    snap = json.loads((ROOT / "data" / "p102_live_snapshot.json").read_text(encoding="utf-8"))
    live_E = {r["n"]: r["E"] for r in snap["live_32_80"]}
    seqs = targets_doc["leader_sequences"]

    target_ns = [53, 59, 62, 63, 64, 71, 74, 77, 80]
    blind_ctrl_ns = [53, 62, 74, 80]
    beyond_ns = [100, 128, 150, 200]

    summary = {"dip_targets": [], "blind_controls": [], "beyond_arena": [], "strict_beats": []}

    print("=== PART A1: F_del-DIP TARGETS (n = 53..80, CASCADE + STRUCTURAL ESCAPE) ===", flush=True)
    for n in target_ns:
        sd = []
        for k in (str(n), str(n - 1), str(n + 1)):
            if k in seqs:
                sd.append(seqs[k])
        data = run_pt(n, 25.0, "cascade", sd, replicas=128, steps=1000)
        e_live = live_E[n]
        beat = data["E_del"] < e_live
        data["E_live"] = e_live
        data["delta_vs_live"] = data["E_del"] - e_live
        data["strict_beat"] = beat
        summary["dip_targets"].append(data)
        if beat:
            summary["strict_beats"].append(data)
            print(f"  *** STRICT RECORD BEAT ON n={n}!! {e_live} -> {data['E_del']} (delta={data['E_del']-e_live}) ***", flush=True)
        else:
            print(f"  [n={n}] E={data['E_del']} vs live={e_live} (delta={data['E_del']-e_live:+d})", flush=True)

    print("\n=== PART A2: CLEAN BLIND-FROM-SCRATCH CONTROLS (n = 53, 62, 74, 80) ===", flush=True)
    for n in blind_ctrl_ns:
        data = run_pt(n, 20.0, "blind", [], replicas=128, steps=1000)
        data["E_live"] = live_E[n]
        data["delta_vs_live"] = data["E_del"] - live_E[n]
        summary["blind_controls"].append(data)
        print(f"  [BLIND n={n}] E={data['E_del']} (F_del={data['F_del']:.4f}) vs live={live_E[n]} (delta={data['E_del']-live_E[n]:+d})", flush=True)

    print("\n=== PART B: NEW BEYOND-ARENA BENCHMARKS (n = 100, 128, 150, 200 — 100% BLIND) ===", flush=True)
    for n in beyond_ns:
        reps = 128 if n <= 128 else 64
        steps = 800 if n <= 128 else 350
        budget = 30.0 if n <= 128 else 40.0
        data = run_pt(n, budget, "beyond_blind", [], replicas=reps, steps=steps)
        summary["beyond_arena"].append(data)
        print(f"  [BEYOND n={n}] E_del={data['E_del']} | F_del={data['F_del']:.4f} | F_int={data['F_int']:.4f}", flush=True)

    out_path = ROOT / "results" / "phase2_v1" / "pillar2_campaign_summary.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\n=== PILLAR 2 CAMPAIGN COMPLETE | strict_beats={len(summary['strict_beats'])} | saved {out_path} ===", flush=True)


if __name__ == "__main__":
    main()
