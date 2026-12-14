"""Identify highest-headroom F_del-dip instances in P102 n = 48..80 via residual analysis,
and fetch read-only leader sequences (zero POSTs) for structural escape & dimensional cascade.
"""

from __future__ import annotations

import html as html_mod
import json
import math
import re
import urllib.request
from pathlib import Path

import numpy as np


def fetch_leader_seq(n: int) -> str | None:
    url = f"https://minmaxarena.com/en/problems/single-deletion-autocorrelation/p102-n{n}-v1"
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (Research Audit; Read-Only)"})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            page = resp.read().decode("utf-8", errors="replace")
    except Exception:
        return None
    m = re.search(r"The current leader.*?<pre[^>]*>(.*?)</pre>", page, re.S | re.I)
    if not m:
        return None
    raw = html_mod.unescape(re.sub(r"<[^>]+>", "", m.group(1))).strip()
    mseq = re.search(r'"sequence"\s*:\s*"([01]+)"', raw)
    if mseq and len(mseq.group(1)) == n:
        return mseq.group(1)
    bits = re.findall(r"[01]{" + str(n) + r"}", raw)
    return bits[0] if bits else None


def main() -> None:
    snap = json.loads((Path(__file__).resolve().parent.parent / "data" / "p102_live_snapshot.json").read_text())
    live = snap["live_32_80"]
    ns = np.array([r["n"] for r in live], dtype=np.float64)
    es = np.array([r["E"] for r in live], dtype=np.float64)
    fs = (ns - 1.0) ** 2 / (2.0 * es)

    # Fit smooth trend F_del(n) = a + b * log(n) across n = 32..80
    logn = np.log(ns)
    b, a = np.polyfit(logn, fs, 1)
    pred = a + b * logn
    resid = fs - pred

    candidates = []
    for i, r in enumerate(live):
        if r["n"] < 48:
            continue
        candidates.append({
            "n": r["n"],
            "E_live": r["E"],
            "holder": r["holder"],
            "F_del": round(float(fs[i]), 4),
            "F_trend": round(float(pred[i]), 4),
            "residual": round(float(resid[i]), 4),
        })

    candidates.sort(key=lambda x: x["residual"])
    print(f"Log-trend fit across n=32..80: F_del(n) = {a:.4f} + {b:.4f} * ln(n)")
    print("\nTop 12 negative-residual F_del-dip instances in n=48..80 (prime discovery targets):")
    for c in candidates[:12]:
        print(f"  n={c['n']:2d}: E_live={c['E_live']:4d} (holder={c['holder']:8s}) | "
              f"F_del={c['F_del']:.4f} vs trend={c['F_trend']:.4f} (resid={c['residual']:+.4f})")

    # Select top 8 dip instances + n=80 (endpoint benchmark)
    target_ns = sorted({c["n"] for c in candidates[:8]} | {80})
    # Also fetch neighbors n-1, n+1 for dimensional cascade!
    fetch_ns = sorted(set(target_ns) | {x - 1 for x in target_ns if x - 1 >= 47} | {x + 1 for x in target_ns if x + 1 <= 80})

    seqs = {}
    print(f"\nFetching read-only standing leader sequences for {len(fetch_ns)} instances...")
    for n in fetch_ns:
        seq = fetch_leader_seq(n)
        if seq:
            seqs[str(n)] = seq
    print(f"Fetched {len(seqs)}/{len(fetch_ns)} leader sequences cleanly.")

    out = {
        "trend_fit": {"a": round(float(a), 5), "b": round(float(b), 5)},
        "target_ns": target_ns,
        "all_ranked_48_80": candidates,
        "leader_sequences": seqs,
    }
    out_path = (Path(__file__).resolve().parent.parent / "data" / "p102_pillar2_targets.json")
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
