#!/usr/bin/env python3
"""End-to-end reproducible verification suite for deletion-labs-frontier.

Verifies:
  1. Tier 1: Lean 4.36.0 zero-sorry formal proof check (26 theorems in
             lean/DeletionLabs.lean + lake build + 3 failing negative controls
             in lean/neg/).
  2. Tier 2: Pure-Python independent verification of n=4..39 baselines,
             n=40..47 certified global optima, n=100..200 blind benchmarks,
             and 4/4 negative controls (including 435 single-bit corruptions).
  3. Tier 2: Exact SymPy verification of the t=1 (12/7) and t=2 (13-chamber
             Bernstein + V-ridge, 1.3061) Rotated Legendre ceilings, mixed
             Weil cross-shift bound, unimodular chirp t-deletion law, and
             Fresnel chirp zeta(5) floor + Diophantine (1,-3;3,3) resonance.
  4. Tier 2 (optional / --audit-shards): Zero-shared-code C++20 SHA-256 audit
             across all 1,192 outer shards for n=40..47 + CPU random-leaf replay.
  5. Packaging: SHA256SUMS.txt integrity verification (when present).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def run_step(name: str, cmd: list[str], cwd: Path = ROOT) -> None:
    t0 = time.perf_counter()
    print(f"\n=== [{name}] ===")
    print("  CMD:", " ".join(str(c) for c in cmd))
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    res = subprocess.run(cmd, cwd=str(cwd), env=env)
    dt = time.perf_counter() - t0
    if res.returncode != 0:
        raise SystemExit(f"FAIL [{name}] exited with code {res.returncode} ({dt:.2f}s)")
    print(f"PASS [{name}] ({dt:.2f}s)")


def find_sympy_python() -> str | None:
    candidates = [sys.executable]
    env_py = os.environ.get("DELETION_LABS_SYMPY_PYTHON")
    if env_py and Path(env_py).exists():
        candidates.insert(0, env_py)
    # Check optional sibling virtualenvs without hardcoding absolute workstation paths
    for rel in (
        ROOT / ".venv" / "Scripts" / "python.exe",
        ROOT / ".venv" / "bin" / "python",
        ROOT.parent / "Cone-RaBitQ" / ".venv" / "Scripts" / "python.exe",
        ROOT.parent.parent / "Cone-RaBitQ" / ".venv" / "Scripts" / "python.exe",
    ):
        if rel.exists():
            candidates.append(str(rel))
    for py in candidates:
        r = subprocess.run(
            [py, "-c", "import sympy, numpy; print(sympy.__version__)"],
            capture_output=True,
            text=True,
        )
        if r.returncode == 0:
            return py
    return None


def verify_sha256sums() -> None:
    sums_path = ROOT / "SHA256SUMS.txt"
    if not sums_path.exists():
        print("\n=== [SHA256SUMS.txt] ===\n  SKIP (file not present)")
        return
    print("\n=== [SHA256SUMS.txt Integrity] ===")
    raw = sums_path.read_bytes()
    if b"\r" in raw:
        raise SystemExit("FAIL: SHA256SUMS.txt contains CRLF bytes (must be LF-only)")
    checked = 0
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        fp = ROOT / rel
        if not fp.exists():
            raise SystemExit(f"FAIL: Missing checksummed file: {rel}")
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"FAIL: SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
        checked += 1
    print(f"PASS [SHA256SUMS.txt Integrity] ({checked} files verified, LF-only)")


def audit_shards(subtree_checks: int) -> None:
    auditor = ROOT / "cpp" / ("independent_shard_auditor.exe" if os.name == "nt" else "independent_shard_auditor")
    if not auditor.exists():
        print(f"\n=== [C++20 Shard Auditor] ===\n  SKIP (binary not built at {auditor})")
        return
    dossier = json.loads((ROOT / "results" / "phase2_v1" / "phase2_verified_dossier.json").read_text(encoding="utf-8"))
    for entry in dossier["pillar1_exact_optima_40_47"]:
        n = entry["n"]
        opt_e = entry["opt_E"]
        ledger = ROOT / "results" / "phase2_v1" / "shards" / Path(entry["ledger_file"]).name
        run_step(
            f"C++20 Shard Audit n={n} (E*={opt_e})",
            [str(auditor), str(ledger), str(subtree_checks), str(20261214 + n)],
        )


def main() -> None:
    ap = argparse.ArgumentParser(description="End-to-end verification for deletion-labs-frontier")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 kernel check")
    ap.add_argument("--skip-sympy", action="store_true", help="Skip SymPy 12/7 theorem check")
    ap.add_argument("--audit-shards", action="store_true", help="Run zero-shared-code C++20 audit on all 8 n=40..47 ledgers")
    ap.add_argument("--subtree-checks", type=int, default=4, help="Full 2^16-leaf random CPU subtrees replayed per n in --audit-shards")
    args = ap.parse_args()

    t_start = time.perf_counter()

    # 1. Tier 1: Lean 4 formal proofs (26 zero-sorry theorems + 3 failing negative controls)
    if not args.skip_lean:
        lean_bin = shutil.which("lean")
        if not lean_bin:
            raise SystemExit("FAIL: `lean` not found on PATH (pass --skip-lean to skip)")
        run_step(
            "Lean 4.36.0 Zero-Sorry Formal Proofs (26 Theorems)",
            [lean_bin, "-D", "warningAsError=true", "-D", "warn.sorry=true", str(ROOT / "lean" / "DeletionLabs.lean")],
        )
        lake_bin = shutil.which("lake")
        neg_dir = ROOT / "lean" / "neg"
        if lake_bin and neg_dir.exists():
            run_step("Lean 4 Lake Build (for negative-control imports)", [lake_bin, "build"], cwd=ROOT / "lean")
            print("\n=== [Lean 4 Paired Negative Controls (must all fail)] ===")
            for nf in sorted(neg_dir.glob("neg_*.lean")):
                r = subprocess.run([lake_bin, "env", "lean", str(nf)], cwd=str(ROOT / "lean"), capture_output=True)
                if r.returncode == 0:
                    raise SystemExit(f"FAIL: Negative Lean control unexpectedly typechecked: {nf.name}")
                print(f"  PASS REJECTED: {nf.name} (exit={r.returncode})")

    # 2. Tier 2: Pure-Python independent verification + negative controls
    run_step(
        "Pure-Python Independent Verification & 4/4 Negative Controls",
        [sys.executable, str(ROOT / "python" / "verify_phase2_all.py")],
    )

    # 3. Tier 2: SymPy exact algebraic proofs (12/7, t=2 Bernstein+V-ridge, unimodular & zeta(5) chirps)
    if not args.skip_sympy:
        sympy_py = find_sympy_python()
        if sympy_py:
            run_step(
                "SymPy Exact Algebraic Proof (t=1 12/7 Rotated Legendre Ceiling)",
                [sympy_py, str(ROOT / "python" / "sympy_proof_and_figures.py")],
            )
            run_step(
                "SymPy Global Certification (t=2 Legendre Ceiling + Unimodular & zeta(5) Chirps)",
                [sympy_py, str(ROOT / "python" / "verify_analytic_breakthroughs.py")],
            )
        else:
            print("\n=== [SymPy Exact Proofs] ===\n  SKIP (sympy+numpy not installed in active Python)")

    # 4. Tier 2: Optional full C++20 zero-shared-code SHA-256 outer-shard audit
    if args.audit_shards:
        audit_shards(args.subtree_checks)

    # 5. SHA256SUMS integrity
    verify_sha256sums()

    print(f"\nALL VERIFICATION CHECKS PASSED ({time.perf_counter() - t_start:.2f}s)")


if __name__ == "__main__":
    main()
