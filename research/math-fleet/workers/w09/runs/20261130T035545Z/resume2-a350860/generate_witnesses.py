#!/usr/bin/env python3
"""Generate explicit witnesses for the existing oeis-a350860.R1.H1 step.

This is finite integer arithmetic, not a Lean checker.  All output files are
written beside this script.  The emitted proof uses ordinary norm_num for
each of the 201 concrete equations; it makes no claim about n > 200.
"""

from __future__ import annotations

import hashlib
import json
from math import isqrt
from pathlib import Path


TARGET = "oeis-a350860.R1.H1"
UPPER = 200
ROOT = Path(__file__).resolve().parent


def fourth_root_floor(n: int) -> int:
    r = isqrt(isqrt(n))
    assert r**4 <= n < (r + 1) ** 4
    return r


def two_squares(n: int):
    """Enumerate every unordered pair of nonnegative square roots."""
    for y in range(isqrt(n // 2) + 1):
        z = isqrt(n - y * y)
        if y * y + z * z == n:
            assert y <= z
            yield y, z


def witness_key(witness: tuple[int, int, int, int]):
    return max(witness), sum(witness), witness


def find_witness(n: int):
    """Prefer a scaled solution; otherwise perform the direct bounded search."""
    scaled = []
    for w in range(fourth_root_floor(n) + 1):
        after_w = n - w**4
        for a in range(fourth_root_floor(after_w) + 1):
            for b, c in two_squares(after_w - a**4):
                scaled.append((w, 3 * a, 9 * b, 9 * c))
    if scaled:
        return min(scaled, key=witness_key), "scaled"

    direct = []
    total = 81 * n
    for w in range(fourth_root_floor(n) + 1):
        after_w = total - 81 * w**4
        for x in range(fourth_root_floor(after_w) + 1):
            for y, z in two_squares(after_w - x**4):
                direct.append((w, x, y, z))
    if not direct:
        raise RuntimeError(f"No representation found for n={n}")
    return min(direct, key=witness_key), "direct"


def digest(data: bytes):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def main():
    rows = []
    for n in range(UPPER + 1):
        (w, x, y, z), method = find_witness(n)
        lhs = 81 * n
        rhs = 81 * w**4 + x**4 + y**2 + z**2
        assert min(w, x, y, z) >= 0
        assert y <= z
        assert lhs == rhs
        rows.append({"n": n, "w": w, "x": x, "y": y, "z": z,
                     "method": method, "lhs": lhs, "rhs": rhs})

    proof = """import OMAReductions.R_oeis_a350860_R1

/- Explicit witnesses for the existing finite range n <= 200.
   Each arithmetic equation is discharged by ordinary norm_num.
   This file proves only H1; the n > 200 step remains separate. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a350860_R1.H1 := by
  intro n hn
  have hlow : 0 ≤ n := Nat.zero_le n
  interval_cases n
"""
    for row in rows:
        proof += (f"  · exact ⟨{row['w']}, {row['x']}, {row['y']}, {row['z']}, "
                  "by norm_num⟩\n")

    proof_path = ROOT / "proofs" / f"{TARGET}.lean"
    proof_path.parent.mkdir(parents=True, exist_ok=True)
    proof_path.write_text(proof, encoding="utf-8")

    evidence = {
        "target": TARGET,
        "equation": "81*n = 81*w^4 + x^4 + y^2 + z^2",
        "domain": "nonnegative integers",
        "lower": 0,
        "upper": UPPER,
        "case_count": len(rows),
        "scaled_count": sum(row["method"] == "scaled" for row in rows),
        "direct_cases": [row["n"] for row in rows if row["method"] == "direct"],
        "all_integer_equations_verified": True,
        "lean_runtime_invoked": False,
        "proof": {"path": f"proofs/{TARGET}.lean", **digest(proof_path.read_bytes())},
        "rows": rows,
    }
    evidence_path = ROOT / "witnesses.json"
    evidence_path.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")

    summary = {key: evidence[key] for key in
               ("target", "lower", "upper", "case_count", "scaled_count", "direct_cases",
                "all_integer_equations_verified", "lean_runtime_invoked", "proof")}
    summary["witness_file"] = {"path": "witnesses.json", **digest(evidence_path.read_bytes())}
    summary["generator"] = {"path": "generate_witnesses.py", **digest(Path(__file__).read_bytes())}
    (ROOT / "generation_result.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
