#!/usr/bin/env python3
"""Construct exact witnesses for the registered finite A303429 step.

This script supplies data. The Lean file independently proves each equation.
The unrestricted n > 200 part is outside this certificate.
"""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


def witness(n):
    k = 0
    while 3 ** k + 1 <= n:
        m = 0
        while 3 ** k + 5 ** m <= n:
            remainder = n - 3 ** k - 5 ** m
            for x in range(isqrt(remainder) + 1):
                square = remainder - x * x
                y = isqrt(square)
                if y * y == square:
                    return k, m, x, y
            m += 1
        k += 1
    raise ValueError(f"No witness for {n}")


def main():
    here = Path(__file__).resolve().parent
    values = {n: witness(n) for n in range(2, 201)}
    for n, (k, m, x, y) in values.items():
        assert min(k, m, x, y) >= 0
        assert 3 ** k + 5 ** m + x * x + y * y == n
    lines = [
        "import OMAReductions.R_oeis_a303429_R1",
        "import Mathlib",
        "",
        "-- Agent: ChatGPT",
        "-- Model: GPT-6 Astra Pro",
        "-- Exact finite leaf: n <= 200. The n > 200 part remains unresolved.",
        "theorem OMA.solution : OMA.R_oeis_a303429_R1.H1 := by",
        "  intro n hn",
        "  interval_cases n",
        "  · intro h; omega",
        "  · intro h; omega",
    ]
    for k, m, x, y in values.values():
        lines.append(f"  · intro _; exact ⟨{k}, {m}, {x}, {y}, by norm_num⟩")
    lines.append("")
    proof = "\n".join(lines).encode()
    path = here / "oeis-a303429.R1.H1.lean"
    path.write_bytes(proof)
    records = [{"n": n, "k": t[0], "m": t[1], "x": t[2], "y": t[3]} for n, t in values.items()]
    (here / "witnesses.json").write_text(json.dumps(records, indent=2) + "\n")
    report = {
        "target": "oeis-a303429.R1.H1",
        "proof_path": "proofs/oeis-a303429.R1.H1.lean",
        "proof_bytes": len(proof),
        "proof_sha256": sha256(proof).hexdigest(),
        "substantive_cases": len(values),
        "vacuous_cases": [0, 1],
        "minimum_n": min(values),
        "maximum_n": max(values),
        "all_generated_equations_checked": True,
        "lean_compiled": False,
        "official_checked": False,
        "unbounded_parent_proved": False,
    }
    (here / "GENERATION.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
