#!/usr/bin/env python3
"""Independent exact-integer check of the finite A108068 witness at 720.

This is a reproducible arithmetic precheck, not a Lean/compiler verdict.
The Lean file proves the tail bound and then asks the kernel to check 49 pairs.
This script directly checks every pair in the statement's full 721-by-721 set.
"""
from pathlib import Path
import hashlib
import json


def main():
    root = Path(__file__).resolve().parent
    proof = root / "oeis-a108068.R1.H1.lean"
    factorials = [1]
    for i in range(1, 721):
        factorials.append(i * factorials[-1])
    assert len(factorials) == 721
    assert all(v > 0 for v in factorials)
    assert factorials[7] == 5040
    assert all(v >= 5040 for v in factorials[7:])
    full = [(i, j) for i in range(721) for j in range(721)
            if factorials[i] * factorials[j] == 720]
    small = [(i, j) for i in range(7) for j in range(7)
             if factorials[i] * factorials[j] == 720]
    expected = [(0, 6), (1, 6), (3, 5), (5, 3), (6, 0), (6, 1)]
    assert full == small == expected
    report = {
        "target": "oeis-a108068.R1.H1",
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "proof_bytes": proof.stat().st_size,
        "scope": "attainment of six at n=720, not the global upper bound",
        "full_statement_pairs_evaluated": 721**2,
        "lean_final_pairs": 7**2,
        "exact_pairs": full,
        "count": len(full),
        "lean_status": "not_run",
        "official_checker_status": "not_run",
    }
    (root / "A108068_ARITHMETIC_AUDIT.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
