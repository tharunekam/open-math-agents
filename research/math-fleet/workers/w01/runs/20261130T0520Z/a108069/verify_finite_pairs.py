#!/usr/bin/env python3
"""Recompute the small positive factorial-pair count with Python integers.

This is a reproducibility check for the finite arithmetic only. The Lean source
must separately prove the arbitrary-index cutoff and pass the official checker.
"""

import hashlib
import itertools
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "proofs/oeis-a108069.R1.H1.lean"
EXPECTED = [(1, 6), (3, 5), (5, 3), (6, 1)]


def main():
    rows = [
        {"i": i, "j": j, "product": math.factorial(i) * math.factorial(j)}
        for i, j in itertools.product(range(1, 7), repeat=2)
    ]
    pairs = [(row["i"], row["j"]) for row in rows if row["product"] == 720]
    assert pairs == EXPECTED
    assert all(i >= 1 and j >= 1 for i, j in pairs)
    assert math.factorial(7) == 5040 > 720
    result = {
        "target": "oeis-a108069.R1.H1",
        "proof_sha256": hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "n": 720,
        "positive_index_lower_bound": 1,
        "finite_index_upper_bound": 6,
        "pairs_examined": len(rows),
        "solutions": pairs,
        "cardinality": len(pairs),
        "products": rows,
        "scope": "Finite arithmetic only; arbitrary-index cutoff requires the Lean proof.",
    }
    output = ROOT / "oeis-a108069.R1.H1.finite-pairs.json"
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"n": 720, "pairs_examined": len(rows), "solutions": pairs, "cardinality": len(pairs)}))


if __name__ == "__main__":
    main()
