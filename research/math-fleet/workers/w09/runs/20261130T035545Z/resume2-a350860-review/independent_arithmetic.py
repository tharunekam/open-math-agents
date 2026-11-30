"""Independent finite arithmetic review; no Lean or full-conjecture claim."""

from math import isqrt
from pathlib import Path
import hashlib
import json


def independent_representations(limit: int = 200) -> list[dict]:
    bound = 81 * limit
    square_pairs = {}
    # Precompute two-square decompositions once; this does not consume the
    # proof author's witness table or search implementation.
    for z in range(isqrt(bound) + 1):
        for y in range(z + 1):
            total = y * y + z * z
            if total <= bound and total not in square_pairs:
                square_pairs[total] = (y, z)
    records = []
    for n in range(limit + 1):
        found = None
        # Work backwards through the quartic terms to make the search
        # independent of any lexicographically first proof-author choices.
        for w in reversed(range(isqrt(isqrt(n)) + 1)):
            residual = 81 * (n - w**4)
            for x in reversed(range(isqrt(isqrt(residual)) + 1)):
                pair = square_pairs.get(residual - x**4)
                if pair is not None:
                    y, z = pair
                    found = (w, x, y, z)
                    break
            if found is not None:
                break
        assert found is not None, n
        w, x, y, z = found
        lhs = 81 * n
        rhs = 81 * w**4 + x**4 + y*y + z*z
        assert lhs == rhs
        assert all(type(v) is int and v >= 0 for v in found)
        records.append({"n": n, "w": w, "x": x, "y": y, "z": z,
                        "lhs": lhs, "rhs": rhs})
    return records


def main() -> None:
    witnesses = independent_representations()
    result = {
        "exact_statement": "forall n : Nat, n <= 200 -> exists w x y z : Nat, 81*n = 81*w^4 + x^4 + y^2 + z^2",
        "case_count": len(witnesses),
        "first_n": witnesses[0]["n"],
        "last_n": witnesses[-1]["n"],
        "all_equations_verified": True,
        "independent_witness_generation": True,
        "lean_compilation_performed": False,
        "full_conjecture_claimed": False,
        "witnesses": witnesses,
    }
    p = Path(__file__).with_name("independent_witnesses.json")
    p.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "cases": len(witnesses), "first_witness": witnesses[0],
        "last_witness": witnesses[-1],
        "max_coordinates": {k: max(w[k] for w in witnesses)
                            for k in ["w", "x", "y", "z"]},
        "report_sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        "lean_compilation_performed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
