"""Recompute only the fifteen saved exact finite certificates.

This checks arithmetic reproducibility, not a Lean kernel proof. It does not
search additional moduli or use floating point.
"""

from fractions import Fraction
import hashlib
import json
from pathlib import Path

from exact_prime_power_check import CERTIFICATE_GROUPS, divisors, remainder_check


def main():
    root = Path(__file__).resolve().parent
    checks = []
    for name, pairs in CERTIFICATE_GROUPS.items():
        raw = (root / name).read_bytes()
        saved = json.loads(raw)
        assert len(saved) == len(pairs), name
        for (p, N), record in zip(pairs, saved):
            actual = remainder_check(p, N)
            assert record == actual, (name, p, N, "saved bytes do not reproduce")
            coeffs = actual["scaled_coefficients"]
            denominator = actual["scaled_denominator"]
            assert len(coeffs) == 2 * p * N + 1
            assert Fraction(coeffs[0], denominator) == sum(
                (Fraction(1, d) for d in divisors(N)), Fraction(0)
            ), (p, N, "constant")
            assert coeffs[1] == 0, (p, N, "linear coefficient")
            assert all(value > 0 for value in coeffs[2:]), (p, N, "positivity")
            minimum = min(coeffs[2:])
            checks.append({
                "p": p,
                "N": N,
                "M": p * N,
                "degrees_checked": [1, 2 * p * N],
                "minimum_coefficient_in_degrees_2_through_2M": str(
                    Fraction(minimum, denominator)
                ),
                "first_degree_attaining_minimum": coeffs.index(minimum, 2),
                "saved_file": name,
                "saved_file_sha256": hashlib.sha256(raw).hexdigest(),
                "exact_reproduction": True,
            })
    result = {
        "status": "exact_integer_arithmetic_reproduced",
        "kernel_checked": False,
        "new_moduli_searched": 0,
        "pairs_checked": len(checks),
        "proof_of_all_degree_extension": "PRIME_POWER_REDUCTION.md, section 5",
        "checks": checks,
    }
    output = root / "CERTIFICATE_REPRODUCTION.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "checks"}))


if __name__ == "__main__":
    main()
