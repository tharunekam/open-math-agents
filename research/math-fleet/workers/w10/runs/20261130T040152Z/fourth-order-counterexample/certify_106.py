"""Small integer interval certificate for the n=106 fourth-order counterexample.

The moment formula and partition generator are the reviewed inputs in probe_fourth.py.
Every rational term is enclosed by integer division at scale 10**9; a negative
upper sum certifies the sign without relying on decimal floating-point arithmetic.
"""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from probe_fourth import contribution, factor_table, partitions4, rational_record


def main():
    n, scale = 106, 10**9
    factors = factor_table(n)
    exact = Fraction()
    even = Fraction()
    lower = upper = 0
    count = even_count = 0
    buckets = {}
    for parts in partitions4(n):
        term = contribution(parts, factors)
        floor = (scale * term.numerator) // term.denominator
        ceil = -((-scale * term.numerator) // term.denominator)
        assert Fraction(floor, scale) <= term <= Fraction(ceil, scale)
        exact += term
        lower += floor
        upper += ceil
        count += 1
        if all(k % 2 == 0 for k in parts):
            even += term
            even_count += 1
        row = buckets.setdefault(parts[0], [0, 0, 0])
        row[0] += 1
        row[1] += floor
        row[2] += ceil
    half_group = sum((contribution(parts, factors) for parts in partitions4(n // 2)), Fraction())
    assert even == Fraction(-5, 16) * half_group
    assert upper < 0
    assert Fraction(lower, scale) <= exact <= Fraction(upper, scale)
    result = {
        "purpose": "exact finite sign certificate for the whole fourth-order group at n=106",
        "n": n,
        "scale": scale,
        "partition_count": count,
        "sum_floor_scaled": lower,
        "sum_ceil_scaled": upper,
        "strict_negative_upper_bound": upper < 0,
        "exact_E4": rational_record(exact),
        "all_even_partition_count": even_count,
        "all_even_contribution": rational_record(even),
        "remaining_contribution": rational_record(exact - even),
        "E4_at_53": rational_record(half_group),
        "all_even_equals_minus_five_sixteenths_of_E4_at_53": True,
        "buckets_by_smallest_part": [
            {"smallest_part": k, "partitions": row[0],
             "sum_floor_scaled": row[1], "sum_ceil_scaled": row[2]}
            for k, row in sorted(buckets.items())
        ],
        "files": {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
                  for p in ["probe_fourth.py", "certify_106.py"]},
        "floating_point_used_for_certificate": False,
        "lean_checked": False,
        "full_nonnegativity_claim": False,
    }
    target = Path(__file__).with_name("COUNTEREXAMPLE_106.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "buckets_by_smallest_part"}, indent=2))


if __name__ == "__main__":
    main()
