"""One targeted exact check: the complete all-even-part block at degree 14.

This is not a degree scan.  It computes the degree-7 even-order polynomial
and, independently, the degree-14 block whose parts are all even.
Local moments use the defining prime-power Ramanujan divisor sum.
"""

from fractions import Fraction
from itertools import combinations
import hashlib
import json
from math import factorial, prod
from pathlib import Path


def primes_through(n):
    return [
        p for p in range(2, n + 1)
        if all(p % d for d in range(2, p))
    ]


def valuation(n, p):
    answer = 0
    while n % p == 0:
        answer += 1
        n //= p
    return answer


def mu_prime_power(e):
    return 1 if e == 0 else -1 if e == 1 else 0


def ramanujan_prime_power(p, e, k):
    return sum(
        p**j * mu_prime_power(e - j)
        for j in range(e + 1) if k % (p**j) == 0
    )


def normalized_moment(n, parts):
    result = Fraction(1)
    for p in primes_through(n):
        local = sum(
            (
                Fraction(
                    prod(ramanujan_prime_power(p, v, k) for k in parts),
                    p**v,
                )
                for v in range(valuation(n, p) + 2)
            ),
            Fraction(),
        )
        result *= local / (1 + Fraction(1, p))
    return result


def compositions(n, length):
    for cuts in combinations(range(1, n), length - 1):
        endpoints = (0,) + cuts + (n,)
        yield tuple(endpoints[i + 1] - endpoints[i] for i in range(length))


def rational(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def main():
    at_seven = {}
    doubled_block = {}
    rows = {}
    counts = {}
    for order in (2, 4, 6):
        before = after = Fraction()
        count = 0
        for parts in compositions(7, order):
            doubled = tuple(2 * k for k in parts)
            term = normalized_moment(7, parts) / (factorial(order) * prod(parts))
            doubled_term = normalized_moment(14, doubled) / (
                factorial(order) * prod(doubled)
            )
            before += term
            after += doubled_term
            key = tuple(sorted(parts))
            row = rows.setdefault(key, [Fraction(), Fraction()])
            row[0] += term
            row[1] += doubled_term
            count += 1
        at_seven[order] = before
        doubled_block[order] = after
        counts[order] = count

    assert at_seven == {2: Fraction(19, 720), 4: Fraction(1, 36), 6: Fraction(1, 720)}
    assert counts == {2: 6, 4: 20, 6: 6}
    assert len(rows) == 7
    for order, before in at_seven.items():
        assert doubled_block[order] == Fraction(3 - 2**(order - 1), 2**order) * before

    full = sum(at_seven.values(), Fraction())
    half = sum((value / 2**order for order, value in at_seven.items()), Fraction())
    block = sum(doubled_block.values(), Fraction())
    assert full == Fraction(1, 18)
    assert half == Fraction(77, 9216)
    assert block == 3 * half - full / 2 == Fraction(-25, 9216)
    assert full > 6 * half
    scale = 14 * prod(p + 1 for p in primes_through(14))
    assert scale == 1354752 and scale * block == -3675

    result = {
        "reviewer_role": "independent mathematical and arithmetic reviewer",
        "repository_scope": "tharunekam/open-math-agents",
        "purpose": "single-degree obstruction to all-even-block positivity",
        "half_degree": 7,
        "degree": 14,
        "ordered_composition_counts_at_7": counts,
        "partition_count": len(rows),
        "F7_coefficients": {r: rational(v) for r, v in at_seven.items()},
        "all_even_block_by_order_at_14": {r: rational(v) for r, v in doubled_block.items()},
        "F7_at_one": rational(full),
        "F7_at_one_half": rational(half),
        "complete_all_even_block": rational(block),
        "F7_at_one_exceeds_six_times_F7_at_one_half": True,
        "positive_original_scale": scale,
        "all_even_block_in_original_scale": int(scale * block),
        "partition_table": [
            {
                "partition_of_7": key,
                "contribution_at_7": rational(row[0]),
                "doubled_contribution_at_14": rational(row[1]),
            }
            for key, row in sorted(rows.items(), key=lambda item: (len(item[0]), item[0]))
        ],
        "method": "ordered compositions and direct prime-power Ramanujan Mobius sums",
        "closed_local_formula_used": False,
        "degree_scan_performed": False,
        "floating_point_used": False,
        "full_average_sign_computed": False,
        "lean_checked": False,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    destination = Path(__file__).with_name("DEGREE14_BLOCK.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
