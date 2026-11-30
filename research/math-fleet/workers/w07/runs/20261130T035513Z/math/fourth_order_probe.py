#!/usr/bin/env python3
"""One predeclared fixed-order challenge to the sufficient positivity claim.

Only partitions of length four are enumerated. The cases were selected before
execution: primes; prime powers; products with many small prime divisors; and
degrees 3p+1 or 3p+2 that admit a large negative mixed term with three equal
prime parts. Stop if the whole fourth-order group is negative. This is finite
evidence about one mechanism, not a proof of the original sign conjecture.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import json


CASES = [31, 37, 49, 60, 64, 81, 90, 94, 113, 120, 125, 210, 214]
RATIONALE = {
    "primes": [31, 37, 113],
    "prime_powers": [49, 64, 81, 125],
    "many_small_prime_divisors": [60, 90, 120, 210],
    "three_equal_prime_parts": {
        "94": [1, 31, 31, 31],
        "113": [2, 37, 37, 37],
        "214": [1, 71, 71, 71],
    },
}


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


FACTORS = {j: factor(j) for j in range(1, max(CASES) + 1)}


def fourth_moment(parts):
    primes = set().union(*(FACTORS[j].keys() for j in parts))
    numer = denom = 1
    for p in primes:
        vals = [FACTORS[j].get(p, 0) for j in parts]
        a = min(vals)
        s = vals.count(a)
        # Closed local formula (5) of NONNEGATIVITY_REDUCTIONS.md, r=4.
        numer *= (p + (p - 1) ** 4 * sum(p ** (3 * i) for i in range(a))
                  + (-1) ** s * (p - 1) ** (4 - s) * p ** (3 * a))
        denom *= p + 1
    return Fraction(numer, denom)


def length_four_partitions(n):
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                yield (a, b, c, n - a - b - c)


def length_four_count(n):
    # Independent coefficient count: x^4 / prod_{j=1}^4 (1-x^j).
    coefficients = [1] + [0] * (n - 4)
    for j in range(1, 5):
        for k in range(j, n - 3):
            coefficients[k] += coefficients[k - j]
    return coefficients[n - 4]


def main():
    rows = []
    negative_group = None
    for n in CASES:
        count = negative_count = 0
        positive = negative = Fraction(0)
        most_negative = None
        for parts in length_four_partitions(n):
            assert sum(parts) == n and tuple(sorted(parts)) == parts
            count += 1
            z = prod(parts) * prod(factorial(m) for m in Counter(parts).values())
            contribution = fourth_moment(parts) / z
            if contribution < 0:
                negative_count += 1
                negative += contribution
                if most_negative is None or contribution < most_negative[1]:
                    most_negative = (parts, contribution)
            else:
                positive += contribution
        assert count == length_four_count(n)
        total = positive + negative
        row = {
            "n": n, "partition_count": count,
            "negative_term_count": negative_count,
            "positive_subtotal": str(positive), "negative_subtotal": str(negative),
            "E_4_n": str(total),
            "most_negative_term": (None if most_negative is None else {
                "partition": most_negative[0], "contribution": str(most_negative[1])}),
        }
        rows.append(row)
        print(n, "partitions", count, "negative_terms", negative_count,
              "E4", str(total), flush=True)
        if total < 0:
            negative_group = row
            break
    result = {
        "hypothesis": "E_(4,n) is nonnegative for all n >= 4",
        "predeclared_cases": CASES, "case_rationale": RATIONALE,
        "enumeration": "Partitions of exactly four positive parts; checked by independent DP counts",
        "status": ("refuted" if negative_group else "not_refuted_in_predeclared_cases"),
        "first_negative_group": negative_group,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "rows": rows,
        "limitation": "Exact finite challenge; establishes no universal coefficient-sign theorem.",
    }
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    print(result['status'], "cases", len(rows), "partitions", sum(r['partition_count'] for r in rows))


if __name__ == '__main__':
    main()
