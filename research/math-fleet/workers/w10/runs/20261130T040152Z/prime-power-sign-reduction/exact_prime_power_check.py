"""Exact formal-series checks for the weighted prime-power remainder.

This uses integer coefficients and the defining Mobius product only.
No floating point and no numerical root approximations are used.
"""

from fractions import Fraction
import json
from pathlib import Path


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
            while n % p == 0:
                n //= p
        p += 1
    return -sign if n > 1 else sign


def c_series(d, degree, inverse=False):
    """Coefficients of C_d or its formal reciprocal through degree."""
    a = [1] + [0] * degree
    for j in divisors(d):
        exponent = mobius(d // j) * (-1 if inverse else 1)
        if exponent == 1:
            for k in range(degree, j - 1, -1):
                a[k] -= a[k - j]
        elif exponent == -1:
            for k in range(j, degree + 1):
                a[k] += a[k - j]
    return a


def scaled_sum(M, degree):
    """The integral coefficient vector of 2*M*S_M."""
    result = [0] * (degree + 1)
    for d in divisors(M):
        c = c_series(d, degree)
        reciprocal = c_series(d, degree, inverse=True)
        weight = M // d
        for k in range(degree + 1):
            result[k] += weight * (c[k] + reciprocal[k])
    return result


def remainder_check(p, N):
    M = p * N
    degree = 2 * M
    total = scaled_sum(M, degree)
    base = scaled_sum(N, degree // p)
    remainder = [
        total[k] - (base[k // p] if k % p == 0 else 0)
        for k in range(degree + 1)
    ]
    negatives = [k for k in range(1, degree + 1) if remainder[k] < 0]
    first = negatives[0] if negatives else None
    return {
        "p": p,
        "N": N,
        "M": M,
        "degree_bound": degree,
        "constant": str(Fraction(remainder[0], 2 * M)),
        "first_negative_degree": first,
        "first_negative_coefficient": str(Fraction(remainder[first], 2 * M)) if first else None,
        "negative_degrees": negatives,
        "scaled_denominator": 2 * M,
        "scaled_coefficients": remainder,
    }


CERTIFICATE_GROUPS = {
    "structured_remainder_checks.json": [
        (2, 1), (3, 1), (5, 1), (2, 3), (3, 2),
        (2, 15), (3, 10), (5, 6), (2, 105), (3, 70),
        (5, 42), (7, 30),
    ],
    "odd_obstruction_checks.json": [(3, 35), (5, 21), (7, 15)],
}


if __name__ == "__main__":
    # These are the original fifteen directed checks; no search is run.
    # Degrees 1..2*p*N include the entire polynomial transient and one
    # complete reciprocal tail period. See PRIME_POWER_REDUCTION.md.
    for name, pairs in CERTIFICATE_GROUPS.items():
        result = [remainder_check(p, N) for p, N in pairs]
        Path(__file__).with_name(name).write_text(json.dumps(result, indent=2) + "\n")
        for r in result:
            print(json.dumps({k: v for k, v in r.items()
                              if k not in ("scaled_coefficients", "negative_degrees")}))
