#!/usr/bin/env python3
"""Exact n=6 radical-lift counterexample for the A086811 sign proof.

Uses Python's standard library only.  The Euler-product computation and
the literal cyclotomic computation use different algorithms.  This is a
finite arithmetic check, not a Lean proof or a proof of general positivity.
"""

from fractions import Fraction
from functools import lru_cache
import json
from math import prod


def divisors(n):
    assert n >= 1
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def prime_factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def mobius(n):
    factors = prime_factors(n)
    if any(n % (p * p) == 0 for p in factors):
        return 0
    return (-1) ** len(factors)


def normalized_coeffs(d, degree, inverse=False):
    """C_d or C_d^{-1} modulo X^{degree+1}, by the Mobius product."""
    coeffs = [1] + [0] * degree
    for j in divisors(d):
        exponent = mobius(d // j) * (-1 if inverse else 1)
        if j > degree or exponent == 0:
            continue
        if exponent == 1:
            for k in range(degree, j - 1, -1):
                coeffs[k] -= coeffs[k - j]
        else:
            assert exponent == -1
            for k in range(j, degree + 1):
                coeffs[k] += coeffs[k - j]
    return coeffs


def trim(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def exact_monic_division(numerator, denominator):
    """Full integer-polynomial long division, low-degree coefficient first."""
    assert denominator[-1] == 1
    remainder = numerator.copy()
    if len(remainder) < len(denominator):
        raise AssertionError("nonzero remainder")
    quotient = [0] * (len(remainder) - len(denominator) + 1)
    for shift in range(len(quotient) - 1, -1, -1):
        coefficient = remainder[shift + len(denominator) - 1]
        quotient[shift] = coefficient
        if coefficient:
            for j, value in enumerate(denominator):
                remainder[shift + j] -= coefficient * value
    assert all(value == 0 for value in remainder)
    return trim(quotient)


@lru_cache(maxsize=None)
def cyclotomic(d):
    """Phi_d via X^d-1 = product_{e|d} Phi_e; no Mobius expansion."""
    poly = [-1] + [0] * (d - 1) + [1]
    for e in divisors(d)[:-1]:
        poly = exact_monic_division(poly, cyclotomic(e))
    return poly


def coefficient(poly, n):
    return poly[n] if n < len(poly) else 0


def rational_text(value):
    return str(Fraction(value))


def main():
    n = 6
    primes = [p for p in range(2, n + 1) if prime_factors(p) == [p]]
    P = prod(primes)
    Q = prod(p + 1 for p in primes)
    D = Fraction(Q, P)
    M = n * P
    squarefree = divisors(P)
    symmetrized = {
        s: [a + b for a, b in zip(
            normalized_coeffs(s, n), normalized_coeffs(s, n, inverse=True)
        )]
        for s in squarefree
    }

    blocks = {}
    block_inputs = {}
    for t in divisors(n):
        rad_t = prod(prime_factors(t))
        selected = [s for s in squarefree if s % rad_t == 0]
        inner = sum((Fraction(symmetrized[s][n // t], s) for s in selected), Fraction())
        blocks[t] = inner / (2 * D * t)
        block_inputs[t] = {
            "degree": n // t,
            "s_and_coefficient": [[s, symmetrized[s][n // t]] for s in selected],
            "weighted_inner_sum": rational_text(inner),
            "block": rational_text(blocks[t]),
        }

    assert blocks == {1: Fraction(1, 3), 2: Fraction(-1, 12),
                      3: Fraction(1, 24), 6: Fraction(0)}
    normalized_mean = sum(blocks.values(), Fraction())
    assert normalized_mean == Fraction(7, 24)

    # Check the divisor bijection and the substitution identity at this n.
    pairs = {(t, s) for t in divisors(n) for s in squarefree
             if s % prod(prime_factors(t)) == 0}
    assert sorted(t * s for t, s in pairs) == divisors(M)
    for d in divisors(M):
        s = prod(prime_factors(d))
        t = d // s
        for inverse in (False, True):
            source = normalized_coeffs(s, n, inverse=inverse)
            substituted = [source[k // t] if k % t == 0 else 0 for k in range(n + 1)]
            assert normalized_coeffs(d, n, inverse=inverse) == substituted

    # An independent full-polynomial check of the literal catalogue formula.
    literal_results = {}
    for q in (7, 11):
        assert q > n and prime_factors(q) == [q]
        literal_b = M * sum((
            Fraction(coefficient(cyclotomic(d), n)
                     + coefficient(cyclotomic(d * q), n), 2 * d)
            for d in divisors(M)
        ), Fraction())
        assert literal_b == 126
        assert literal_b / (n * Q) == normalized_mean
        literal_results[q] = rational_text(literal_b)

    print(json.dumps({
        "n": n, "P_n": P, "Q_n": Q, "D_n": rational_text(D), "M_n": M,
        "blocks": block_inputs,
        "normalized_mean": rational_text(normalized_mean),
        "literal_b_by_prime_q": literal_results,
        "divisor_bijection_checked": True,
        "normalized_substitution_checked": True,
        "all_assertions_passed": True,
        "scope": "finite rational check; no general sign or Lean acceptance claim",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
