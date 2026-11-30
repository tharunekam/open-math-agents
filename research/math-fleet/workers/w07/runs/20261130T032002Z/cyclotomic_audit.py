#!/usr/bin/env python3
"""Exact finite regression evidence for A086811; never an infinite proof.

The product implementation is cross-checked against SymPy's full cyclotomic
polynomials. For even n >= 4 we check the stronger truncated polynomial
identities in the independently reviewed pairing argument, not just parity.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import prod
from pathlib import Path


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))


def next_prime(n: int) -> int:
    n += 1
    while not is_prime(n):
        n += 1
    return n


@lru_cache(maxsize=None)
def factor(m: int) -> tuple[tuple[int, int], ...]:
    out = []
    p = 2
    while p * p <= m:
        exponent = 0
        while m % p == 0:
            m //= p
            exponent += 1
        if exponent:
            out.append((p, exponent))
        p += 1
    if m > 1:
        out.append((m, 1))
    return tuple(out)


def divisors(m: int) -> list[int]:
    out = [1]
    for p, e in factor(m):
        out = [d * p**j for d in out for j in range(e + 1)]
    return sorted(out)


def mobius(m: int) -> int:
    fs = factor(m)
    return 0 if any(e > 1 for _, e in fs) else (-1) ** len(fs)


@lru_cache(maxsize=None)
def prefix(m: int, n: int) -> tuple[int, ...]:
    """Coefficients 0..n of Phi_m, using the exact Moebius product."""
    assert m >= 1 and n >= 0
    if m == 1:
        return tuple([-1] + ([1] if n else []) + [0] * max(0, n - 1))
    a = [1] + [0] * n
    for e in range(1, n + 1):
        if m % e:
            continue
        mu = mobius(m // e)
        if mu == 1:
            for i in range(n, e - 1, -1):
                a[i] -= a[i - e]
        elif mu == -1:
            for i in range(e, n + 1):
                a[i] += a[i - e]
    return tuple(a)


def inverse(a: tuple[int, ...]) -> tuple[int, ...]:
    assert a[0] == 1
    b = [1] + [0] * (len(a) - 1)
    for k in range(1, len(a)):
        b[k] = -sum(a[i] * b[k - i] for i in range(1, k + 1))
    return tuple(b)


def multiply(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    assert len(a) == len(b)
    return tuple(sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(len(a)))


def mod_two(a: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(c % 2 for c in a)


def H(v: int, n: int) -> tuple[int, ...]:
    f = prefix(2 * v, n)
    return tuple((a + b) % 2 for a, b in zip(f, inverse(f)))


def odd_pair_audit(n: int, q: int, M: int, numerator: int) -> dict:
    """Check the two-stage characteristic-two identity, only at finite inputs."""
    assert n >= 5 and n % 2
    primes = [p for p in range(3, n + 1) if is_prime(p)]
    ell, r = next((ell, r) for ell in primes for r in primes
                  if n // 2 < ell < n and r != ell and r + ell > n)
    L = M // 2
    V = L // ell
    m = n - ell
    assert L % 2 and L % ell == 0 and L % (ell * ell)
    assert V % r == 0 and r > m
    first_stage_pairs = squarefree_pairs = 0
    residual = 0
    squarefree = {v for v in divisors(V) if mobius(v)}
    for v in divisors(V):
        f = prefix(2 * v, n)
        c = f[1] % 2
        assert c == abs(mobius(v))
        left = tuple((a + b) % 2 for a, b in zip(H(v, n), H(ell * v, n)))
        right = (0,) * ell + tuple((c * a) % 2 for a in H(v, n)[:m + 1])
        assert left == right, ("odd first pairing", n, v, ell, r)
        # The prime q realizes the reciprocal coefficients in the exact target.
        assert H(v, n)[n] == (prefix(2 * v, n)[n] + prefix(2 * v * q, n)[n]) % 2
        residual += c * H(v, m)[m]
        first_stage_pairs += 1
    assert numerator % 2 == residual % 2
    seen = set()
    for w in sorted(squarefree):
        if w % r == 0:
            continue
        partner = r * w
        assert partner in squarefree and w not in seen and partner not in seen
        seen.update((w, partner))
        assert H(w, m) == H(partner, m), ("odd second pairing", n, w, r)
        squarefree_pairs += 1
    assert seen == squarefree and residual % 2 == 0
    return {"ell": ell, "r": r, "residual_degree": m,
            "first_stage_pairs": first_stage_pairs, "squarefree_pairs": squarefree_pairs}


def audit(max_n: int) -> dict:
    from sympy import Poly, Symbol, cyclotomic_poly

    x = Symbol("x")
    crosschecks = 0
    for m in range(1, 161):
        direct = Poly(cyclotomic_poly(m, x), x)
        actual = tuple(int(direct.nth(k)) for k in range(max_n + 1))
        assert prefix(m, max_n) == actual, ("coefficient engine", m)
        crosschecks += 1
    prefix.cache_clear()
    rows = []
    total_pairs = total_reciprocals = total_coefficients = 0
    odd_first = odd_second = 0
    negative_example = None
    for n in range(2, max_n + 1):
        primes = [p for p in range(2, n + 1) if is_prime(p)]
        M = n * prod(primes)
        ds = divisors(M)
        qs = (next_prime(n), next_prime(next_prime(n)))
        sums = []
        pair_counts = []
        odd_pair_records = []
        for q in qs:
            terms = {d: prefix(d, n)[n] + prefix(d * q, n)[n] for d in ds}
            numerator = sum((M // d) * terms[d] for d in ds)
            if negative_example is None:
                for d in ds:
                    if terms[d] < 0:
                        negative_example = {"n": n, "q": q, "d": d, "M": M,
                            "a_d": prefix(d, n)[n], "a_dq": prefix(d * q, n)[n],
                            "coefficient_sum": terms[d], "numerator_contribution": (M // d) * terms[d],
                            "total_b": str(Fraction(numerator, 2)),
                            "scope": "negative individual summand, not a negative total"}
                        break
            rational_sum = sum((Fraction(terms[d], 2 * d) for d in ds), Fraction())
            b = M * rational_sum
            assert b == Fraction(numerator, 2)
            # Exact algebraic normalization from Moree-Hommersom Theorem 4.
            e = sum((Fraction(terms[d], d) for d in ds), Fraction()) / (
                2 * prod(Fraction(p + 1, p) for p in primes)
            )
            assert e * n * prod(p + 1 for p in primes) == b
            assert b.denominator == 1, ("integrality regression", n, q, b)
            if n == 2:
                assert terms == {1: 1, 2: 1, 4: 0} and b == 3
            if n == 3:
                assert terms == {1: 1, 2: -1, 3: 1, 6: -1, 9: 0, 18: 0} and b == 6
            for d in ds:
                if d > 1:
                    assert prefix(d * q, n) == inverse(prefix(d, n)), (n, q, d)
                    total_reciprocals += 1
            pairs = 0
            if n % 2 == 0 and n >= 4:
                ell = next(p for p in primes if n // 2 < p)
                assert ell % 2 and n % ell and M % ell == 0 and M % (ell * ell)
                s = factor(n)[0][1]
                assert factor(n)[0][0] == 2
                assert 2**s * ell > n
                odd_weights = {d for d in ds if (M // d) % 2}
                seen = set()
                for d in sorted(odd_weights):
                    if d % ell == 0:
                        continue
                    partner = d * ell
                    assert partner in odd_weights
                    assert d not in seen and partner not in seen
                    seen.update((d, partner))
                    P, Q, R, S = (prefix(m, n) for m in (d, partner, d * q, partner * q))
                    assert all(c == 0 for k, c in enumerate(P) if k % (2**s))
                    one = (1,) + (0,) * n
                    assert multiply(P, Q) == multiply(P, R) == multiply(Q, S) == one
                    assert Q == R and S == P
                    assert tuple(a + b for a, b in zip(P, R)) == tuple(a + b for a, b in zip(Q, S))
                    total_coefficients += n + 1
                    assert terms[d] == terms[partner]
                    assert M // d == ell * (M // partner)
                    contribution = (M // d) * terms[d] + (M // partner) * terms[partner]
                    assert contribution == (ell + 1) * (M // partner) * terms[d]
                    assert contribution % 2 == 0
                    pairs += 1
                assert seen == odd_weights
            elif n % 2 and n >= 5:
                odd = odd_pair_audit(n, q, M, numerator)
                odd_first += odd["first_stage_pairs"]
                odd_second += odd["squarefree_pairs"]
                odd_pair_records.append(odd)
            sums.append(int(b))
            pair_counts.append(pairs)
            total_pairs += pairs
        assert sums[0] == sums[1], ("q independence regression", n, qs, sums)
        rows.append({"n": n, "q": list(qs), "M": M, "divisors": len(ds),
                     "b": sums[0], "paired_orbits_per_q": pair_counts,
                     "odd_pairing_per_q": odd_pair_records,
                     "observed_nonnegative": sums[0] >= 0})
        prefix.cache_clear()
        factor.cache_clear()
    return {
        "status": "passed", "scope": "finite exact regression only; no Lean or infinite-proof verdict",
        "n_range": [2, max_n], "q_choices_per_n": 2,
        "direct_polynomial_prefix_crosschecks": crosschecks,
        "reciprocal_prefix_checks": total_reciprocals,
        "even_index_pair_orbit_checks": total_pairs,
        "paired_coefficient_equalities": total_coefficients,
        "odd_first_stage_pairs": odd_first,
        "odd_squarefree_pair_checks": odd_second,
        "negative_individual_summand": negative_example,
        "all_observed_values_nonnegative": all(row["observed_nonnegative"] for row in rows),
        "nonnegativity_proven": False,
        "cases": rows,
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Refusing to run with Python optimization: audit assertions must remain enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=32)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    assert 2 <= args.max_n <= 40, "bounded regression scope is 2..40"
    result = audit(args.max_n)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "cases"}, indent=2))
