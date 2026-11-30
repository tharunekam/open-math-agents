"""Exact arithmetic audit of a termwise Ramanujan-moment positivity route.

This checks a stronger proposed route, not a counterexample to A086811.
Only Python's standard library is used. Nothing is fetched or executed remotely.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from math import factorial, gcd, prod
from pathlib import Path


@lru_cache(None)
def factor(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            result.append((p, e))
        p += 1
    if n > 1:
        result.append((n, 1))
    return tuple(result)


@lru_cache(None)
def divisors(n):
    result = [1]
    for p, e in factor(n):
        result = [d * p ** j for d in result for j in range(e + 1)]
    return tuple(sorted(result))


def mobius(n):
    factors = factor(n)
    return 0 if any(e > 1 for _, e in factors) else (-1) ** len(factors)


def ramanujan(d, k):
    return sum(r * mobius(d // r) for r in divisors(gcd(d, k)))


def partitions(n, start=1):
    if n == 0:
        yield ()
    for first in range(start, n + 1):
        for tail in partitions(n - first, first):
            yield (first,) + tail


def cyclotomic_coefficients(d, bound):
    if d == 1:
        return [-1, 1] + [0] * (bound - 1)
    coefficients = [1] + [0] * bound
    for k in divisors(d):
        if k > bound:
            continue
        exponent = mobius(d // k)
        if exponent == 1:
            old = coefficients[:]
            for j in range(k, bound + 1):
                coefficients[j] = old[j] - old[j - k]
        elif exponent == -1:
            for j in range(k, bound + 1):
                coefficients[j] += coefficients[j - k]
    return coefficients


def rational(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def main():
    n, M, q, p = 10, 2100, 11, 3
    assert M == n * prod(r for r in range(2, n + 1) if factor(r) == ((r, 1),))
    assert factor(q) == ((q, 1),) and q > n
    table = []
    for parts in partitions(n):
        if len(parts) % 2:
            continue
        moment = sum((Fraction(prod(ramanujan(d, k) for k in parts), d)
                      for d in divisors(M)), Fraction(0))
        denominator = prod(k ** count * factorial(count) for k, count in Counter(parts).items())
        contribution = M * moment / denominator
        table.append({"partition": parts, "moment": rational(moment),
                      "expansion_denominator": denominator,
                      "contribution": rational(contribution)})
    selected = next(row for row in table if row["partition"] == (1, p, p, p))
    assert selected["moment"] == rational(Fraction(-24, 7))
    assert selected["contribution"] == rational(Fraction(-400, 9))
    local_factors = [(r, sum((Fraction(ramanujan(r ** a, 1) *
                                            ramanujan(r ** a, p) ** 3, r ** a)
                             for a in range(e + 1)), Fraction(0)))
                     for r, e in factor(M)]
    assert prod(x for _, x in local_factors) == Fraction(-24, 7)
    symbolic_factor = (1 - Fraction((p - 1) ** 3, p)) * prod(
        1 + Fraction(1, r) for r, _ in factor(M) if r != p)
    assert symbolic_factor == Fraction(-24, 7)
    expansion_total = sum((Fraction(**row["contribution"]) for row in table), Fraction(0))
    direct_total = sum((Fraction(M, 2 * d) *
                        (cyclotomic_coefficients(d, n)[n] +
                         cyclotomic_coefficients(d * q, n)[n])
                        for d in divisors(M)), Fraction(0))
    assert expansion_total == direct_total == 1116
    result = {
        "schema_version": 1,
        "repository_scope": "tharunekam/open-math-agents",
        "purpose": "refute_termwise_moment_positivity_only",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "parameters": {"n": n, "M": M, "q": q, "p": p},
        "divisors_enumerated": len(divisors(M)),
        "selected_partition": selected,
        "prime_local_factors": [{"prime": r, "factor": rational(x)} for r, x in local_factors],
        "even_length_partitions": len(table),
        "negative_partition_contributions": sum(row["contribution"]["numerator"] < 0 for row in table),
        "partition_table": table,
        "full_sum_from_moments": rational(expansion_total),
        "full_sum_from_truncated_cyclotomics": rational(direct_total),
        "full_target_counterexample": False,
        "nonnegativity_proof": False,
        "lean_checked": False,
    }
    destination = Path(__file__).with_name("EXACT_ARITHMETIC.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "partition_table"}))


if __name__ == "__main__":
    main()
