"""Finite cross-check of the reviewed parity route; not a formal proof."""
from functools import lru_cache
from math import prod
import json
from sympy import primerange, nextprime, divisors, mobius


@lru_cache(None)
def trunc_cyclotomic(m, degree):
    a = [1] + [0] * degree
    for k in range(1, degree + 1):
        if m % k:
            continue
        exponent = int(mobius(m // k))
        if exponent == 1:
            for i in range(degree, k - 1, -1):
                a[i] -= a[i - k]
        elif exponent == -1:
            for i in range(k, degree + 1):
                a[i] += a[i - k]
    if m == 1:
        a = [-x for x in a]
    return tuple(a)


panels = 0
pair_identities = 0
examples = {}
for n in range(2, 27, 2):
    M = n * prod(int(p) for p in primerange(1, n + 1))
    ds = [int(d) for d in divisors(M)]
    qs = []
    q = n
    for _ in range(3):
        q = int(nextprime(q))
        qs.append(q)
    for q in qs:
        numerator = sum(
            (M // d) * (trunc_cyclotomic(d, n)[n] + trunc_cyclotomic(d * q, n)[n])
            for d in ds
        )
        assert numerator % 2 == 0, (n, q, numerator)
        if n == 2:
            assert numerator == 6, (n, q, numerator)
        else:
            ell = int(nextprime(n // 2))
            assert n // 2 < ell <= n and n % ell != 0 and (M // ell) % ell != 0
            active = {d for d in ds if (M // d) % 2}
            paired = set()
            for d in sorted(active):
                if d % ell:
                    partner = d * ell
                    assert partner in active
                    assert d not in paired and partner not in paired
                    a = trunc_cyclotomic(d, n)
                    aq = trunc_cyclotomic(d * q, n)
                    b = trunc_cyclotomic(partner, n)
                    bq = trunc_cyclotomic(partner * q, n)
                    assert tuple(x + y for x, y in zip(a, aq)) == tuple(
                        x + y for x, y in zip(b, bq)
                    ), (n, q, d)
                    pair_identities += 1
                    paired.update((d, partner))
            assert paired == active
        panels += 1
        if q == qs[0]:
            examples[n] = numerator // 2

assert trunc_cyclotomic(4, 6)[6] + trunc_cyclotomic(28, 6)[6] == -1
print(json.dumps({
    "even_n_range": [2, 26],
    "primes_per_n": 3,
    "complete_integer_panels": panels,
    "full_truncated_pair_identities": pair_identities,
    "n2_endpoint_cases": 3,
    "negative_summand_witness": {"n": 6, "q": 7, "d": 4, "coefficient_sum": -1},
    "examples": examples,
    "scope": "Independent finite arithmetic cross-check; not a Lean verdict or a proof of the full conjecture."
}, indent=2, sort_keys=True))
