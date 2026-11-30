"""Compare the residue formulas with independent cyclotomic series arithmetic."""

import json
from fractions import Fraction as F
from math import prod
from pathlib import Path

import sympy as sp


def coefficients(d, nmax):
    x = sp.Symbol("x")
    c = [1, -1] if d == 1 else [
        int(value) for value in reversed(sp.Poly(sp.cyclotomic_poly(d, x), x).all_coeffs())
    ]
    inverse = [1]
    for n in range(1, nmax + 1):
        inverse.append(-sum(c[j] * inverse[n - j] for j in range(1, min(n, len(c) - 1) + 1)))
    return [value + (c[n] if n < len(c) else 0) for n, value in enumerate(inverse)]


def signed_products(primes):
    return [prod((1 + F(sign, p) for p in primes), start=F(1)) for sign in (1, -1)]


def run(nmax=256):
    data = {d: coefficients(d, nmax) for d in range(1, nmax + 1)}
    checks = {"single_prime": 0, "T0": 0, "T1": 0, "T2": 0, "T3": 0, "union_012": 0, "union_0123": 0,
              "disjoint_rough_residues": 0}
    for n in range(2, nmax + 1):
        prime_set = list(map(int, sp.primerange(2, n + 1)))
        M = n * prod(prime_set)
        sigma = sum(F(1, int(d)) for d in sp.divisors(n))
        t1 = F(int(sp.totient(n - 1)), n - 1)
        blocks = [{int(d) for d in sp.divisors(sp.gcd(M, n - j))} for j in range(min(n, 4))]
        def actual(ds):
            return sum(F(data[d][n], d) for d in ds)
        primesector = 1 + sum(F(1, p) for p in prime_set if n % p == 0) - sum(
            F(1, p) for p in prime_set if (n - 1) % p == 0)
        assert actual([1, *prime_set]) == primesector
        assert actual(blocks[0]) == sigma and actual(blocks[1]) == t1
        for key in ("single_prime", "T0", "T1"):
            checks[key] += 1
        if n == 2:
            continue
        even = int(n % 2 == 0)
        A, B = signed_products([p for p in prime_set if p > 2 and (n - 2) % p == 0])
        t2 = (1 + F(even, 2)) * (A + B) / 2 - F(int(n % 4 == 2), 4) * B
        s2 = sigma + t1 + t2 - 2 - F(even, 2)
        assert actual(blocks[2]) == t2 and actual(set.union(*blocks[:3])) == s2 > 0
        checks["T2"] += 1
        checks["union_012"] += 1
        if n == 3:
            continue
        d3 = int(n % 3 == 0)
        d9 = int(n % 9 == 3)
        U, V = signed_products([p for p in prime_set if p > 3 and (n - 3) % p == 0])
        f = n % 2
        t3 = (1 - F(f, 2)) * ((1 + F(d3, 3)) * (U + V) / 2 - F(d9, 9) * V)
        s3 = s2 + t3 - 1 + F(f, 2) - F(d3, 3)
        assert actual(blocks[3]) == t3 and actual(set.union(*blocks)) == s3 > 0
        checks["T3"] += 1
        checks["union_0123"] += 1
        rough = set()
        for j in range(2, n):
            primes = [p for p in prime_set if p > j and (n - j) % p == 0]
            ds = set(map(int, sp.divisors(prod(primes)))) - {1}
            assert not rough.intersection(ds)
            rough.update(ds)
            for d in ds:
                assert n % d == j and data[d][n] == int(len(sp.factorint(d)) % 2 == 0)
                checks["disjoint_rough_residues"] += 1
    # n=4 is small enough to inspect every divisor of the prescribed modulus.
    n, modulus = 4, 24
    union = set().union(*(sp.divisors(sp.gcd(modulus, n - j)) for j in range(4)))
    complement = {int(d): F(data[int(d)][n], int(d)) for d in sp.divisors(modulus) if d not in union}
    assert sum(complement.values()) == -F(1, 12)
    assert 1 + F(1, 31) - F(1, 2) - F(1, 3) - F(1, 5) == -F(1, 930)
    result = {"maximum_n": nmax, "checks": checks, "prime_sector_n31": "-1/930",
              "union_complement_n4": {str(d): str(v) for d, v in complement.items()},
              "union_complement_n4_total": str(sum(complement.values())),
              "scope": "Independent finite checks of the displayed residue identities and partial grouping only."}
    Path(__file__).with_name("residue_checks.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    run()
