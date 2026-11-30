"""Exact independent expansion of the squarefree conditional averages."""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

import sympy as sp


def subsets(primes):
    for size in range(len(primes) + 1):
        yield from combinations(primes, size)


def orientations(k, selected, optional):
    weights = [0, 0]
    absent_weight = prod((F(p, p + 1) for p in optional), start=F(1))
    for tail in subsets(optional):
        d = prod(selected) * prod(tail)
        probability = absent_weight / prod(tail)
        for i, sign in enumerate((1, -1)):
            a = [1] + [0] * k
            for j in range(1, k + 1):
                if d % j:
                    continue
                exponent = -sign * int(sp.mobius(j))
                if exponent == 1:
                    for h in range(k, j - 1, -1):
                        a[h] -= a[h - j]
                elif exponent == -1:
                    for h in range(j, k + 1):
                        a[h] += a[h - j]
                else:
                    raise ValueError("Expected squarefree divisors")
            weights[i] += probability * a[k]
    return tuple(weights)


def check():
    expected = {2: ["1/2"], 3: ["1/6"], 4: ["1/4"], 5: ["1/8"], 6: ["1/3"],
                7: ["1/18"], 8: ["5/24"], 9: ["17/144", "17/144"], 10: ["7/16", "-17/48"]}
    for k, row in expected.items():
        odd_core = list(map(int, sp.primerange(3, isqrt(k) + 1)))
        optional = [p for p in map(int, sp.primerange(2, k + 1)) if p == 2 or p > isqrt(k)]
        actual = [sum(orientations(k, b, optional)) / 2 for b in subsets(odd_core)]
        assert actual == list(map(F, row))
    assert orientations(5, [2], [3, 5]) == (-F(1, 6), -F(7, 12))
    assert orientations(10, [3], [5, 7]) == (0, -F(17, 24))
    assert orientations(10, [2, 3], [5, 7]) == (-F(17, 24), 0)
    assert orientations(34, [3], [7, 11, 13, 17, 19, 23, 29, 31]) == (F(179, 2520), -F(584, 945))
    print("Conditional table and four separate orientation pairs verified by exact subset expansion.")


if __name__ == "__main__":
    check()
