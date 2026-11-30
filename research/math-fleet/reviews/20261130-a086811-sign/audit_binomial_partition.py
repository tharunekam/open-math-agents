"""Independent exact replay by grouping Euler-product monomials by part multiplicity."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import gcd, lcm, prod
from pathlib import Path
from sys import argv


@cache
def mobius(n):
    r = n
    out = 1
    p = 2
    while p*p <= r:
        if r % p == 0:
            r //= p
            out = -out
            if r % p == 0:
                return 0
        p += 1
    return -out if r > 1 else out


@cache
def psi_squarefree(n):
    p = 2
    ans = 1
    while p*p <= n:
        if n % p == 0:
            ans *= p+1
            n //= p
        p += 1
    return ans * (n+1 if n > 1 else 1)


def partitions(n, greatest=1):
    if n == 0:
        yield ()
    else:
        for part in range(greatest, n+1):
            for tail in partitions(n-part, part):
                yield (part,)+tail


def coefficient(n):
    grouped = Counter()
    count = 0
    for parts in partitions(n):
        count += 1
        mult = Counter(parts)
        g = gcd(*mult)
        L = lcm(*mult)
        if mobius(L//g) == 0:
            continue
        twice = 0
        for orientation in (1, -1):
            term = 1
            for j,m in mult.items():
                if orientation*mobius(L//j) == 1:
                    if m > 1:
                        term = 0
                        break
                    term = -term
            twice += term
        if twice:
            grouped[2*g*psi_squarefree(L//g)] += twice
    return sum((Fraction(a,b) for b,a in grouped.items()), Fraction(0)), count


def main():
    last = int(argv[1]) if len(argv) > 1 else 44
    filename = Path(__file__).with_name("full_coefficients_512.json")
    target = json.loads(filename.read_text())
    expected = {n: Fraction(v) for n,v,_ in target["rows_n_e_n_scaled_integer"]}
    counts = 0
    actual = None
    for n in range(2,last+1):
        actual, count = coefficient(n)
        counts += count
        assert actual == expected[n], (n,actual,expected[n])
    print(json.dumps({"method":"Euler binomial partitions via lcm and gcd",
                      "first":2, "last":last,"values_agree":last-1,
                      "partitions":counts,"final_rational":str(actual)},indent=2))


if __name__ == "__main__":
    main()
