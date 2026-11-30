"""Exact finite coefficient certificates for the canonical A086811 mean."""
from fractions import Fraction
from math import isqrt, prod
from itertools import combinations
import argparse
import json


def primes_to(limit):
    return [p for p in range(2, limit + 1)
            if all(p % t for t in range(2, isqrt(p) + 1))]


def subsets(items):
    for r in range(len(items) + 1):
        yield from combinations(items, r)


def orientations(core, degree):
    """F_B and its reciprocal from the squarefree Euler factors."""
    divisors = [(1, 1)]
    for p in core:
        divisors += [(d*p, -mu) for d, mu in divisors if d*p <= degree]
    series = []
    for s in (1, -1):
        a = [1] + [0]*degree
        for d, mu in divisors:
            if s * mu > 0:
                for k in range(d, degree + 1):
                    a[k] += a[k-d]
            else:
                for k in range(degree, d-1, -1):
                    a[k] -= a[k-d]
        series.append(a)
    return series


def add_tail(a, opposite, p, forced):
    """Multiply by F_B(x^p)^(-s), with extra constant p if optional."""
    degree = len(a)-1
    out = a.copy() if forced else [(p+1)*b for b in a]
    for j in range(1, degree//p+1):
        c = opposite[j]
        if c:
            off = j*p
            for k in range(off, degree+1):
                out[k] += c*a[k-off]
    return out


def layer(ell, degree, primes):
    small = [p for p in primes if p <= isqrt(degree)]
    large = [p for p in primes if isqrt(degree) < p <= degree]
    forced = {p for p in primes if ell % p == 0}
    optional = [p for p in small if p not in forced]
    mandatory = [p for p in small if p in forced]
    den = 2*ell*prod(p+1 for p in set(small+large) | forced)
    total = [0]*(degree+1)
    for t in subsets(optional):
        b = mandatory+list(t)
        weight = prod(p for p in optional if p not in t)
        base = orientations(b, degree)
        for s in (0,1):
            a = base[s]
            for p in large:
                a = add_tail(a, base[1-s], p, p in forced)
            for k,c in enumerate(a):
                total[k] += weight*c
    return total, den


def exact_prefix(limit):
    primes = primes_to(limit)
    result = [Fraction(0)]*(limit+1)
    for ell in range(1, limit//2+1):
        degree = limit//ell
        nums, den = layer(ell, degree, primes)
        for k in range(2, degree+1):
            result[ell*k] += Fraction(nums[k], den)
    return result


def direct_value(n):
    """Small-index check by the defining modulus-divisor formula, without a cutoff."""
    primes = primes_to(n)
    max_exp = []
    for p in primes:
        t,e=n,1
        while t%p==0:
            t//=p
            e+=1
        max_exp.append(e)
    divisors = [(1,1,())]
    for p,e in zip(primes,max_exp):
        divisors = [(d*p**j, l*p**max(j-1,0), rad+((p,) if j else ()))
                    for d,l,rad in divisors for j in range(e+1)]
    ans = Fraction(0)
    for d,l,rad in divisors:
        if n%l: continue
        k=n//l
        # Logarithmic recurrence of +/- log C_rad gives reciprocal orientations.
        r = []
        for i in range(1,k+1):
            r.append(prod((p-1 if i%p==0 else -1) for p in rad))
        for sign in (1,-1):
            a=[1]
            for j in range(1,k+1):
                num=sign*sum(a[j-h]*r[h-1] for h in range(1,j+1))
                assert num%j==0
                a.append(num//j)
            ans+=Fraction(a[-1],2*d)
    return ans/prod(Fraction(p+1,p) for p in primes)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit",type=int)
    parser.add_argument("--direct",type=int,default=16)
    parser.add_argument("--output",default=None)
    args=parser.parse_args()
    values=exact_prefix(args.limit)
    for n in range(2,min(args.limit,args.direct)+1):
        assert values[n]==direct_value(n), (n, values[n],direct_value(n))
    primes=primes_to(args.limit)
    rows=[]
    for n in range(2,args.limit+1):
        e=values[n]
        scaled=n*prod(p+1 for p in primes if p<=n)*e
        assert scaled.denominator==1
        rows.append([n,str(e),str(scaled.numerator)])
    minimum=min(range(2,args.limit+1),key=lambda n:values[n])
    data={"max_degree":args.limit,"direct_check_max":min(args.direct,args.limit),
          "positive_count":sum(v>0 for v in values[2:]),"minimum_index":minimum,
          "minimum_normalized":str(values[minimum]),
          "rows_n_e_n_scaled_integer":rows}
    if args.output:
        with open(args.output,"w",encoding="utf-8") as f:
            json.dump(data,f,indent=2)
            f.write("\n")
    print({k:v for k,v in data.items() if not k.startswith("rows")})
    print("selected", [row for row in rows if row[0] in (2,7,14,34,106,args.limit)])


if __name__=="__main__":
    main()
