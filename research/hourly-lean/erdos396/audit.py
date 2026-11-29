"""Audit known Erdős 396 witnesses and a local k=18 exclusion, not Lean.
SymPy proposes factorizations; the recursive Lucas check validates them.
No minimality or global nonexistence is claimed.
"""
from collections import Counter
from functools import lru_cache
from math import prod
from sympy import factorint

@lru_cache(None)
def certify_prime(p):
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    f = factorint(p-1)
    assert prod(int(q)**int(e) for q,e in f.items()) == p-1
    assert all(certify_prime(int(q)) for q in f)
    # Lucas criterion: a has exact multiplicative order p-1 modulo p.
    for a in range(2, min(p, 10000)):
        if pow(a,p-1,p)==1 and all(pow(a,(p-1)//int(q),p)!=1 for q in f):
            return True
    return False

def factors(m):
    f = {int(p):int(e) for p,e in factorint(m).items()}
    assert prod(p**e for p,e in f.items()) == m
    assert all(certify_prime(p) for p in f)
    return f

def carries(n,p):
    q=p; c=0
    while q<=2*n:
        c += 2*(n%q)>=q
        q *= p
    return c

def audit(n,k):
    f=Counter()
    for i in range(k+1):
        f.update(factors(n-i))
    assert prod(p**e for p,e in f.items()) == prod(n-i for i in range(k+1))
    assert all(carries(n,p)>=e for p,e in f.items())
    print(f'k={k}: n={n}, {len(f)} certified primes; every valuation sufficient')

def excluded(m,k,p):
    assert certify_prime(p) and m%p==0 and p>2*k and p*p>2*(m+k)
    # For m<=n<=m+k, n mod p = n-m <= k, so no first carry.
    # All p^j for j>=2 exceed 2n, so no higher carry either.
    # But p divides the falling factorial since it includes m.
    assert all(carries(n,p)==0 for n in range(m,m+k+1))
    return (m,m+k)

if __name__ == '__main__':
    audit(20021368432952099,16)
    n=70020105129170771310930252
    audit(n,17)
    left=excluded(n-18,18,7789946459403533897)
    right=excluded(n+1,18,173808565282829)
    assert left[1]+1==right[0]
    print(f'k=18: no endpoint in [{left[0]}, {right[1]}] ({right[1]-left[0]+1} integers)')
    print('Lucas-certified prime cache:',certify_prime.cache_info())
