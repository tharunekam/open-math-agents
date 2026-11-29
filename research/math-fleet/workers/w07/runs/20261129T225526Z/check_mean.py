from sympy import primerange, nextprime, divisors, mobius, factorint
from math import prod
from functools import lru_cache
@lru_cache(None)
def coefficient(d,n):
    # Truncated exact cyclotomic product over divisors e<=n.
    a=[1]+[0]*n
    for e in range(1,n+1):
        if d%e: continue
        mu=int(mobius(d//e))
        if mu==1:
            for i in range(n,e-1,-1): a[i]-=a[i-e]
        elif mu==-1:
            for i in range(e,n+1): a[i]+=a[i-e]
    return -a[n] if d==1 else a[n]
for n in range(2,23,2):
    M=n*prod(int(p) for p in primerange(n+1)); q=int(nextprime(n))
    D=[int(d) for d in divisors(M)]
    def term(d):return (M//d)*(coefficient(d,n)+coefficient(d*q,n))
    assert sum(map(term,D))%2==0
    if n>2:
        ell=next(int(p) for p in primerange(n//2+1,n+1))
        assert M%ell==0 and M%(ell*ell)!=0
        for d in D:
            if M//d%2 and d%ell:
                assert term(d)%2==term(d*ell)%2,(n,d,ell)
    print(n,sum(map(term,D))//2)
print('PASS: n=2,4,...,22; integer numerator and paired odd-weight terms for n>=4.')
