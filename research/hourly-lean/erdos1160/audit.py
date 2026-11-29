"""Exact integer cross-checks of the arithmetic only; no group count verification."""
from math import isqrt

def budget(C,k):
    R=C+20; m=k+R
    return 2*m**3 - (12*m*m+27*m+m*(2*k*k+C*(k+1)))

def prime_factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            a=0
            while n%p==0: n//=p; a+=1
            yield p,a
        p+=1
    if n>1: yield n,1

if __name__=='__main__':
    count=0
    for C in range(201):
        for k in range(501):
            assert budget(C,k)>=0
            count+=1
    # General polynomial gap, with arbitrary R, not just C+20.
    for R in range(1,101):
        for k in range(501):
            m=k+R
            assert 2*m**3-2*m*k*k-2*R*m*m == 2*R*m*k
    # Exercise prime-power exponent argument at smaller abstract offsets R.
    tested=0
    for R in range(1,4):
        for k in range(2*R, min(11, 2*R+5)):
            m=k+R
            for n in range(1,2**m):
                if n%(2**k)==0: continue
                for p,a in prime_factors(n):
                    assert a<=k
                    if p!=2:
                        assert 2**(3*a)<=p**(2*a)<=2**(2*m)<=2**(3*k)
                    tested+=1
    print(f'budget cases: {count}; gap identity cases: {100*501}; prime-power divisor checks: {tested}')
