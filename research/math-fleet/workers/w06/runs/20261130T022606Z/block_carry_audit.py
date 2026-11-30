"""Finite audits of the block-carry identity and CRT local-payment construction.
Not a Lean proof and not an endpoint search for Erdos 396.
"""
from math import comb, factorial, prod, gcd
from itertools import product
from random import Random

PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41,43)

def vp(x,p):
    assert x>0
    v=0
    while x%p==0:
        x//=p; v+=1
    return v

def legendre_factorial(n,p):
    s=0
    while n:
        n//=p; s+=n
    return s

def central_val(n,p):
    return legendre_factorial(2*n,p)-2*legendre_factorial(n,p)

def digit_carries(n,p):
    c=v=0
    while n:
        n,d=divmod(n,p)
        c=int(2*d+c>=p)
        v+=c
    return v

def check(p,e,j,q):
    P=p**e; n=P*q+j
    low=central_val(j,p); high=central_val(q,p)
    bonus=(2*j//P)*vp(2*q+1,p)
    assert central_val(n,p)==low+high+bonus
    assert digit_carries(n,p)==low+high+bonus
    return bonus>0

count=bonus_count=0
# Cover all low blocks when small, both sides of midpoint and near edges otherwise.
for p in PRIMES:
    for e in range(5):
        P=p**e
        js=range(P) if P<=125 else sorted({0,1,P//2-1,P//2,P//2+1,P-2,P-1})
        for j,q in product(js,range(101)):
            bonus_count+=check(p,e,j,q); count+=1
# Large exponent and repeated half-digit blocks: targeted tests, not endpoints.
rng=Random(396)
for _ in range(5000):
    p=rng.choice(PRIMES); e=rng.randrange(1,20); P=p**e
    j=rng.randrange(P); q=rng.randrange(10**12)
    bonus_count+=check(p,e,j,q); count+=1
for p in PRIMES[1:]:
    for r in range(1,16):
        q=(p**r-1)//2; j=(p+1)//2
        assert vp(2*q+1,p)==r
        assert central_val(q,p)==0
        assert central_val(p*q+j,p)==1+r
        bonus_count+=check(p,1,j,q); count+=1
# Independent direct binomial checks.
small=0
for n in range(200):
    x=comb(2*n,n)
    for p in PRIMES:
        assert vp(x,p)==central_val(n,p)==digit_carries(n,p); small+=1

# One can force exact exponents at chosen offsets for finitely many large primes.
def crt_pair(a,m,b,n):
    assert gcd(m,n)==1
    return (a + m*((b-a)*pow(m,-1,n)%n))%(m*n), m*n

def local_residue(p,e,j):
    P=p**e
    delta=int(2*j>=p)
    if 2*j>=P: # automatically paid because e=1, one low carry
        assert e==1
        return j+P,P*p
    r=e-delta
    q=(p**r+1)//2 if r>0 else 1
    return j+P*q,P*p**max(r,1)

L=19;s=12
M=factorial(L)//2**(s-1)*prod(p for p in PRIMES if L//2<p<=L)
assert (2**s-1) and factorial(L)%(2**s-1)==0
spec=[(23,1,0),(29,2,17),(31,3,7),(37,1,18)]
a,m=M-1,M
for p,e,j in spec:
    b,d=local_residue(p,e,j);a,m=crt_pair(a,m,b,d)
# Also avoid 41 and 43 altogether.
for p in (41,43): a,m=crt_pair(a,m,p-1,p)
crt_checks=0
for t in range(20):
    n=a+(t+1)*m
    assert (n+1)%M==0
    for p,e,j in spec:
        assert vp(n-j,p)==e
        assert sum(vp(n-i,p) for i in range(L))==e
        assert central_val(n,p)>=e
        crt_checks+=1
    for p in (41,43):
        assert all((n-i)%p for i in range(L))
        crt_checks+=1
print('block identity cases:',count)
print('positive boundary-bonus cases:',bonus_count)
print('direct binomial valuation cases:',small)
print('finite CRT local-payment/avoidance checks:',crt_checks)
print('example n residue:',a)
print('example period:',m)
print('PASS; no assertion of full-window divisibility or Lean verification')
