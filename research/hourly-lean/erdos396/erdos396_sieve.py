"""Exact necessary-condition window sieve for Erdős 396, no Lean claim.
All rejected endpoints have an explicit deficient prime valuation.
Survivors are not certified witnesses. No primality oracle needed in sieve.
"""
import argparse
from math import comb, isqrt, prod
from time import perf_counter


def primes_up_to(B):
    s = bytearray(b'\1') * (B + 1)
    s[:2] = b'\0\0'
    for p in range(2, isqrt(B) + 1):
        if s[p]:
            s[p*p:B+1:p] = b'\0' * ((B-p*p)//p+1)
    return [p for p in range(2,B+1) if s[p]]


def deficit(n, k, p):
    """v_p(n(n-1)...(n-k)) - v_p(C(2n,n)), exactly."""
    q, d = p, 0
    while q <= 2*n:
        d += n//q - (n-k-1)//q - (2*(n%q) >= q)
        q *= p
    return d


def sieve(lo, hi, k, B):
    assert hi >= lo > k >= 0 and B >= 2
    alive = bytearray(b'\1') * (hi-lo+1)
    stage = []
    for p in primes_up_to(B):
        if p <= 2*k:
            # Exact valuations at each surviving endpoint.
            for j, ok in enumerate(alive):
                if ok and deficit(lo+j,k,p)>0:
                    alive[j]=0
        else:
            # At most one p-multiple m per length-(k+1) window.
            # For 0<=i<=k<p/2, neither residue threshold at any p^j
            # nor wrap is crossed from m to m+i. Thus the deficit
            # is the same throughout that interval, including at m.
            for m in range(((lo-k+p-1)//p)*p, hi+1, p):
                a,b=max(0,m-lo),min(hi-lo,m+k-lo)+1
                if not any(alive[a:b]):
                    continue
                # m may be <=k when lo is tiny; deficit(m,k,p)
                # would have a negative endpoint. The interval still
                # has constant valuation for n>k, so evaluate at a.
                if deficit(lo+a,k,p)>0:
                    alive[a:b]=b'\0'*(b-a)
        if p <= 2*k or p in (97,997,9973,99991,199999,999983):
            stage.append((p,alive.count(1)))
    return alive,stage


def selftest():
    # All small-range sieve decisions agree with exact giant integer divisibility.
    for k in range(0,12):
        lo,hi=k+1,300
        mask,_=sieve(lo,hi,k,hi)
        expected=bytearray(comb(2*n,n)%prod(range(n-k,n+1))==0 for n in range(lo,hi+1))
        assert mask==expected,(k, [lo+i for i,(a,b) in enumerate(zip(mask,expected)) if a!=b])
    # B-limited screening also agrees with independent per-endpoint valuation evaluation.
    for k in (0,1,7,18,30):
        lo,hi=70020105129170771310930252-200,70020105129170771310930252+200
        B=200
        mask,_=sieve(lo,hi,k,B)
        assert mask==bytearray(all(deficit(n,k,p)<=0 for p in primes_up_to(B)) for n in range(lo,hi+1))
    print('Self-test: 12 complete small windows, 5 large partial screens passed.')


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--center',type=int,default=70020105129170771310930252)
    a.add_argument('--radius',type=int,default=500000)
    a.add_argument('--k',type=int,default=18)
    a.add_argument('--bound',type=int,default=200000)
    args=a.parse_args()
    selftest(); t=perf_counter()
    lo,hi=args.center-args.radius,args.center+args.radius
    mask,stage=sieve(lo,hi,args.k,args.bound)
    for p,c in stage: print(f'p<={p}: {c} survive')
    print(f'[{lo},{hi}], k={args.k}, B={args.bound}: {mask.count(0)} excluded, {mask.count(1)} survive, {perf_counter()-t:.2f}s')
    print('Closest surviving offsets:',sorted((i-args.radius for i,v in enumerate(mask) if v),key=abs)[:20])
