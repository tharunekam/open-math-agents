"""Improved width-19 alignment; exact partial prime screening, not a proof.
Requires erdos396_sieve.py in the same directory. No nonstandard packages.
"""
from math import factorial, prod, comb
from time import perf_counter
from erdos396_sieve import primes_up_to, deficit

L=19
M=factorial(L)//2**11
P=(11,13,17,19)
FORBIDDEN={p:pow(M//p,-1,p) for p in P}


def allowed(t):
    return all(t%p != r for p,r in FORBIDDEN.items())


def scan(tlo,thi,B):
    assert 1<=tlo<=thi and B>=19
    alive=bytearray(allowed(t) for t in range(tlo,thi+1))
    stats=[(19,alive.count(1))]
    for p in primes_up_to(B):
        if p<=19:
            continue
        # M is 19-smooth. A p-multiple occurs exactly when
        # M*t-j == 0 mod p for some 1<=j<=19. Distinct residues.
        inv=pow(M,-1,p)
        for j in range(1,L+1):
            first=(j*inv-tlo)%p
            for z in range(first,len(alive),p):
                if alive[z] and deficit(M*(tlo+z)-1,L-1,p)>0:
                    alive[z]=0
        if p in (97,997,9973,99991,199999,999983):
            stats.append((p,alive.count(1)))
    return alive,stats


def selftest():
    assert M==59397021684000 and FORBIDDEN=={11:4,13:9,17:13,19:4}
    # Independent test of every small-prime valuation for the first 10000 multipliers.
    ps=primes_up_to(19)
    for t in range(1,10001):
        if allowed(t):
            assert all(deficit(M*t-1,L-1,p)<=0 for p in ps),t
    # Check the progression sieve against direct per-endpoint prime evaluation.
    for lo in (1,1178848756000):
        B=1000
        mask,_=scan(lo,lo+199,B)
        ps=primes_up_to(B)
        assert mask==bytearray(allowed(t) and all(deficit(M*t-1,L-1,p)<=0 for p in ps) for t in range(lo,lo+200))
    print('Alignment tests: 10000 multipliers checked for small-prime payment; two progression screens cross-checked.')


if __name__=='__main__':
    selftest()
    center=(70020105129170771310930252+1)//M
    lo,hi=center-50000,center+50000
    B=200000
    start=perf_counter()
    mask,stats=scan(lo,hi,B)
    print('M=',M,'forbidden=',FORBIDDEN)
    print('multipliers:',lo,hi,'prime cutoff:',B)
    for p,c in stats: print(f'p<={p}: {c} survive')
    print('Total survivors:',mask.count(1),'elapsed:',round(perf_counter()-start,2),'s')
    print('Closest surviving multipliers:',sorted((lo+i for i,v in enumerate(mask) if v),key=lambda t:abs(t-center))[:20])
