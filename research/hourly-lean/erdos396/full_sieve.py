"""Exact valuation exclusion for the progression n = M*t-1, k=18.
Usage: python full_sieve.py START END OUTPUT.csv (inclusive bounds).
SymPy factorint is used to propose prime witnesses, independently verified by verify.py.
"""
import argparse, csv, math
from collections import Counter
from sympy import factorint, isprime

M = 59_397_021_684_000
K = 18
SMALL = (2,3,5,7,11,13,17,19)

def valuations(n,p):
    a,b,c = n,n-K-1,2*n
    required=available=0
    while c:
        a//=p; b//=p; c//=p
        required += a-b
        available += c-2*a
    return required,available

def exclude(n):
    for p in SMALL:
        a,b=valuations(n,p)
        if a>b: return p,a,b
    for j in range(K+1):
        m=n-j
        # For p>19, only this term of the length-19 block can be divisible by p.
        fs=factorint(m)
        assert math.prod(int(p)**int(e) for p,e in fs.items())==m
        for p,e in sorted(fs.items(),reverse=True):
            p,e=int(p),int(e)
            if p<=19: continue
            a,b=valuations(n,p)
            assert a==e
            if a>b:
                assert isprime(p)
                return p,a,b
    return None

def main():
    parser=argparse.ArgumentParser(); parser.add_argument('start',type=int);parser.add_argument('end',type=int);parser.add_argument('output');args=parser.parse_args()
    assert 1<=args.start<=args.end and M*args.end<2**64
    stats=Counter()
    with open(args.output,'w',newline='') as f:
        w=csv.writer(f);w.writerow(['t','prime','required','available'])
        for t in range(args.start,args.end+1):
            result=exclude(M*t-1)
            if result is None:
                w.writerow([t,'','','']);stats['survived']+=1
            else:
                p,a,b=result;w.writerow([t,p,a,b]);stats['excluded']+=1
                stats['small' if p<=19 else 'large']+=1
    print(dict(stats),flush=True)
if __name__=='__main__':main()
