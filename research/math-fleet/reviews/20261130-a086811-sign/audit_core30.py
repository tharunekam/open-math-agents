"""Independent polynomial-division and residue-period replay of the core 30 proof."""
from fractions import Fraction
from itertools import combinations
from math import gcd
import json
from pathlib import Path


def quotient(numerator,denominator):
    assert denominator[-1] in (-1,1)
    rem=numerator.copy()
    q=[0]*(len(rem)-len(denominator)+1)
    for i in range(len(q)-1,-1,-1):
        q[i]=rem[i+len(denominator)-1]*denominator[-1]
        for j,c in enumerate(denominator):
            rem[i+j]-=q[i]*c
    assert not any(rem)
    return q


def xp_minus_one(d):
    return [-1]+[0]*(d-1)+[1]


def main():
    P=[2,3,5]
    ds=[1,2,3,5,6,10,15,30]
    cyclo={}
    # First construct monic Phi_d by division of x^d-1; normalize d=1 afterwards.
    for d in ds:
        a=xp_minus_one(d)
        for j in ds:
            if j<d and d%j==0:
                a=quotient(a,cyclo[j])
        cyclo[d]=a
    cyclo[1]=[1,-1]
    numerator={}
    for d in ds:
        numerator[d]=quotient([-v for v in xp_minus_one(d)],cyclo[d])
    def us(k):
        s,u=Fraction(),Fraction()
        for d in ds:
            c=cyclo[d][k] if k<len(cyclo[d]) else 0
            ix=k%d
            recip=numerator[d][ix] if ix<len(numerator[d]) else 0
            mu=(-1)**sum(d%p==0 for p in P)
            u+=Fraction(mu*(c-recip),2*d)
            s+=Fraction(c+recip,2*d)
        return u,s
    tail=[us(k) for k in range(30,60)]
    utr,st=zip(*tail)
    units=[1,7,11,13,17,19,23,29]
    V=[sum(-min(0,utr[(r-a)%30]) for a in units) for r in range(30)]
    margin=min(st[r]-V[r]/30 for r in range(30))
    E=sum(abs(us(k)[0]-utr[k]) for k in range(9))
    cert=json.loads(Path(__file__).with_name("core30_certificate.json").read_text())
    assert [str(x) for x in st]==cert["st"]
    assert [str(x) for x in utr]==cert["ut"]
    assert margin==Fraction(29,360) and max(V)==Fraction(147,20) and E==Fraction(7,4)
    ps=set(range(2,227))
    for p in range(2,16):
        if p in ps:
            ps.difference_update(range(p*p,227,p))
    vals={}
    for n in range(2,227):
        v=us(n)[1]
        for p in ps:
            if p<=n and 2*p>n and gcd(p,30)==1:
                v+=min(0,us(n-p)[0])/Fraction(p+1)
        vals[n]=v
    assert min(vals.values())==Fraction(317,3600) and vals[31]==min(vals.values())
    assert all(x>0 for x in vals.values())
    print(json.dumps({"method":"exact polynomial division and periodic reciprocal numerators", "table_entries_agree":60,
                      "margin":str(margin),"V_max":str(max(V)),"E":str(E),"count":len(vals),
                      "minimum":str(min(vals.values())),"index":min(vals,key=vals.get)},indent=2))


if __name__ == "__main__":
    main()
