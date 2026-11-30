"""Prove the dyadic rough-prime sign for K=30 via exact residue margins."""
from fractions import Fraction
from math import ceil, gcd, isqrt
import json


def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]


def mobius(n):
    p=2
    parity=1
    while p*p<=n:
        if n%p==0:
            n//=p
            parity=-parity
            if n%p==0:
                return 0
        p+=1
    return -parity if n>1 else parity


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def literal_pair(d,N):
    pairs=[]
    for sign in (1,-1):
        a=[1]+[0]*N
        for j in divisors(d):
            e=sign*mobius(d//j)
            if e==1:
                for k in range(N,j-1,-1):
                    a[k]-=a[k-j]
            if e==-1:
                for k in range(j,N+1):
                    a[k]+=a[k-j]
        pairs.append(a)
    return pairs


def verify(K=30):
    factors=divisors(K)
    units=[i for i in range(K) if gcd(i,K)==1]
    h=len(units)   # max degree among d|K, since phi(d) divides phi(K)
    s=[Fraction(0)]*(2*K)
    u=[Fraction(0)]*(2*K)
    for d in factors:
        c,b=literal_pair(d,2*K-1)
        for i in range(2*K):
            s[i]+=Fraction(c[i]+b[i],2*d)
            u[i]+=Fraction(mobius(d)*(c[i]-b[i]),2*d)
    st=s[K:]
    ut=u[K:]
    loss=[sum(max(Fraction(0),-ut[(j-a)%K]) for a in units) for j in range(K)]
    distances=[abs(u[k]-ut[k%K]) for k in range(h+1)]
    delta=min(st[j]-loss[j]/K for j in range(K))
    error=2*(max(loss)+sum(distances))
    assert delta>0
    N=max(h,ceil(error/delta))
    worst=[]
    for n in range(2,N+1):
        v=s[n] if n<=h else st[n%K]
        for p in range(n//2+1,n+1):
            if gcd(p,K)!=1 or not prime(p):
                continue
            k=n-p
            directional=u[k] if k<=h else ut[k%K]
            v+=min(Fraction(0),directional)/(p+1)
        worst.append(v)
    assert min(worst)>0
    return {"K":K,"max_polynomial_degree":h,"minimum_margin":str(delta),
            "max_residue_loss":str(max(loss)),"early_discrepancy":str(sum(distances)),
            "error_constant":str(error),"check_through":N,
            "finite_minimum":str(min(worst)),
            "finite_minimum_index":worst.index(min(worst))+2,
            "st":[str(x) for x in st],"ut":[str(x) for x in ut],
            "finite_positive_count":len(worst)}


if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
