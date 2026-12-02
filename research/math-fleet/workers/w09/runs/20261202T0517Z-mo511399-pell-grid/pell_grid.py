"""Prescribe two square products using arbitrary low square classes in each coefficient.
All reported witnesses are checked by integer square root, also after elliptic additions.
"""
import argparse
import collections
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from sympy import primerange

def unit(D, limit):
    base=math.isqrt(D)
    if base*base==D:return None
    z=0; e=1; a=base; u,v,s,t=0,1,1,0
    while True:
        u,v=v,a*v+u
        s,t=t,a*t+s
        if v>limit:return None
        if v*v-D*t*t==1:return v,t
        z=e*a-z
        e=(D-z*z)//e
        a=(base+z)//e

def kernels(n):
    a=list(range(n+1))
    for p in range(2,math.isqrt(n)+1):
        if a[p]!=p:continue
        for m in range(p*p,n+1,p*p):
            while a[m]%(p*p)==0:a[m]//=p*p
    return a

def square(n):
    t=math.isqrt(n)
    return t*t==n

def candidates(u,v,cfg,kernel):
    groups=collections.defaultdict(set)
    seeds=collections.defaultdict(list)
    for a in range(1,cfg.seed+1):
        U,V=a*u+1,a*v+1
        k,l=kernel[U],kernel[V]
        if max(k,l)<=cfg.classes:
            seeds[k,l].append((math.isqrt(U//k),math.isqrt(V//l)))
    for (k,l),seed in seeds.items():
        group=groups[k,l]
        step=unit(u*v*k*l,math.isqrt(cfg.cap*u))
        for s,t in seed:
            for sb in [s,-s]:
                i,j=sb,t
                for _ in range(cfg.powers+1):
                    au=k*i*i-1
                    if au>cfg.cap*u:break
                    if au>0 and au%u==0:
                        a=au//u
                        assert a*v+1==l*j*j
                        group.add(a)
                    if step is None:break
                    P,Q=step
                    i,j=P*i+Q*u*l*j,P*j+Q*v*k*i
    return groups

def generate(groups):
    coeffs=sorted(set.union(*groups.values()))
    ix={a:i for i,a in enumerate(coeffs)}
    triple=[];keys=sorted(groups)
    for i,A in enumerate(keys):
        k,l=A
        for B in keys[i:]:
            p,q=B
            C=(k*p//math.gcd(k,p)**2,l*q//math.gcd(l,q)**2)
            if C<B or C not in groups:continue
            for a in groups[A]:
                for b in groups[B]:
                    if A==B and a>=b:continue
                    for c in groups[C]:
                        if B==C and b>=c:continue
                        triple.append((ix[a],ix[b],ix[c]))
    return coeffs,np.array(triple,dtype=np.int32).reshape((-1,3))

def add(P,Q,A,B):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z and y+w==0:return None
    m=(3*x*x+2*A*x+B)/(2*y) if x==z else (y-w)/(x-z)
    t=m*m-A-x-z
    return t,m*(x-t)-y

def elliptic(abcs,xs,depth=2):
    a,b,c=abcs;K=a*b*c;A=a*b+a*c+b*c;B=K*(a+b+c)
    f=lambda x:(a*x+1)*(b*x+1)*(c*x+1)
    known={(Fraction(K*x),Fraction(sign*K*math.isqrt(f(x)))) for x in {0,*xs} for sign in (-1,1)}
    known|={(Fraction(-j),Fraction(0)) for j in [a*b,a*c,b*c]}
    allp=set(known)
    for h in range(depth):
        frontier={add(p,q,A,B) for p in allp for q in known}
        allp |= {p for p in frontier if p}
    return sorted({int(p[0]/K) for p in allp if p[0]>0 and (p[0]/K).denominator==1})

def search_pair(u,v,cfg,kern,primes,tables,out):
    groups=candidates(u,v,cfg,kern)
    coeffs,triples=generate(groups);J=len(triples)
    residues=np.array([[c%p for c in coeffs] for p in primes],np.int32)
    first,second,third=triples.T
    hits=collections.defaultdict(list)
    for x in range(1,cfg.xmax+1):
        if x in (u,v):continue
        mask=np.zeros(len(coeffs),np.uint64);zero=mask.copy()
        for j,(p,tab) in enumerate(zip(primes,tables)):
            r=(x*residues[j]+1)%p
            mask|=(tab[r]<<np.uint64(j));zero|=((r==0).astype(np.uint64)<<np.uint64(j))
        survivors=np.nonzero(((mask[first]^mask[second]^mask[third]) & ~(zero[first]|zero[second]|zero[third]))==0)[0]
        for t in survivors:
            a,b,c=[coeffs[i] for i in triples[t]]
            if square((a*x+1)*(b*x+1)*(c*x+1)):hits[int(t)].append(x)
    counts=collections.Counter();records=[]
    for t,extra in hits.items():
        abc=sorted(coeffs[i] for i in triples[t]);xs=sorted([u,v,*extra])
        xs=elliptic(abc,xs,depth=cfg.depth) if len(extra)>=cfg.min_extra else xs
        counts[len(xs)]+=1
        if len(xs)>=4:
            roots=[math.isqrt(math.prod(a*x+1 for a in abc)) for x in xs]
            assert all(y*y==math.prod(a*x+1 for a in abc) for x,y in zip(xs,roots))
            rec={'a':abc,'x':xs,'y':roots};records.append(rec)
            if len(xs)>=6:print('SIX',rec,flush=True)
    row={'u':u,'v':v,'coefficients':len(coeffs),'triples':J,'positive_third_or_more':dict(counts),'records':records}
    out.write(json.dumps(row)+'\n');out.flush()
    print(u,v,len(coeffs),J,dict(counts),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k,v in [('inputs',7),('classes',48),('seed',8000),('powers',6),('cap',10**24),('xmax',500),('depth',2),('min_extra',1)]:
        p.add_argument('--'+k,type=int,default=v)
    p.add_argument('--output',required=True);cfg=p.parse_args()
    ks=kernels(cfg.seed*cfg.inputs+1);primes=list(primerange(1000,1500))[:40]
    tabs=[np.array([int(pow(j,(p-1)//2,p)==p-1) for j in range(p)],np.uint64) for p in primes]
    with Path(cfg.output).open('w') as out:
        out.write(json.dumps({'parameters':vars(cfg),'method':'prescribed-pair Pell squareclass grid, 40-prime sieve, exact square roots and signed elliptic additions'})+'\n')
        for u,v in itertools.combinations(range(1,cfg.inputs+1),2):
            search_pair(u,v,cfg,ks,primes,tabs,out)
