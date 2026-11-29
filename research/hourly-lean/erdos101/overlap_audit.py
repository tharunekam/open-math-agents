"""Exact test of the same-coordinate overlap bound for the R2.H1 relation.
No floating point arithmetic. Not a proof or Lean verification.
"""
from itertools import combinations, product
from collections import defaultdict
from math import gcd


def line(a,b):
    assert a != b
    A=b[1]-a[1]; B=a[0]-b[0]; C=-(A*a[0]+B*a[1])
    g=gcd(gcd(abs(A),abs(B)),abs(C)); A,B,C=A//g,B//g,C//g
    if A<0 or A==0 and B<0: A,B,C=-A,-B,-C
    return A,B,C


def audit(S):
    S=tuple(sorted(S)); n=len(S)
    lines=defaultdict(set)
    for a,b in combinations(S,2): lines[line(a,b)].update((a,b))
    assert max(map(len,lines.values()),default=0)<=4
    rich={L for L,ps in lines.items() if len(ps)==4}
    pencils={a:sum(a in lines[L] for L in rich) for a in S}
    # Build Q(u,v) using z as center, two distinct lines, and u/v endpoints.
    Q=defaultdict(set)
    for z in S:
        triples=[]
        for a in S:
            if a==z: continue
            L=line(a,z)
            for x in lines[L]-{a,z}: triples.append((a,x,L))
        for (a,x,L),(b,y,K) in product(triples,repeat=2):
            if L!=K: Q[a,b].add((x,y))
    # Direct check of Q on the same-coordinate comparisons, including zero pairs.
    tested=largest=largest_bound=0
    for a in S:
        for b,c in combinations(S,2):
            common=Q[a,b]&Q[a,c]
            bound=6*pencils[a]+4*(line(b,c) in rich)
            assert len(common)<=bound,(a,b,c,len(common),bound)
            # Every common neighbor has unique witness for each v; explicitly check.
            for x,y in common:
                Z=(lines[line(a,x)]&lines[line(b,y)])-{a,x,b,y}
                W=(lines[line(a,x)]&lines[line(c,y)])-{a,x,c,y}
                assert len(Z)==len(W)==1
                z=next(iter(Z)); w=next(iter(W))
                if z==w: assert line(b,c) in rich
                else: assert line(a,x) in rich
            tested+=1; largest=max(largest,len(common)); largest_bound=max(largest_bound,bound)
    return n,len(rich),tested,largest,largest_bound

if __name__=='__main__':
    configs=[{(i,j) for i in range(4) for j in range(4)},
             {(i,j) for i in range(3) for j in range(3)},
             {(i,i**4-10*i*i) for i in range(-5,6)},
             {(i,j) for i in range(4) for j in range(4) if (i+j)%3!=0}]
    for S in configs:
        print('n, 4-rich lines, comparisons, max overlap, max bound:',audit(S))
