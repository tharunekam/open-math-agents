"""Finite exact checks of the Ore cut criterion and Hall gadget.
No external dependencies. Not a proof of the asymptotic packing theorem.
"""
from itertools import permutations
from random import Random
from collections import deque


def cut_masks(n):
    for s in range(1, 1 << n):
        for t in range(1, 1 << n):
            surplus = s.bit_count() + t.bit_count() - n
            if surplus > 0:
                bits = sum(t << (i*n) for i in range(n) if (s >> i) & 1)
                yield bits, surplus


def factor_degree_table(n):
    # Independent exhaustive oracle: enumerate every regular spanning graph,
    # then propagate its degree to all supergraphs via subset dynamic programming.
    size = 1 << (n*n)
    row = [( (1<<n)-1) << (i*n) for i in range(n)]
    col = [sum(1 << (i*n+j) for i in range(n)) for j in range(n)]
    out = [0]*size
    for b in range(size):
        r = (b & row[0]).bit_count()
        if all((b & z).bit_count() == r for z in row[1:]+col):
            out[b] = r
    for i in range(n*n):
        bit = 1 << i
        for b in range(size):
            if b & bit:
                out[b] = max(out[b],out[b^bit])
    return out


def perfect_match(adj, nright):
    match = [-1]*nright
    def visit(x,seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if match[y] < 0 or visit(match[y],seen):
                match[y]=x
                return True
        return False
    for x in range(len(adj)):
        if not visit(x,set()): return None
    ret=[-1]*len(adj)
    for y,x in enumerate(match):
        if x>=0: ret[x]=y
    return ret


def factor_gadget(n,edges,r):
    # Left: X slots plus a private copy of each edge.
    # Right: Y slots plus a private copy of each edge.
    edges=sorted(edges)
    z=n*r
    rows=[[] for _ in range(z+len(edges))]
    for i,(x,y) in enumerate(edges):
        for j in range(r): rows[x*r+j].append(z+i)
        rows[z+i]=[z+i]+list(range(y*r,(y+1)*r))
    f=perfect_match(rows,len(rows))
    if f is None: return None
    chosen={edges[f[x]-z] for x in range(z)}
    assert len(chosen)==z
    assert all(sum(x==i for x,y in chosen)==r for i in range(n))
    assert all(sum(y==i for x,y in chosen)==r for i in range(n))
    assert chosen <= set(edges)
    for i in range(len(edges)):
        assert ((edges[i] in chosen)==(f[z+i]!=z+i))
    return chosen


def decompose(n,edges,r):
    rem=set(edges); parts=[]
    for _ in range(r):
        f=perfect_match([[y for y in range(n) if (x,y) in rem] for x in range(n)],n)
        assert f is not None
        part=set(enumerate(f)); assert len(part)==n and part<=rem
        parts.append(part);rem-=part
    assert not rem
    return parts


def main():
    rng=Random(743)
    graphs=criteria=gadgets=decomps=0
    for n in range(1,5):
        oracle=factor_degree_table(n)
        cuts=list(cut_masks(n))
        for b,truth in enumerate(oracle):
            got=min((b&mask).bit_count()//d for mask,d in cuts)
            assert got==truth,(n,b,got,truth)
            graphs+=1;criteria+=n+1 # comparison of maximal degree tests all r=0..n
            if n<=3 or rng.randrange(64)==0:
                E={(i,j) for i in range(n) for j in range(n) if b>>(i*n+j)&1}
                for r in range(n+1):
                    F=factor_gadget(n,E,r)
                    assert (F is not None)==(r<=truth)
                    gadgets+=1
                    if F is not None:
                        parts=decompose(n,F,r)
                        assert len(parts)==r
                        decomps+=1
    # Numerical cut lemma: arbitrary integer n,r,h,s,t, with hypotheses encoded
    # as lower bounds; test every size pair in the selected parameter range.
    arithmetic=0
    for n in range(1,25):
        for r in range(n+1):
            for h in range(n-r+1):
                for s in range(n+1):
                    for t in range(n+1):
                        e=max(0,s*(r+h-(n-t)),t*(r+h-(n-s)))
                        if s>h and t>h: e=max(e,(r*s*t+n-1)//n)
                        assert e>=r*(s+t-n)
                        arithmetic+=1
    print(f'graphs={graphs}; cut criterion comparisons={criteria}; gadget decisions={gadgets}; valid decompositions={decomps}; size arithmetic checks={arithmetic}')


if __name__=='__main__': main()
