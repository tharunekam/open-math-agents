"""Exact finite cover search for the pendant-vertex review.
The mathematical parameter is minimized over all maximal independent sets.
Any reported covering family is checked against every proper coloring.
The small final certificates are checked by exhaustive combinations.
"""
from itertools import combinations
import json,random,time,sys
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

def adjacency(n,edges):
    a=[0]*n
    for u,v in edges:a[u]|=1<<v;a[v]|=1<<u
    return a

def bipartite(a):
    c={}
    for v in range(len(a)):
        if v in c:continue
        c[v]=0;todo=[v]
        while todo:
            x=todo.pop()
            b=a[x]
            while b:
                bit=b&-b;b-=bit;y=bit.bit_length()-1
                if y not in c:c[y]=1-c[x];todo.append(y)
                elif c[y]==c[x]:return False
    return True

def trianglefree(a):
    return all(not(a[u]&a[v]) for u in range(len(a)) for v in range(u) if (a[u]>>v)&1)

def maximal_independent(a):
    n=len(a);out=[]
    def visit(chosen,allowed,excluded):
        if not allowed and not excluded:
            out.append(chosen);return
        # Bron-Kerbosch on the complement graph.
        union=allowed|excluded
        if union:
            p=max((v for v in range(n) if (union>>v)&1),key=lambda v:(allowed&~a[v]&~(1<<v)).bit_count())
            branch=allowed & (a[p]|(1<<p))
        else:branch=allowed
        while branch:
            bit=branch&-branch;branch-=bit;v=bit.bit_length()-1
            comp=~(a[v]|bit)
            visit(chosen|bit,allowed&comp,excluded&comp)
            allowed-=bit;excluded|=bit
    visit(0,(1<<n)-1,0)
    return sorted(out)

def colorings(a,k=3):
    n=len(a);order=sorted(range(n),key=lambda v:-a[v].bit_count());cs=[-1]*n
    def visit(i,used):
        if i==n:
            yield tuple(cs);return
        v=order[i]
        forbidden={cs[u] for u in range(n) if ((a[v]>>u)&1) and cs[u]>=0}
        for c in range(min(k,used+1)):
            if c in forbidden:continue
            cs[v]=c
            yield from visit(i+1,max(used,c+1))
        cs[v]=-1
    yield from visit(0,0)

def constraints(a,k=3):
    sets=maximal_independent(a);req={};count=0
    for c in colorings(a,k):
        if len(set(c))!=k:return None
        count+=1
        seen=[]
        for s in sets:
            bits=0
            for v in range(len(a)):
                if (s>>v)&1:bits|=1<<c[v]
            seen.append(bits)
        for apex in range(k):
            need=((1<<k)-1)^(1<<apex)
            eligible=sum(1<<i for i,colors in enumerate(seen) if (colors&need)==need)
            if not eligible:raise RuntimeError("nonempty cover criterion violated")
            req.setdefault(eligible,(c,apex))
    if not count:return None
    ordered=sorted(req,key=lambda r:(r.bit_count(),r))
    reduced=[]
    for r in ordered:
        if not any((s&r)==s for s in reduced):reduced.append(r)
    return sets,reduced,req,count

def solve(a,k=3,exhaustive=False):
    data=constraints(a,k)
    if data is None:return None
    sets,req,witnesses,count=data;m=len(sets)
    forced=0
    for r in req:
        if r.bit_count()==1:forced|=r
    rem=[r for r in req if not r&forced]
    if not rem:
        chosen=forced
    else:
        used=0
        for r in rem:used|=r
        inds=[i for i in range(m) if (used>>i)&1]
        A=np.array([[float((r>>i)&1) for i in inds] for r in rem])
        result=milp(c=np.ones(len(inds)),integrality=np.ones(len(inds)),bounds=Bounds(0,1),constraints=LinearConstraint(A,np.ones(len(rem)),np.full(len(rem),np.inf)),options={"time_limit":15})
        if not result.success:raise RuntimeError(str(result))
        chosen=forced|sum(1<<i for i,x in zip(inds,result.x) if x>0.5)
    assert all(r&chosen for r in req)
    optimum=chosen.bit_count()
    if exhaustive:
        for smaller in combinations(range(m),max(0,optimum-1)):
            b=sum(1<<i for i in smaller)
            assert not all(r&b for r in req),"MILP minimum disagrees with exhaustive check"
    return {"tau":optimum,"family":[[v for v in range(len(a)) if (sets[i]>>v)&1] for i in range(m) if (chosen>>i)&1],"mis_count":m,"requirements":len(req),"colorings":count,"forced_count":forced.bit_count(),"forced_witnesses":[{"set":[v for v in range(len(a)) if (sets[i]>>v)&1],"coloring":witnesses[1<<i][0],"apex":witnesses[1<<i][1]} for i in range(m) if ((forced>>i)&1)]}

def leaf(a,v):
    return [x|((1<<len(a)) if i==v else 0) for i,x in enumerate(a)]+[1<<v]

def edges_of(a):
    return [(u,v) for u in range(len(a)) for v in range(u) if (a[u]>>v)&1]

if __name__=="__main__":
    C5=adjacency(5,[(i,(i+1)%5) for i in range(5)])
    for name,a in [("C5",C5),("C5+one_leaf",leaf(C5,2)),("C5+adjacent_host_leaves",leaf(leaf(C5,2),3))]:
        print(json.dumps({"name":name,"edges":edges_of(a),**solve(a,exhaustive=True)}),flush=True)

