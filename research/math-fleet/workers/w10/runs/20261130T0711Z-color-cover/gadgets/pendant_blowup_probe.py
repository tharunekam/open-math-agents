"""Focused exact cover tests for a pendant added to an independent C5 blowup.

The search enumerates all proper colorings and maximal independent sets.
It is an ordinary finite computation, not Lean evidence.
"""
from functools import lru_cache
from itertools import product
import json

def c5_blowup(sizes):
    fibres=[]
    rows=[]
    for size in sizes:
        fibres.append(list(range(len(rows), len(rows)+size)))
        rows.extend(set() for _ in range(size))
    for i in range(5):
        for u in fibres[i]:
            for v in fibres[(i+1)%5]:
                rows[u].add(v)
                rows[v].add(u)
    return rows, fibres

def maximal_sets(rows):
    n=len(rows)
    adj=[sum(1<<v for v in row) for row in rows]
    out=[]
    for mask in range(1,1<<n):
        blocked=0
        independent=True
        for v in range(n):
            if mask>>v&1:
                if adj[v]&mask:
                    independent=False
                    break
                blocked|=adj[v]
        if independent and (blocked|mask)==(1<<n)-1:
            out.append(tuple(v for v in range(n) if mask>>v&1))
    return out

def canonical_colorings(rows,k):
    colors=[]
    def rec(used):
        u=len(colors)
        if u==len(rows):
            if used==k:
                yield tuple(colors)
            return
        for c in range(min(k,used+1)):
            if not any(v<u and colors[v]==c for v in rows[u]):
                colors.append(c)
                yield from rec(max(used,c+1))
                colors.pop()
    return rec(0)

def exact_cover(rows,k):
    sets=maximal_sets(rows)
    constraints=set()
    count=0
    for colors in canonical_colorings(rows,k):
        count+=1
        palettes=[sum(1<<c for c in {colors[v] for v in s}) for s in sets]
        for apex in range(k):
            need=((1<<k)-1)^(1<<apex)
            eligible=sum(1<<j for j,p in enumerate(palettes) if p&need==need)
            assert eligible
            constraints.add(eligible)
    constraints=tuple(sorted(m for m in constraints if not any(q!=m and q&m==q for q in constraints)))
    @lru_cache(None)
    def solve(todo):
        if not todo:
            return ()
        smallest=min(todo,key=int.bit_count)
        result=None
        for j in range(smallest.bit_length()):
            if smallest>>j&1:
                tail=solve(tuple(m for m in todo if not m>>j&1))
                candidate=(j,)+tail
                if result is None or len(candidate)<len(result):
                    result=candidate
        return result
    selected=solve(constraints)
    return {"tau":len(selected),"family":[sets[j] for j in selected],"colorings":count,
            "maximal_sets":len(sets),"constraints":len(constraints)}

if __name__=="__main__":
    outcomes=[]
    for sizes in product(range(1,5),repeat=5):
        if sum(sizes)>9:
            continue
        rows,fibres=c5_blowup(sizes)
        # Cyclic symmetry permits taking the distinguished host in fibre zero.
        host=fibres[0][0]
        added=[row.copy() for row in rows]+[{host}]
        added[host].add(len(rows))
        value=exact_cover(added,3)
        entry={"sizes":sizes,"host":host,"base_order":len(rows),"base_tau":5,**value}
        outcomes.append(entry)
        if value["tau"]<4:
            print("COUNTEREXAMPLE",json.dumps(entry),flush=True)
            break
    print(json.dumps({"tested":len(outcomes),"minimum_tau":min(o["tau"] for o in outcomes),
                      "outcomes":outcomes},indent=2))

