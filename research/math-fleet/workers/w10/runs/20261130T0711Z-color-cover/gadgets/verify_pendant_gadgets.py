"""Independent finite certificates for the C5 pendant-gadget calculations.

This is ordinary exact computation. It does not constitute Lean verification.
"""
from itertools import combinations
from pendant_blowup_probe import c5_blowup, maximal_sets, canonical_colorings, exact_cover
import json

def extension(rows, family):
    n=len(rows); r=len(family); apex=n+r
    out=[row.copy() for row in rows]+[set(s) for s in family]+[set(range(n,n+r))]
    for j,s in enumerate(family,n):
        for x in s: out[x].add(j)
        out[j].add(apex)
    return out

def mycielski(rows):
    return extension(rows, [tuple(sorted(s)) for s in rows])

def check_iso(source,target,mapping):
    assert sorted(mapping)==list(range(len(target)))
    assert len(source)==len(target)
    assert all((v in source[u]) == (mapping[v] in target[mapping[u]])
               for u in range(len(source)) for v in range(len(source)))

def verify_cover(rows,family,k):
    assert all(not (rows[u]&set(s)) for s in family for u in s)
    count=0
    for coloring in canonical_colorings(rows,k):
        count+=1
        for apex in range(k):
            need=set(range(k))-{apex}
            assert any(need <= {coloring[v] for v in s} for s in family)
    return count

def forcing_certificate(rows, triples, k):
    sets=maximal_sets(rows)
    for coloring, apex, unique in triples:
        assert set(coloring)<=set(range(k))
        assert all(coloring[u]!=coloring[v] for u in range(len(rows)) for v in rows[u])
        need=set(range(k))-{apex}
        eligible=[s for s in sets if need<={coloring[v] for v in s}]
        assert eligible==[tuple(unique)]
    assert len({tuple(t[2]) for t in triples})==len(triples)

cycle,_=c5_blowup((1,1,1,1,1))
M=mycielski(cycle)
cycle_forcing=[]
for i in range(5):
    c=[None]*5
    for d,value in enumerate((2,0,1,0,1)): c[(i+d)%5]=value
    cycle_forcing.append((tuple(c),0,tuple(sorted((i,(i+2)%5)))))
forcing_certificate(cycle,cycle_forcing,3)

one=[r.copy() for r in cycle]+[{0}]
one[0].add(5)
one_family=((0,2),(0,3),(1,3,5),(2,4,5))
one_forcing=[
    ((0,1,0,1,2,1),1,(2,4,5)),
    ((0,1,0,1,2,2),2,(0,3)),
    ((0,1,0,2,1,1),0,(1,3,5)),
    ((0,1,2,0,1,1),1,(0,2)),
]
forcing_certificate(one,one_forcing,3)
one_count=verify_cover(one,one_family,3)
check_iso(extension(one,one_family),M,(10,7,3,2,8,5,9,6,1,4,0))

two=[r.copy() for r in cycle]+[{2},{3}]
two[2].add(5); two[3].add(6)
two_family=((0,2,6),(0,3,5),(1,4,5,6))
two_count=verify_cover(two,two_family,3)
check_iso(extension(two,two_family),M,(0,6,2,3,9,8,7,1,4,10,5))

# Every old cycle vertex can remain the unique holder of color 2.
for v in range(5):
    c=[None]*7
    c[v]=2
    for d in range(1,5): c[(v+d)%5]=(d-1)%2
    c[5]=int(c[2]==0)
    c[6]=int(c[3]==0)
    assert {x for x,col in enumerate(c) if col==2}=={v}
    assert all(c[u]!=c[w] for u,row in enumerate(two) for w in row)

values=[exact_cover(g,3) for g in (cycle,one,two)]
assert [v["tau"] for v in values]==[5,4,3]
print(json.dumps({
    "status":"passed",
    "scope":"ordinary finite computation; no Lean claim",
    "orders":[5,6,7],
    "cover_minima":[v["tau"] for v in values],
    "total_base_plus_cover":[len(g)+v["tau"] for g,v in zip((cycle,one,two),values)],
    "canonical_colorings":[v["colorings"] for v in values],
    "maximal_independent_sets":[v["maximal_sets"] for v in values],
    "pendant_forcing_rows":one_forcing,
    "one_leaf_family":one_family,
    "two_leaf_family":two_family,
    "both_extension_isomorphisms_to_Mycielski_C5":True,
},indent=2))

