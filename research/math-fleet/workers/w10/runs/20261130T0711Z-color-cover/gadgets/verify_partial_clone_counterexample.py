"""Check the explicit C9 partial-clone counterexample with exact finite data."""
from itertools import combinations
from pathlib import Path
import json

data=json.loads(Path(__file__).with_name("partial_clone_counterexample.json").read_text())
n=data["base_cycle_order"]
k=data["palette"]
S=set(data["removed_clone_vertices"])
G=[{(v-1)%n,(v+1)%n} for v in range(n)]
assert n==9 and k==3 and len(S)==2 and len(S)<k
assert all(v not in G[u] for u,v in combinations(S,2))
T=set(range(n))-S-set().union(*(G[v] for v in S))
assert T==set(data["nonneighbors_outside_removed_set"])
u,v=data["premise_non_one_colorable_edge"]
assert u in T and v in T and v in G[u]
# This edge certifies that T has no (k-2)=1-coloring.
assert k-2==1

new=data["new_original"]
assert new==n
base=[row.copy() for row in G]+[S.copy()]
for s in S:base[s].add(new)
indices=sorted(set(range(n))-S)
assert indices==data["clone_original_indices"]
families=[G[v]|({new} if v in T else set()) for v in indices]
assert [sorted(s) for s in families]==data["clone_neighborhoods"]
for I in families:
    assert all(v not in base[u] for u,v in combinations(I,2))

H=[row.copy() for row in base]
for I in families:
    clone=len(H)
    H.append(I.copy())
    for x in I:H[x].add(clone)
apex=len(H)
assert apex==data["apex"]
H.append(set(range(n+1,apex)))
for clone in range(n+1,apex):H[clone].add(apex)
assert len(H)==2*n+2-len(S)==18
assert all(u not in row for u,row in enumerate(H))
assert all(u in H[v] for u,row in enumerate(H) for v in row)
triangles=[t for t in combinations(range(len(H)),3)
           if all(v in H[u] for u,v in combinations(t,2))]
assert not triangles

colors=data["colors"]
assert len(colors)==len(H) and set(colors)==set(range(k))
assert all(colors[u]!=colors[v] for u,row in enumerate(H) for v in row)
# The retained odd cycle forces at least3 colors; the exhibited coloring gives at most3.
assert n%2==1
assert all((v+1)%n in H[v] for v in range(n))
a=colors[apex]
for I,missing in zip(families,data["missing_required_colors"]):
    assert missing!=a and all(colors[x]!=missing for x in I)

recolored=colors[:n]
for original,clone in zip(indices,data["clone_vertices"]):
    if original in T:
        recolored[original]=colors[clone]
for u,v in data["failed_recoloring_edges"]:
    assert u in T and v in T and v in G[u]
    assert recolored[u]==recolored[v]

print(json.dumps({
    "status":"passed",
    "ordinary_finite_check":True,
    "input_chromatic_number":3,
    "base_with_new_original_chromatic_number":3,
    "output_chromatic_number":3,
    "output_vertices":len(H),
    "output_edges":sum(map(len,H))//2,
    "triangles":len(triangles),
    "construction_claimed_chromatic_number":4,
    "hypothesis_non_one_colorable_edge":data["premise_non_one_colorable_edge"],
    "all_clone_neighborhoods_independent":True,
    "explicit_proper_coloring":colors,
    "failed_recoloring_edges":data["failed_recoloring_edges"],
    "scope":data["scope"],
},indent=2))

