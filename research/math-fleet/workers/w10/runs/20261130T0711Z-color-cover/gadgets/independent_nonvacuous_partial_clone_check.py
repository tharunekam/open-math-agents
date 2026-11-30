import json,hashlib,sys
from itertools import combinations,product
from pathlib import Path
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("NONVACUOUS_PARTIAL_CLONE_COUNTEREXAMPLE.json")
raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="f98ea9c8ea0c7b25f799dbb1373b0c61c59ec4a61c1969ecea1cf6d067832744"
d=json.loads(raw)
pair=lambda a,b:tuple(sorted((a,b)))
cycle={pair(i,(i+1)%5) for i in range(5)}
E=set(cycle)
for u,v in cycle:
 E.add(pair(u+5,v));E.add(pair(v+5,u))
E.update((i,10) for i in range(5,10))
E.update({(5,11),(6,11)})
assert len(E)==22 and E=={tuple(e) for e in d["input_edges"]}
N=lambda v:{b if a==v else a for a,b in E if v in (a,b)}
S={2,7}
assert S==set(d["S"]) and all(pair(u,v) not in E for u,v in combinations(S,2))
common=set.intersection(*(N(s) for s in S))
assert common=={1,3}==set(d["common_neighbors"])
T=set(range(12))-S-set.union(*(N(s) for s in S))
assert T=={0,4,5,9,11}==set(d["T"])
path=[9,0,4,5,11]
ET={e for e in E if set(e)<=T}
assert ET=={pair(u,v) for u,v in zip(path,path[1:])}
proper=lambda c,edges:all(c[u]!=c[v] for u,v in edges)
tcols=[dict(zip(sorted(T),row)) for row in product(range(2),repeat=len(T)) if proper(dict(zip(sorted(T),row)),ET)]
assert len(tcols)==2
assert proper({int(k):v for k,v in d["T_two_coloring"].items()},ET)
R=sorted(set(range(12))-S);ER={e for e in E if set(e)<=set(R)}
proper_R=0;small_T_restrictions=0;R_witness=None
for row in product(range(3),repeat=len(R)):
 c=dict(zip(R,row))
 if proper(c,ER):
  proper_R+=1
  if R_witness is None:R_witness=c
  if len({c[t] for t in T})<=2:small_T_restrictions+=1
assert proper_R>0 and small_T_restrictions==0
EM={e for e in E if max(e)<11}
assert len(EM)==20
M_states=0;M_proper3=0
for row in product(range(3),repeat=11):
 M_states+=1
 if proper(row,EM):M_proper3+=1
assert M_states==177147 and M_proper3==0
assert len(d["input_coloring"])==12 and set(d["input_coloring"])<=set(range(4))
assert proper(d["input_coloring"],E)
baseE=E|{pair(12,s) for s in S}
indices=sorted(set(range(12))-S)
assert indices==d["clone_indices"]
families=[N(v)|({12} if all(pair(v,s) not in E for s in S) else set()) for v in indices]
assert [sorted(I) for I in families]==d["clone_neighborhoods"]
assert all(all(pair(u,v) not in baseE for u,v in combinations(I,2)) for I in families)
P=set(baseE)
for j,I in enumerate(families,start=13):
 P.update(pair(j,u) for u in I)
 P.add((j,23))
assert len(P)==76 and all(0<=u<v<24 for u,v in P)
def triangles(n,edges):
 return [list(t) for t in combinations(range(n),3) if all(pair(u,v) in edges for u,v in combinations(t,2))]
assert triangles(12,E)==[] and triangles(24,P)==[]
colors=d["output_search"]["colors"]
assert len(colors)==24 and set(colors)==set(range(4)) and proper(colors,P)
assert {e for e in P if max(e)<12}==E
required=set(range(4))-{colors[23]}
miss=[sorted(required-{colors[x] for x in I}) for I in families]
assert all(miss)
assert all(colors[j] in miss[j-13] for j in range(13,23))
assert sum(map(len,families))==42 and len(baseE)==24
report={
 "status":"independently_verified","certificate_sha256":hashlib.sha256(raw).hexdigest(),
 "ordinary_finite_check":True,"kernel_checked":False,
 "input":{"vertices":12,"edges":22,"triangle_count":0,"chromatic_number":4,"S":sorted(S),"S_independent":True,"S_size_less_than_palette":len(S)<4,"common_neighbors":sorted(common)},
 "nonextension":{"T":sorted(T),"T_induced_path":path,"proper_two_colorings_T":tcols,"R_vertices":R,"all_three_color_assignments_R_checked":3**len(R),"proper_three_colorings_R":proper_R,"proper_three_colorings_R_using_at_most_two_colors_on_T":small_T_restrictions,"proper_three_coloring_R_witness":R_witness,"strengthening":"G-S itself has proper three-colorings, but each uses all three colors on T; this independently proves non-extension for every two-coloring of T."},
 "chromatic_lower_bound":{"retained_Mycielski_vertices":11,"retained_Mycielski_edges":20,"all_three_color_assignments_checked":M_states,"proper_three_colorings":M_proper3,"input_and_output_contain_this_graph":True},
 "output":{"vertices":24,"edges":76,"triangle_count":0,"chromatic_number":4,"original_edges":24,"original_clone_edges":42,"apex_edges":10,"clone_indices":indices,"clone_neighborhoods":[sorted(I) for I in families],"all_clone_neighborhoods_independent":True,"proper_four_coloring":colors,"every_edge_coloring_verified":True,"missing_required_colors":miss,"all_edges":[list(e) for e in sorted(P)]},
 "input_not_vertex_critical":True,
 "scope":"Counterexample to this exact partial-clone transformation even with a two-colorable connected T, common neighbors for S, and three-colorable G-S. It does not refute a separate vertex-critical-input repair, any existential order bound, or R2.H2.",
 "official_checked":False,"catalog_acceptance":False,"novelty_claimed":False,"R2_H2_solved":False
}
print(json.dumps(report))
