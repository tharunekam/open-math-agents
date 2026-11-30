"""Verify complete nonedge-identification exclusion from literal 3-paths."""
from pathlib import Path
from itertools import combinations
import json,sys

p=json.loads(Path(sys.argv[1]).read_text())
data=json.loads(Path(sys.argv[2]).read_text())
n=p["extension_vertices"]
G=[set() for _ in range(n)]
for u,v in p["extension_edges"]:G[u].add(v);G[v].add(u)
expected={(u,v) for u,v in combinations(range(n),2) if v not in G[u]}
rows=data["blocked_pairs"]
assert not data["permitted_pairs"] and data["complete_exclusion"]
assert len(rows)==len(expected) and {tuple(r["pair"]) for r in rows}==expected
for r in rows:
    u,v=r["pair"];x,y=r["cross_edge"]
    assert len({u,v,x,y})==4
    assert x in G[u] and y in G[x] and v in G[y]
report={"status":"passed","ordinary_finite_check":True,
        "parent_certificate":sys.argv[1],"vertices":n,"edges":len(p["extension_edges"]),
        "nonadjacent_pairs":len(expected),"all_length_three_paths_verified":True,
        "all_nonadjacent_identifications_create_triangles":True,
        "scope":"Every graph homomorphism from this graph to a triangle-free graph is injective, by the verified path property. This is not a global chromatic-order bound."}
Path(sys.argv[3]).write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
