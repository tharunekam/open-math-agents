"""Verify every stored failed triple/quadruple seed by its literal coloring.

This checks the specified families only, not all possible covers on those
25-vertex bases. No coloring solver is needed to verify the failures.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json

root=Path(__file__).parent
base=json.loads((root/"witness24_cover18_seed_certificate.json").read_text())
rows=json.loads((root/"witness25_third_class_seed_journal.json").read_text())
F=[set() for _ in range(24)]
for u,v in base["base_edges"]:F[u].add(v);F[v].add(u)
deleted=set().union(*map(set,base["added_neighborhoods"]))
indices=sorted(set(range(22))-deleted)
family=dict(zip(indices,map(set,base["cover_family"])))
expected={S for size in (3,4) for S in combinations(indices,size)
          if all(v not in F[u] for u,v in combinations(S,2))}
actual={tuple(r["third_class"]) for r in rows}
assert actual==expected and len(rows)==len(expected)==741
for r in rows:
    S=set(r["third_class"])
    G=[N.copy() for N in F]+[S.copy()]
    for s in S:G[s].add(24)
    Is=[I|({24} if not I&S else set()) for v,I in family.items() if v not in S]
    H=[N.copy() for N in G]
    for I in Is:
        clone=len(H);H.append(I.copy())
        for v in I:H[v].add(clone)
    apex=len(H);H.append(set(range(25,apex)))
    for clone in range(25,apex):H[clone].add(apex)
    assert len(Is)==r["cover_size"] and len(H)==r["extension_order"]
    assert r["oracle"]["status"]=="colorable"
    c=r["oracle"]["colors"]
    assert len(c)==len(H) and all(col in range(5) for col in c)
    assert all(c[u]!=c[v] for u,N in enumerate(H) for v in N)
report={"status":"passed","ordinary_finite_check":True,"candidate_families":len(rows),
        "group_sizes":dict(Counter(len(r["third_class"]) for r in rows)),
        "all_actual_five_colorings_verified":True,"resource_limits":0,
        "scope":"Every specified third-triple/quadruple seed fails. Unrestricted covers over those bases are not decided."}
(root/"witness25_third_class_failures_verified.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
