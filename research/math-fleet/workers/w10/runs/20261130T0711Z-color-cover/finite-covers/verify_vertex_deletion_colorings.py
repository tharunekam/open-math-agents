"""Verify a complete vertex-criticality certificate of literal colorings."""
from pathlib import Path
import json,sys

p=json.loads(Path(sys.argv[1]).read_text())
data=json.loads(Path(sys.argv[2]).read_text())
n=p["extension_vertices"];rows=data["rows"]
assert len(rows)==n and sorted(r["removed_vertex"] for r in rows)==list(range(n))
for r in rows:
    v=r["removed_vertex"];remaining=[x for x in range(n) if x!=v]
    assert remaining==r["remaining_labels"] and r["oracle"]["status"]=="colorable"
    c=r["oracle"]["colors"];assert len(c)==n-1 and all(x in range(5) for x in c)
    inv={x:i for i,x in enumerate(remaining)}
    assert all(c[inv[x]]!=c[inv[y]] for x,y in p["extension_edges"] if x!=v and y!=v)
report={"status":"passed","ordinary_finite_check":True,
        "parent_certificate":sys.argv[1],"vertices":n,"edges":len(p["extension_edges"]),
        "all_vertex_deletions_five_colorable":True,
        "scope":"Together with the independently verified six-chromatic parent, these literal colorings prove vertex-criticality; no global order-minimum claim."}
Path(sys.argv[3]).write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
