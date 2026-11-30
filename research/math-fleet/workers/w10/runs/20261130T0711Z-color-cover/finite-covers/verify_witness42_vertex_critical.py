"""Verify vertex-criticality using only the stored deletion colorings."""
from pathlib import Path
import json

root=Path(__file__).parent
parent=json.loads((root/"witness25_cover_optimum_certificate.json").read_text())
rows=json.loads((root/"witness42_vertex_deletion_probe.json").read_text())["rows"]
n=parent["extension_vertices"]
assert n==42 and sorted(r["removed_vertex"] for r in rows)==list(range(n))
for r in rows:
    removed=r["removed_vertex"]
    remaining=[v for v in range(n) if v!=removed]
    assert r["remaining_labels"]==remaining and r["oracle"]["status"]=="colorable"
    colors=r["oracle"]["colors"]
    assert len(colors)==41 and all(c in range(5) for c in colors)
    inverse={v:i for i,v in enumerate(remaining)}
    assert all(colors[inverse[u]]!=colors[inverse[v]] for u,v in parent["extension_edges"]
               if u!=removed and v!=removed)
report={"status":"passed","ordinary_finite_check":True,"vertices":42,
        "all_42_vertex_deletions_five_colorable":True,
        "parent_chromatic_number":6,
        "vertex_critical":True,
        "scope":"Together with the independently verified parent six-chromatic certificate, the42-vertex graph is vertex-critical. This is not a global graph-order minimum."}
(root/"witness42_vertex_critical_verified.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
