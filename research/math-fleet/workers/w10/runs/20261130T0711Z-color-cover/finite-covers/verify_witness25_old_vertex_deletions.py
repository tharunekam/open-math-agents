"""Check every displayed four-coloring after an old original is removed."""
from pathlib import Path
import json

root=Path(__file__).parent
parent=json.loads((root/"witness25_cover_optimum_certificate.json").read_text())
data=json.loads((root/"witness25_old_vertex_deletion_four_colorings.json").read_text())
assert sorted(r["removed_old_vertex"] for r in data["rows"])==list(range(22))
for r in data["rows"]:
    removed=r["removed_old_vertex"]
    remaining=[v for v in range(25) if v!=removed]
    assert r["remaining_labels"]==remaining
    colors=r["oracle"]["colors"]
    assert len(colors)==24 and all(c in range(4) for c in colors)
    inv={v:i for i,v in enumerate(remaining)}
    assert all(colors[inv[u]]!=colors[inv[v]] for u,v in parent["base_edges"]
               if u!=removed and v!=removed)
report={"status":"passed","ordinary_finite_check":True,
        "old_vertices_checked":22,"remaining_base_vertices":24,
        "all_old_vertex_deletions_four_colorable":True,
        "scope":"No old-original deletion of this particular base retains chromatic number5. Any independent-clone/apex extension of one of these bases is at most5-colorable."}
(root/"witness25_old_vertex_deletions_verified.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
