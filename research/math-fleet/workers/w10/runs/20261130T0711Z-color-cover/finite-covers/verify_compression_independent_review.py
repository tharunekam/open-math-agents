"""Independent literal compression/deletion certificate audit.

The parent graphs are hash-bound to completed independent exact-six reviews.
This checker imports no discovery or coloring-search code and reruns no
non-five-colorability search. It checks complete literal nonedge/path lists
and every surviving edge of every supplied deletion coloring.
"""

from pathlib import Path
from itertools import combinations
import hashlib
import json

root = Path(__file__).parent


def identity(name):
    raw = (root / name).read_bytes()
    return {"filename": name, "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def graph(n, edge_rows):
    assert type(n) is int and n >= 0
    edges = set()
    adjacency = [set() for _ in range(n)]
    for edge in edge_rows:
        assert len(edge) == 2
        u, v = edge
        assert type(u) is int and type(v) is int and 0 <= u < v < n
        assert (u, v) not in edges
        edges.add((u, v))
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert all(adjacency[u].isdisjoint(adjacency[v]) for u, v in edges)
    return edges, adjacency


specifications = [
    ("primary", "witness25_cover_optimum_certificate.json", "WITNESS25_INDEPENDENT_REVIEW.json",
     "dec985321432a3327428e64dbe696a50513dddf647641c5e4146eb60e8c8afc9", 225, 636,
     "witness42_primary_identification_probe.json",
     "5d81cafa375187c2f4c3cb8b6d64766d8c40505348a649c4d25b444ca8b8de36"),
    ("alternative", "witness26_13_19_optimum_certificate.json", "WITNESS26_13_19_INDEPENDENT_REVIEW.json",
     "e2ded703f22c10b991e04436e57f035951bc83ba54f00e2bc96782ca44b28d0f", 230, 631,
     "witness42_alternative_identification_probe.json",
     "c49d1e9af4f90bdfa34de4bd16a04b952b2aeca3faa7a47da9531b1dc7ac6e1b"),
    ("weighted", "witness26_12_18_optimum_certificate.json", "WITNESS26_12_18_INDEPENDENT_REVIEW.json",
     "689e591c1e64f26d5ec13fc7d36767320b8ace9227118f16b4cc66b202a42c69", 228, 633,
     "witness42_weighted_identification_probe.json",
     "70c761973dfacb52f6b04bfd28a2ce48f9eb63b2cb213c67df78086277292661"),
]
bound = {}
parents = {}
identification_results = []
for tag, certificate_name, review_name, review_sha, edge_count, nonedge_count, probe_name, probe_sha in specifications:
    for name in [certificate_name, review_name, probe_name]:
        bound[name] = identity(name)
    assert bound[review_name]["sha256"] == review_sha
    assert bound[probe_name]["sha256"] == probe_sha
    prior = json.loads((root / review_name).read_text())
    certificate = json.loads((root / certificate_name).read_text())
    assert bound[certificate_name] in prior["files"]
    assert prior["extension_exact_chromatic_number"] == 6
    assert prior["extension_triangle_free"] is True
    assert prior["extension_vertices"] == certificate["extension_vertices"] == 42
    assert prior["extension_edges"] == edge_count
    search = prior["independent_coloring_searches"][-1]
    assert search["palette"] == 5 and search["vertices"] == 42
    assert search["edges"] == edge_count and search["colorable"] is False
    assert search["complete"] is True and search["resource_cutoff"] is False
    base_n = certificate["base_vertices"]
    base_edges, base_adj = graph(base_n, certificate["base_edges"])
    reconstructed = set(base_edges)
    family = certificate["upper_bound_family"]
    for clone, members in enumerate(family, base_n):
        assert len(members) == len(set(members))
        assert all(type(v) is int and 0 <= v < base_n for v in members)
        assert all(v not in base_adj[u] for u, v in combinations(members, 2))
        reconstructed.update((v, clone) for v in members)
    apex = base_n + len(family)
    assert apex + 1 == 42
    reconstructed.update((clone, apex) for clone in range(base_n, apex))
    assert [list(e) for e in sorted(reconstructed)] == certificate["extension_edges"]
    edges, adj = graph(42, certificate["extension_edges"])
    assert len(edges) == edge_count
    probe = json.loads((root / probe_name).read_text())
    assert Path(probe["parent_certificate"]).name == certificate_name
    assert probe["vertices"] == 42 and probe["edges"] == edge_count
    assert probe["complete_exclusion"] is True and probe["permitted_pairs"] == []
    expected = set(combinations(range(42), 2)) - edges
    assert len(expected) == nonedge_count
    observed = []
    for row in probe["blocked_pairs"]:
        assert len(row["pair"]) == len(row["cross_edge"]) == 2
        u, v = row["pair"]
        x, y = row["cross_edge"]
        assert all(type(z) is int and 0 <= z < 42 for z in (u, v, x, y))
        assert u < v and (u, v) in expected
        assert len({u, v, x, y}) == 4
        assert x in adj[u] and y in adj[x] and v in adj[y]
        # Identifying u and v leaves the three distinct vertices u,x,y,
        # with all three edges of their triangle present in the quotient.
        image = lambda z: u if z == v else z
        assert len({image(u), image(x), image(y)}) == 3
        assert {frozenset((image(a), image(b))) for a, b in [(u, x), (x, y), (y, v)]} == \
            {frozenset((u, x)), frozenset((x, y)), frozenset((y, u))}
        observed.append((u, v))
    assert len(observed) == len(set(observed)) == nonedge_count
    assert set(observed) == expected
    parents[tag] = (certificate, edges, adj)
    identification_results.append({
        "graph": tag, "parent_certificate": bound[certificate_name],
        "prior_independent_exact_six_review": bound[review_name],
        "literal_certificate": bound[probe_name], "vertices": 42,
        "edges": edge_count, "nonadjacent_pairs": nonedge_count,
        "complete_nonedge_set_equality_checked": True,
        "unique_rows": True, "simple_three_edge_paths_checked": nonedge_count,
        "individual_path_edges_checked": 3 * nonedge_count,
        "every_pair_merge_triangle_checked": True,
        "all_homomorphisms_to_triangle_free_simple_graphs_injective": True,
        "non_five_colorability_reused_from_exact_prior_review": True,
        "non_five_search_rerun": False,
    })


def audit_deletions(name, expected_sha, parent_tag, removed_key, palette, removed_vertices, base=False):
    bound[name] = identity(name)
    assert bound[name]["sha256"] == expected_sha
    certificate, extension_edges, _ = parents[parent_tag]
    parent_name = next(s[1] for s in specifications if s[0] == parent_tag)
    n = certificate["base_vertices"] if base else 42
    edges = {tuple(e) for e in certificate["base_edges"]} if base else extension_edges
    data = json.loads((root / name).read_text())
    assert Path(data["parent_certificate"]).name == parent_name
    rows = data["rows"]
    assert len(rows) == len(removed_vertices)
    assert sorted(row[removed_key] for row in rows) == removed_vertices
    if not base:
        assert data["all_vertex_deletions_colorable"] is True
        assert data["unknown_deletions"] == []
    checked_edges = 0
    for row in rows:
        removed = row[removed_key]
        assert type(removed) is int and removed in removed_vertices
        labels = [v for v in range(n) if v != removed]
        assert row["remaining_labels"] == labels
        assert row["oracle"]["status"] == "colorable"
        colors = row["oracle"]["colors"]
        assert len(colors) == len(labels)
        assert all(type(c) is int and 0 <= c < palette for c in colors)
        coloring = dict(zip(labels, colors))
        for u, v in edges:
            if removed not in (u, v):
                assert coloring[u] != coloring[v]
                checked_edges += 1
    return {"literal_certificate": bound[name], "parent_graph": parent_tag,
            "uses_base_edges": base, "parent_vertices": n,
            "deletions_checked": len(rows), "removed_vertices": removed_vertices,
            "remaining_vertices": n - 1, "palette": palette,
            "complete_removed_vertex_list_checked": True,
            "every_surviving_edge_checked": True, "edge_checks": checked_edges,
            "residual_exact_chromatic_number": palette,
            "exact_lower_reason": "The prior parent has chromatic number one higher; a residual coloring with one fewer color could be extended using a fresh color at the removed vertex, contradicting that parent bound.",
            "stored_search_status_trusted_without_color_check": False}


deletion_results = [
    audit_deletions("witness42_vertex_deletion_probe.json",
                    "56c042082f829830c483f509462dd625e88c2c753fe80cfec794284230883b99",
                    "primary", "removed_vertex", 5, list(range(42))),
    audit_deletions("witness42_weighted_vertex_deletions.json",
                    "1ba0b569ed5629b9de85a1b77c1e994bf075667aef720322265101b0683bb787",
                    "weighted", "removed_vertex", 5, list(range(42))),
    audit_deletions("witness25_old_vertex_deletion_four_colorings.json",
                    "3665cfaeed2245b0b101f2e55fe522b392dc488bcf2ff586f4da5ab35e7c7145",
                    "primary", "removed_old_vertex", 4, list(range(22)), base=True),
]
assert [r["edge_checks"] for r in deletion_results] == [9000, 9120, 1526]
proof_name = "WITNESS42_COMPRESSION_OBSTRUCTIONS.md"
bound[proof_name] = identity(proof_name)
assert bound[proof_name]["sha256"] == "6abc152f964fb0d6661fd811956c661e0f31b35edb566ec16112e838e1d30588"
checker_names = ["verify_identification_obstructions.py", "verify_witness42_vertex_critical.py",
                 "verify_vertex_deletion_colorings.py", "verify_witness25_old_vertex_deletions.py",
                 "verify_compression_independent_review.py"]
for name in checker_names:
    bound[name] = identity(name)
assert all(identity(name) == original for name, original in bound.items())
report = {
    "status": "independently_verified_complete_compression_and_deletion_certificates",
    "files": list(bound.values()), "files_unchanged_during_audit": True,
    "identification_results": identification_results,
    "total_nonadjacent_pairs_checked": sum(r["nonadjacent_pairs"] for r in identification_results),
    "deletion_results": deletion_results,
    "total_literal_deletion_colorings_checked": sum(r["deletions_checked"] for r in deletion_results),
    "general_homomorphism_argument": [
        "If distinct adjacent source vertices have equal image, the target would contain a loop.",
        "Otherwise their verified three-edge path maps to three target edges on the images of its first three vertices. Simplicity forces those three images to be distinct, so the target contains a triangle.",
        "Therefore every adjacency-preserving map from each certified source to any triangle-free simple target is injective, even when the target is infinite or other source vertices are identified simultaneously.",
        "For finite targets, injectivity gives target order at least42. Edge deletion or edge alteration need not preserve such a homomorphism and is not excluded."
    ],
    "primary_and_weighted_extensions_vertex_critical": True,
    "alternative_230_edge_vertex_criticality_claimed": False,
    "all_old_original_F25_deletions_exactly_four_chromatic": True,
    "any_clone_apex_extension_after_such_old_original_deletion_at_most_five_colorable": True,
    "old_original_route_reason": "Use the checked residual four-coloring on originals, a fresh fifth color on every clone, and any original color on the apex; every extension edge then has differently colored endpoints.",
    "discovery_code_imported": False, "coloring_solver_rerun": False,
    "ordinary_finite_verification_only": True, "specific_instances_lean_verified": False,
    "global_graph_order_minimum_claimed": False, "other_graph_modifications_excluded": False,
    "novelty_claimed": False, "R2_H2_solved": False,
}
out = "WITNESS42_COMPRESSION_INDEPENDENT_REVIEW.json"
(root / out).write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(identity(out)))
print(json.dumps({"nonadjacent_pairs": report["total_nonadjacent_pairs_checked"],
                  "deletion_colorings": report["total_literal_deletion_colorings_checked"],
                  "surviving_edge_checks": sum(r["edge_checks"] for r in deletion_results)}))
