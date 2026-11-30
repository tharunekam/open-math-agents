"""Independent exact audit of the F23 cover optimum and fixed-base gain.

Independent subsets are generated iteratively, not by the certificate
author's recursion.  Every subset is tested against every lower-bound
requirement.  A separate C++ domain-propagation solver rejects the
four/five-colorings needed below; it has no resource cutoff and does
not identify unused color names during branching.
"""

from pathlib import Path
from itertools import combinations
import hashlib
import json
import subprocess
import time

root = Path(__file__).parent


def identity(name):
    raw = (root / name).read_bytes()
    return {"filename": name, "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def adjacency(n, edges):
    assert len(edges) == len({tuple(e) for e in edges})
    adj = [0] * n
    for v, w in edges:
        assert 0 <= v < w < n
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    assert all(not (adj[v] & adj[w]) for v, w in edges)
    return adj


def check_coloring(n, edges, colors, k):
    assert len(colors) == n and all(type(c) is int and 0 <= c < k for c in colors)
    assert all(colors[v] != colors[w] for v, w in edges)


def independent_subsets(adj):
    # After processing v, this list contains exactly the independent
    # subsets of vertices 0,...,v, each once, by whether they contain v.
    result = [0]
    for v, neighbors in enumerate(adj):
        result += [I | (1 << v) for I in result if not (I & neighbors)]
    assert len(result) == len(set(result))
    return result


def audit_lower(n, edges, certificate, expected):
    adj = adjacency(n, edges)
    independent = independent_subsets(adj)
    full = (1 << n) - 1
    maximal = sorted(I for I in independent
                     if all((I >> v & 1) or (I & adj[v]) for v in range(n)))
    literal_maximal = [[v for v in range(n) if I >> v & 1] for I in maximal]
    assert literal_maximal == certificate["maximal_independent_sets"]
    rows = certificate["lower_bound_requirements"]
    assert len(rows) == expected
    needs = []
    used = set()
    for row in rows:
        colors, apex = row["coloring"], row["apex"]
        check_coloring(n, edges, colors, 5)
        assert type(apex) is int and 0 <= apex < 5
        classes = [sum(1 << v for v in range(n) if colors[v] == b)
                   for b in range(5) if b != apex]
        needs.append(classes)
        support = [i for i, I in enumerate(maximal) if all(I & C for C in classes)]
        assert support and support == row["eligible_set_indices"]
        assert used.isdisjoint(support)
        used.update(support)
    max_requirements_per_independent_set = 0
    for I in independent:
        count = sum(all(I & C for C in classes) for classes in needs)
        max_requirements_per_independent_set = max(max_requirements_per_independent_set, count)
        assert count <= 1
    return {"vertices": n, "edges": len(edges), "triangle_free": True,
            "independent_subsets": len(independent), "maximal_independent_sets": len(maximal),
            "proper_requirement_rows": len(rows), "supports_pairwise_disjoint": True,
            "all_independent_subsets_checked_directly": True,
            "maximum_requirements_met_by_one_independent_set": max_requirements_per_independent_set,
            "cover_lower_bound": expected}, adj


source = json.loads((root / "repository_witness_22.json").read_text())
c22 = json.loads((root / "witness22_cover_optimum_certificate.json").read_text())
c23 = json.loads((root / "witness23_cover_optimum_certificate.json").read_text())
source_id = identity("repository_witness_22.json")
assert source_id["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert source_id["sha256"] == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
assert source["vertices"] == 22 and c22["vertices"] == 22
assert c22["edges"] == source["edges"]
assert c23["added_vertex"] == 22 and c23["added_neighbors"] == [16, 17]
assert c23["base_vertices"] == 23 and c23["palette"] == 5
assert sorted(c23["base_edges"]) == sorted(source["edges"] + [[16, 22], [17, 22]])
for certificate in [c22, c23]:
    assert certificate["source"]["git_blob"] == source_id["git_blob"]
    assert certificate["source"]["sha256"] == source_id["sha256"]
    assert certificate["source"]["repository"] == "tharunekam/open-math-agents"
    assert certificate["source"]["commit"] == "d8effeb0081765561a56872267dbde2c8e870aee"

r22, adj22 = audit_lower(22, source["edges"], c22, 22)
r23, adj23 = audit_lower(23, c23["base_edges"], c23, 20)
assert r22["independent_subsets"] == 2995 and r22["maximal_independent_sets"] == 81
assert r23["independent_subsets"] == 4953 and r23["maximal_independent_sets"] == 87
check_coloring(22, source["edges"], source["five_coloring"], 5)
check_coloring(23, c23["base_edges"], c23["base_five_coloring"], 5)
assert c23["base_five_coloring"] == source["five_coloring"] + [0]
assert c22["upper_bound_family"] == [[v for v in range(22) if adj22[x] >> v & 1]
                                    for x in range(22)]

S = {16, 17}
assert not (adj22[16] >> 17 & 1)
T = {v for v in range(22) if v not in S and not any(adj22[s] >> v & 1 for s in S)}
assert T == {0, 2, 5, 7, 10, 12, 13, 14, 15, 18, 19, 20}
indices = sorted(set(range(22)) - S)
family = [[v for v in range(22) if adj22[x] >> v & 1] + ([22] if x in T else [])
          for x in indices]
assert family == c23["upper_bound_family"]
assert all(not (sum(1 << v for v in I) & adj23[x]) for I in family for x in I)
extension_edges = {tuple(e) for e in c23["base_edges"]}
for clone, I in enumerate(family, 23):
    extension_edges.update((v, clone) for v in I)
extension_edges.update((clone, 43) for clone in range(23, 43))
literal_extension_edges = [list(e) for e in sorted(extension_edges)]
assert literal_extension_edges == c23["extension_edges"]
assert c23["extension_vertices"] == 44 and len(extension_edges) == 232
adjacency(44, literal_extension_edges)
check_coloring(44, literal_extension_edges, c23["base_five_coloring"] + [5] * 20 + [0], 6)

data_dir = root / "review-data"
data_dir.mkdir(exist_ok=True)
cases = [
    ("witness22_four_colors.graph", 22, source["edges"], 4, 21),
    ("witness23_extension_five_colors.graph", 44, literal_extension_edges, 5, 43),
]
for name, n, edges, k, fixed in cases:
    lines = [f"{n} {len(edges)} {k} {fixed}"] + [f"{v} {w}" for v, w in edges]
    (data_dir / name).write_text("\n".join(lines) + "\n")

binary = root / "witness23_independent_coloring"
subprocess.run(["g++", "-O3", "-std=c++17", str(root / "witness23_independent_coloring.cpp"),
                "-o", str(binary)], check=True)
search_reports = []
for name, n, edges, k, fixed in cases:
    start = time.monotonic()
    completed = subprocess.run([str(binary), str(data_dir / name)],
                               check=True, capture_output=True, text=True)
    report = json.loads(completed.stdout)
    report["elapsed_seconds"] = time.monotonic() - start
    assert report["vertices"] == n and report["edges"] == len(edges)
    assert report["palette"] == k and report["fixed_vertex"] == fixed
    assert report["colorable"] is False and report["complete"] is True
    assert report["resource_cutoff"] is False
    search_reports.append(report)
    print(json.dumps(report), flush=True)

record = {
    "status": "independently_verified_exact_finite_cover_gain",
    "files": [identity(name) for name in [
        "repository_witness_22.json", "witness22_cover_optimum_certificate.json",
        "WITNESS23_EXACT_COVER_GAIN.md", "witness23_cover_optimum_certificate.json",
        "verify_witness23_cover_optimum.py", "verify_witness23_independent_review.py",
        "witness23_independent_coloring.cpp"]],
    "baseline22": r22,
    "modified23": r23,
    "independent_searches": search_reports,
    "search_completeness_argument": [
        "One specified vertex is fixed to color zero; any coloring can be permuted to satisfy this.",
        "Singleton domains are forced. Removing that color from adjacent unassigned vertices preserves exactly all compatible extensions; an empty domain proves that branch impossible.",
        "At every branching vertex, every remaining named color is tried. There is no unused-color symmetry pruning, solver import, numerical optimization, node cutoff, or time cutoff.",
        "Each recursive branch assigns at least one previously unassigned vertex. Every branch is finite, and the search returned false only after every branch failed."
    ],
    "baseline_exact_chromatic_number": 5,
    "modified_exact_chromatic_number": 5,
    "baseline_exact_tau": 22,
    "modified_exact_tau": 20,
    "baseline_tau_upper_reason": "Every old vertex neighborhood is independent and forms the full-neighborhood cover by the accepted general theorem for exact chi=5.",
    "modified_tau_upper_reason": "The literal twenty-set extension is not five-colorable by the independent complete search, so the accepted exact color-cover criterion makes this actual family a cover.",
    "modified_tau_lower_reason": "Every one of the4953 independent subsets satisfies at most one of the20 actual proper-coloring/apex requirements; a cover must satisfy all20.",
    "extension_vertices": 44,
    "extension_edges": 232,
    "extension_triangle_free": True,
    "extension_exact_chromatic_number": 6,
    "minimum_extension_order_over_baseline22": 45,
    "minimum_extension_order_over_modified23": 44,
    "base_vertices_added": 1,
    "cover_members_saved": 2,
    "total_vertices_saved": 1,
    "ordinary_finite_verification_only": True,
    "specific_instance_lean_verified": False,
    "global_minimum_order_claimed": False,
    "novelty_claimed": False,
    "R2_H2_solved": False,
    "scope": "Exact fixed-base minima and the specified base-change gain. No lower bound for arbitrary six-chromatic graphs or asymptotic conclusion."
}
out = root / "WITNESS23_INDEPENDENT_REVIEW.json"
out.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(identity(out.name)), flush=True)
