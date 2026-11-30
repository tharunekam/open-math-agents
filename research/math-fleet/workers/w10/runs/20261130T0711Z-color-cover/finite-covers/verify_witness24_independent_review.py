"""Independent finite F24 optimum audit, reusing only our pure F23 routines.

AST extraction loads the five named pure audit functions without executing
the earlier audit's top-level code or changing its frozen report.
"""

from pathlib import Path
import ast
import hashlib
import json
import subprocess
import time

root = Path(__file__).parent
library = root / "verify_witness23_independent_review.py"
parsed = ast.parse(library.read_text())
names = {"identity", "adjacency", "check_coloring", "independent_subsets", "audit_lower"}
functions = [n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name in names]
assert {n.name for n in functions} == names
exec(compile(ast.Module(body=functions, type_ignores=[]), str(library), "exec"))

c = json.loads((root / "witness24_cover_optimum_certificate.json").read_text())
source = json.loads((root / "repository_witness_22.json").read_text())
source_id = identity("repository_witness_22.json")
assert source_id["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert source_id["sha256"] == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
assert c["source"]["git_blob"] == source_id["git_blob"]
assert c["source"]["sha256"] == source_id["sha256"]
assert c["source"]["repository"] == "tharunekam/open-math-agents"
assert c["source"]["commit"] == "d8effeb0081765561a56872267dbde2c8e870aee"
assert c["base_vertices"] == 24 and c["palette"] == 5 and c["claimed_tau"] == 18
assert c["constructor"] == [{"vertex": 22, "neighbors": [16, 17]},
                            {"vertex": 23, "neighbors": [10, 11]}]
expected_edges = source["edges"] + [[16, 22], [17, 22], [10, 23], [11, 23]]
assert sorted(c["base_edges"]) == sorted(expected_edges)
lower, adj = audit_lower(24, c["base_edges"], c, 18)
assert lower["independent_subsets"] == 8962
assert lower["maximal_independent_sets"] == 92
assert len(c["base_edges"]) == 74
check_coloring(24, c["base_edges"], c["base_five_coloring"], 5)
assert c["base_five_coloring"] == source["five_coloring"] + [0, 0]

old_adj = adjacency(22, source["edges"])
classes = [{16, 17}, {10, 11}]
assert all(all(not (old_adj[v] >> w & 1) for w in S if w != v) for S in classes for v in S)
deleted = set.union(*classes)
internal_edges = [[v, w] for v, w in source["edges"] if v in deleted and w in deleted]
assert internal_edges == [[11, 16], [11, 17]]
assert c["deleted_union_independent"] is False
indices = sorted(set(range(22)) - deleted)
family = []
for v in indices:
    I = [w for w in range(22) if old_adj[v] >> w & 1]
    I += [22 + i for i, S in enumerate(classes) if all(not (old_adj[v] >> w & 1) for w in S)]
    family.append(I)
assert family == c["upper_bound_family"] and len(family) == 18
assert all(not (sum(1 << v for v in I) & adj[x]) for I in family for x in I)
edges = {tuple(e) for e in c["base_edges"]}
for clone, I in enumerate(family, 24):
    edges.update((v, clone) for v in I)
edges.update((clone, 42) for clone in range(24, 42))
edges = [list(e) for e in sorted(edges)]
assert c["extension_vertices"] == 43 and len(edges) == 226
assert edges == c["extension_edges"]
adjacency(43, edges)
check_coloring(43, edges, c["base_five_coloring"] + [5] * 18 + [0], 6)

graph_path = root / "review-data" / "witness24_extension_five_colors.graph"
graph_path.write_text("43 226 5 42\n" + "\n".join(f"{v} {w}" for v, w in edges) + "\n")
binary = root / "witness24_independent_coloring"
subprocess.run(["g++", "-O3", "-std=c++17", str(root / "witness23_independent_coloring.cpp"),
                "-o", str(binary)], check=True)
start = time.monotonic()
completed = subprocess.run([str(binary), str(graph_path)], check=True, capture_output=True, text=True)
search = json.loads(completed.stdout)
search["elapsed_seconds"] = time.monotonic() - start
assert search["vertices"] == 43 and search["edges"] == 226 and search["palette"] == 5
assert search["fixed_vertex"] == 42 and search["colorable"] is False
assert search["complete"] is True and search["resource_cutoff"] is False
assert search["unused_color_symmetry_pruning"] is False
print(json.dumps(search), flush=True)

record = {
    "status": "independently_verified_exact_two_addition_cover_gain",
    "files": [identity(n) for n in [
        "repository_witness_22.json", "witness24_cover_optimum_certificate.json",
        "WITNESS24_TWO_CLASS_COVER_GAIN.md", "verify_augmented_cover_optimum.py",
        "verify_witness24_independent_review.py", "verify_witness23_independent_review.py",
        "witness23_independent_coloring.cpp", "WITNESS23_INDEPENDENT_REVIEW.json"]],
    "constructor": c["constructor"],
    "lower_bound_check": lower,
    "deleted_classes": [sorted(S) for S in classes],
    "each_deleted_class_independent": True,
    "deleted_union_independent": False,
    "edges_within_deleted_union": internal_edges,
    "upper_family_matches_literal_two_class_rule": True,
    "upper_family_size": 18,
    "complete_independent_coloring_search": search,
    "base_exact_chromatic_number": 5,
    "base_chromatic_reason": "The explicit five-coloring extends the independently verified exact-five-chromatic frozen G22, which remains an induced subgraph.",
    "exact_tau_at_palette5": 18,
    "lower_reason": "Every one of the8962 independent sets meets at most one of18 actual proper-coloring/apex requirements; all18 must be met by a cover.",
    "upper_reason": "The actual eighteen-set extension has no five-coloring, so the accepted exact cover criterion makes the family a cover.",
    "extension_vertices": 43,
    "extension_edges": 226,
    "extension_triangle_free": True,
    "extension_exact_chromatic_number": 6,
    "explicit_six_coloring_checked_on_every_edge": True,
    "fixed_base_extension_orders": {"original22": 45, "first_augmentation23": 44, "second_augmentation24": 43},
    "additional_base_vertices_vs_previous": 1,
    "cover_members_saved_vs_previous": 2,
    "total_vertices_saved_vs_previous": 1,
    "ordinary_finite_verification_only": True,
    "specific_instance_lean_verified": False,
    "global_six_chromatic_minimum_claimed": False,
    "asymptotic_conclusion_claimed": False,
    "novelty_claimed": False,
    "R2_H2_solved": False,
    "scope": "Exact unrestricted independent-cover minimum for this specified two-vertex augmentation. The removed union is not independent; no claim that the single-independent-set obstruction has been contradicted."
}
out = root / "WITNESS24_INDEPENDENT_REVIEW.json"
out.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(identity(out.name)), flush=True)
