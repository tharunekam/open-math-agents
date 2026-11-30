"""Independent exact audit of old-vertex-class augmentations of frozen G22.

Usage: python verify_augmented_cover_independent_review.py CERT PROOF REPORT
Every independent subset is checked, and the independent C++ solver tries
every available named color with no cutoff.  Prior reports are untouched.
"""

from pathlib import Path
import ast
import hashlib
import json
import subprocess
import sys
import time

root = Path(__file__).parent
library = root / "verify_witness23_independent_review.py"
parsed = ast.parse(library.read_text())
names = {"identity", "adjacency", "check_coloring", "independent_subsets", "audit_lower"}
functions = [n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name in names]
assert {n.name for n in functions} == names
exec(compile(ast.Module(body=functions, type_ignores=[]), str(library), "exec"))

assert len(sys.argv) == 4
certificate_name, proof_name, report_name = sys.argv[1:]
c = json.loads((root / certificate_name).read_text())
source = json.loads((root / "repository_witness_22.json").read_text())
source_id = identity("repository_witness_22.json")
assert source_id["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert source_id["sha256"] == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
assert c["source"]["git_blob"] == source_id["git_blob"]
assert c["source"]["sha256"] == source_id["sha256"]
assert c["source"]["repository"] == "tharunekam/open-math-agents"
assert c["source"]["commit"] == "d8effeb0081765561a56872267dbde2c8e870aee"
assert c["palette"] == 5
n, tau = c["base_vertices"], c["claimed_tau"]
assert type(n) is int and type(tau) is int and tau >= 0
assert n == 22 + len(c["constructor"])
old_adj = adjacency(22, source["edges"])
expected_edges = source["edges"].copy()
classes = []
for z, addition in enumerate(c["constructor"], 22):
    assert addition["vertex"] == z
    S = addition["neighbors"]
    assert len(S) == len(set(S)) and all(type(v) is int and 0 <= v < 22 for v in S)
    assert all(not (old_adj[v] >> w & 1) for v in S for w in S)
    classes.append(set(S))
    expected_edges += [[v, z] for v in S]
assert sorted(c["base_edges"]) == sorted(expected_edges)
lower, adj = audit_lower(n, c["base_edges"], c, tau)
check_coloring(n, c["base_edges"], c["base_five_coloring"], 5)
deleted = set.union(set(), *classes)
internal_edges = [[v, w] for v, w in source["edges"] if v in deleted and w in deleted]
indices = sorted(set(range(22)) - deleted)
family = []
for v in indices:
    I = [w for w in range(22) if old_adj[v] >> w & 1]
    I += [22 + i for i, S in enumerate(classes) if all(not (old_adj[v] >> w & 1) for w in S)]
    family.append(I)
assert family == c["upper_bound_family"] and len(family) == tau
assert all(not (sum(1 << v for v in I) & adj[x]) for I in family for x in I)
edges = {tuple(e) for e in c["base_edges"]}
for clone, I in enumerate(family, n):
    edges.update((v, clone) for v in I)
apex = n + tau
edges.update((clone, apex) for clone in range(n, apex))
edges = [list(e) for e in sorted(edges)]
assert c["extension_vertices"] == apex + 1
assert edges == c["extension_edges"]
adjacency(apex + 1, edges)
check_coloring(apex + 1, edges, c["base_five_coloring"] + [5] * tau + [0], 6)

baseline_certificate = json.loads((root / "witness22_cover_optimum_certificate.json").read_text())
baseline_lower, _ = audit_lower(22, source["edges"], baseline_certificate, 22)
check_coloring(22, source["edges"], source["five_coloring"], 5)
data_dir = root / "review-data"
data_dir.mkdir(exist_ok=True)
binary = root / "augmented_cover_independent_coloring"
subprocess.run(["g++", "-O3", "-std=c++17", str(root / "witness23_independent_coloring.cpp"),
                "-o", str(binary)], check=True)
searches = []
for tag, count, graph_edges, k, fixed in [
    ("baseline22", 22, source["edges"], 4, 21),
    (Path(certificate_name).stem, apex + 1, edges, 5, apex),
]:
    graph_path = data_dir / (tag + "_independent.graph")
    graph_path.write_text(f"{count} {len(graph_edges)} {k} {fixed}\n" +
                          "\n".join(f"{v} {w}" for v, w in graph_edges) + "\n")
    start = time.monotonic()
    completed = subprocess.run([str(binary), str(graph_path)], check=True, capture_output=True, text=True)
    result = json.loads(completed.stdout)
    result["elapsed_seconds"] = time.monotonic() - start
    assert result["vertices"] == count and result["edges"] == len(graph_edges)
    assert result["palette"] == k and result["fixed_vertex"] == fixed
    assert result["colorable"] is False and result["complete"] is True
    assert result["resource_cutoff"] is False and result["unused_color_symmetry_pruning"] is False
    searches.append(result)
    print(json.dumps(result), flush=True)

record = {
    "status": "independently_verified_exact_augmented_cover_minimum",
    "files": [identity(name) for name in [
        "repository_witness_22.json", "witness22_cover_optimum_certificate.json",
        certificate_name, proof_name, "verify_augmented_cover_optimum.py",
        "verify_augmented_cover_independent_review.py", "verify_witness23_independent_review.py",
        "witness23_independent_coloring.cpp"]],
    "constructor": c["constructor"], "baseline_lower_audit": baseline_lower,
    "lower_audit": lower, "independent_coloring_searches": searches,
    "deleted_union": sorted(deleted), "edges_inside_deleted_union": internal_edges,
    "actual_family_matches_literal_multi_class_rule": True,
    "actual_family_size": tau, "base_vertices": n, "base_edges": len(c["base_edges"]),
    "base_exact_chromatic_number": 5, "exact_tau_at_palette5": tau,
    "base_chromatic_reason": "Retains the separately checked exact-five-chromatic frozen G22 and has an explicit proper five-coloring.",
    "lower_reason": "Every independent subset was enumerated and meets at most one of the supplied actual proper-coloring/apex requirements.",
    "upper_reason": "A complete independent search rejects five-colorings of the literal extension; the checked general cover equivalence therefore proves the actual family covers.",
    "extension_vertices": apex + 1, "extension_edges": len(edges),
    "extension_triangle_free": True, "extension_exact_chromatic_number": 6,
    "explicit_six_coloring_checked_on_every_edge": True,
    "minimum_extension_order_over_baseline22": 45,
    "minimum_extension_order_over_this_base": apex + 1,
    "total_vertices_saved_vs_baseline22": 45 - (apex + 1),
    "ordinary_finite_verification_only": True, "specific_instance_lean_verified": False,
    "global_minimum_claimed": False, "asymptotic_conclusion_claimed": False,
    "novelty_claimed": False, "R2_H2_solved": False,
    "scope": "Exact unrestricted independent-cover minimum for the specified base. This audit does not certify any additional search-exhaustion claims in the prose unless separately stated."
}
(root / report_name).write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(identity(report_name)), flush=True)
