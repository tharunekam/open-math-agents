"""Independent exact weighted-cover audit for a literal augmented G22 base.

Usage: python verify_weighted_cover_independent_review.py CERT PROOF REPORT

Every independent subset is generated iteratively and checked against every
weighted requirement. Upper noncolorability uses the separate C++ named-color
domain solver, with no unused-color symmetry pruning and no resource cutoff.
The author's verifier and numerical discovery code are never executed.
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


def audit_weighted_lower(n, edges, certificate, claimed_tau):
    adj = adjacency(n, edges)
    independent = independent_subsets(adj)
    maximal = sorted(I for I in independent
                     if all((I >> v & 1) or (I & adj[v]) for v in range(n)))
    assert [[v for v in range(n) if I >> v & 1] for I in maximal] == \
        certificate["maximal_independent_sets"]
    capacity = certificate["lower_weight_capacity"]
    total_weight = certificate["lower_total_weight"]
    assert type(capacity) is int and capacity > 0
    assert type(total_weight) is int and total_weight >= 0
    needs = []
    computed_total = 0
    maximal_charges = [0] * len(maximal)
    for row in certificate["lower_bound_requirements"]:
        colors, apex, weight = row["coloring"], row["apex"], row["weight"]
        check_coloring(n, edges, colors, 5)
        assert type(apex) is int and 0 <= apex < 5
        assert type(weight) is int and weight >= 0
        classes = [sum(1 << v for v in range(n) if colors[v] == b)
                   for b in range(5) if b != apex]
        support = [i for i, I in enumerate(maximal) if all(I & C for C in classes)]
        assert support and support == row["eligible_set_indices"]
        for i in support:
            maximal_charges[i] += weight
        computed_total += weight
        needs.append((weight, classes))
    assert computed_total == total_weight
    assert max(maximal_charges, default=0) <= capacity
    # Check the stronger all-independent-set capacity directly, without
    # relying on the maximal-extension argument used by the author.
    maximum_charge = 0
    for I in independent:
        charge = sum(weight for weight, classes in needs if all(I & C for C in classes))
        assert charge <= capacity
        maximum_charge = max(maximum_charge, charge)
    assert capacity * (claimed_tau - 1) < total_weight <= capacity * claimed_tau
    assert (total_weight + capacity - 1) // capacity == claimed_tau
    return {
        "vertices": n, "edges": len(edges), "triangle_free": True,
        "independent_subsets": len(independent),
        "maximal_independent_sets": len(maximal),
        "proper_requirement_rows": len(needs),
        "weights_are_exact_nonnegative_integers": True,
        "supports_recomputed_completely": True,
        "all_independent_subsets_checked_directly": True,
        "total_requirement_weight": total_weight,
        "capacity": capacity,
        "maximum_actual_charge": maximum_charge,
        "maximum_maximal_set_charge": max(maximal_charges, default=0),
        "capacity_times_one_less_than_claim": capacity * (claimed_tau - 1),
        "strict_lower_bound_gap": total_weight - capacity * (claimed_tau - 1),
        "cover_lower_bound": claimed_tau,
        "floating_point_values_used": False,
    }, adj


assert len(sys.argv) == 4
certificate_name, proof_name, report_name = sys.argv[1:]
bound_names = [certificate_name, proof_name, "repository_witness_22.json",
               "verify_weighted_cover_optimum.py", "verify_weighted_cover_independent_review.py",
               "verify_witness23_independent_review.py", "witness23_independent_coloring.cpp"]
before = {name: identity(name) for name in bound_names}
c = json.loads((root / certificate_name).read_text())
source = json.loads((root / "repository_witness_22.json").read_text())
source_id = before["repository_witness_22.json"]
assert source_id["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert source_id["sha256"] == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
assert c["source"]["git_blob"] == source_id["git_blob"]
assert c["source"]["sha256"] == source_id["sha256"]
assert c["source"]["repository"] == "tharunekam/open-math-agents"
assert c["source"]["commit"] == "d8effeb0081765561a56872267dbde2c8e870aee"
assert c["palette"] == 5
n, tau = c["base_vertices"], c["claimed_tau"]
assert type(n) is int and type(tau) is int and tau > 0
assert n == 22 + len(c["constructor"])
expected_edges = source["edges"].copy()
for z, addition in enumerate(c["constructor"], 22):
    assert addition["vertex"] == z
    neighbors = addition["neighbors"]
    assert len(neighbors) == len(set(neighbors))
    assert all(type(v) is int and 0 <= v < z for v in neighbors)
    expected_edges += [[v, z] for v in neighbors]
assert sorted(c["base_edges"]) == sorted(expected_edges)
lower, adj = audit_weighted_lower(n, c["base_edges"], c, tau)
check_coloring(n, c["base_edges"], c["base_five_coloring"], 5)

family = c["upper_bound_family"]
assert len(family) == tau
for I in family:
    assert len(I) == len(set(I)) and all(type(v) is int and 0 <= v < n for v in I)
    mask = sum(1 << v for v in I)
    assert all(not (mask & adj[v]) for v in I)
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

baseline = json.loads((root / "witness22_cover_optimum_certificate.json").read_text())
baseline_lower, _ = audit_lower(22, source["edges"], baseline, 22)
check_coloring(22, source["edges"], source["five_coloring"], 5)
data_dir = root / "review-data"
data_dir.mkdir(exist_ok=True)
binary = root / (Path(certificate_name).stem + "_independent_coloring")
subprocess.run(["g++", "-O3", "-std=c++17", str(root / "witness23_independent_coloring.cpp"),
                "-o", str(binary)], check=True)
searches = []
for tag, count, graph_edges, k, fixed in [
    (Path(certificate_name).stem + "_baseline22", 22, source["edges"], 4, 21),
    (Path(certificate_name).stem, apex + 1, edges, 5, apex),
]:
    graph_path = data_dir / (tag + ".graph")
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
assert all(identity(name) == original for name, original in before.items())

record = {
    "status": "independently_verified_exact_weighted_unrestricted_cover_minimum",
    "files": list(before.values()) + [identity("witness22_cover_optimum_certificate.json")],
    "files_unchanged_during_audit": True,
    "constructor": c["constructor"], "baseline_lower_audit": baseline_lower,
    "lower_audit": lower, "independent_coloring_searches": searches,
    "arbitrary_independent_upper_family": True,
    "old_vertex_to_cover_member_index_correspondence_assumed": False,
    "upper_family_size": tau, "base_vertices": n, "base_edges": len(c["base_edges"]),
    "base_exact_chromatic_number": 5, "exact_tau_at_palette5": tau,
    "base_chromatic_reason": "Contains the independently checked exact-five-chromatic frozen G22 and has an explicit proper five-coloring.",
    "lower_reason": "Every independent subset was enumerated and its exact total satisfied requirement weight was checked against the capacity. Every actual cover must meet every requirement, so total weight is at most capacity times its number of members.",
    "upper_reason": "The literal independent-family extension has no proper five-coloring by a separate complete search; the accepted exact cover correspondence supplies the universal cover property.",
    "extension_vertices": apex + 1, "extension_edges": len(edges),
    "extension_triangle_free": True, "extension_exact_chromatic_number": 6,
    "explicit_six_coloring_checked_on_every_edge": True,
    "minimum_extension_order_over_this_base": apex + 1,
    "ordinary_finite_verification_only": True, "specific_instance_lean_verified": False,
    "global_minimum_claimed": False, "asymptotic_conclusion_claimed": False,
    "novelty_claimed": False, "R2_H2_solved": False,
    "scope": "Exact unrestricted cover minimum for this specified augmented base. No unrestricted graph-order minimum, other-base exclusion or unverified discovery-frontier claim."
}
(root / report_name).write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(identity(report_name)), flush=True)
