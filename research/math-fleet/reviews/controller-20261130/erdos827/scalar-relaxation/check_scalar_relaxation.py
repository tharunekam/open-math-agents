#!/usr/bin/env python3
"""Exact witness to the Erdos827 H3 scalar relaxation, not to the target itself.

No compatible triangle coloring or planar realization is asserted. The 35 fan
graphs below are individually graphical; they are not asserted to partition
the common K36 or agree at different apices. This program invokes no Lean.
"""
import hashlib
import json
from pathlib import Path

SOURCE_COMMIT = "580adddf5fb8cea937b85b3b4bbec1b20b29b218"
SOURCE_PATH = "reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean"
SOURCE_BLOB = "1248d1e17e49d400e3e317b370a8e9fcf9a16a66"

def cycle(n):
    return {tuple(sorted((i, (i+1) % n))) for i in range(n)}

def summary(edges):
    degree = [sum(v in edge for edge in edges) for v in range(36)]
    return {
        "edges": len(edges),
        "degree_two": degree.count(2),
        "degree_one": degree.count(1),
        "isolated": degree.count(0),
        "max_degree": max(degree),
    }

a = summary(cycle(18))
b = summary(cycle(17) | {(17, 18)})
assert a == dict(edges=18, degree_two=18, degree_one=0, isolated=18, max_degree=2)
assert b == dict(edges=18, degree_two=17, degree_one=2, isolated=17, max_degree=2)

profile = [a] * 17 + [b] * 18
N = 37
chords = N * (N-1) // 2
fan_edges = sum(f["edges"] for f in profile)
degree_two = sum(f["degree_two"] for f in profile)
E1 = N * sum(f["edges"] * (f["edges"]-1) for f in profile)
EX = N * sum(f["edges"] * max(f["edges"]-12, 0) for f in profile)
delta = 0
D = 11322
hull = 3
pair_collision_count = 34
checks = {
    "630_triangle_incidences_per_apex": fan_edges == 630,
    "all_fan_edges_at_most_36": all(f["edges"] <= 36 for f in profile),
    "every_individual_fan_degree_at_most_two": all(f["max_degree"] <= 2 for f in profile),
    "handshaking_every_individual_fan": all(2*f["edges"] == 2*f["degree_two"]+f["degree_one"] for f in profile),
    "fan_degree_inequality": all(2*f["edges"] <= 36+f["degree_two"] for f in profile),
    "fan_energy_inequality": all(f["edges"]*(f["edges"]-1) <= 17*f["edges"]+18*f["degree_two"] for f in profile),
    "two_distinct_dense_fan_slots_at_each_apex": sum(f["edges"] >= 13 for f in profile) >= 2,
    "pair_collision_even_and_at_most_34": pair_collision_count % 2 == 0 and pair_collision_count <= 34,
    "deficit_definition": delta == chords*(34-pair_collision_count),
    "global_degree_two_pair_collision_numeric_consistency": N*degree_two == chords*pair_collision_count,
    "bad_four_pair_cap": 2*D <= 22644-delta,
    "excess_count": 23310+21*delta <= EX,
    "hull_bound": 38*hull <= 222+delta,
    "weighted_link": 778554 <= 46*D+E1,
    "fan_energy": E1+18*delta <= 803862,
    "derived_deficit_bound": delta <= 13320,
}
assert all(checks.values()), checks
source = Path(__file__).with_name("Erdos827_H3_source.lean").read_bytes()
blob = hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
assert blob == SOURCE_BLOB, (blob,SOURCE_BLOB)
report = {
    "scope": "scalar_relaxation_and_individual_fan_graphs_only",
    "not_asserted": ["shared_edge_partition", "compatible_global_triangle_coloring", "planar_realization", "counterexample_to_H3", "Lean_verification", "catalog_closure"],
    "source": {"repository":"tharunekam/open-math-agents", "commit":SOURCE_COMMIT, "path":SOURCE_PATH, "git_blob":blob, "sha256":hashlib.sha256(source).hexdigest()},
    "profile_per_apex":{"C18":17, "C17_plus_disjoint_K2":18, "fan_edges":fan_edges, "degree_two_incidences":degree_two},
    "witness":{"Def_prime":delta,"D":D,"E1":E1,"EX":EX,"hull_vertices":hull},
    "checks":checks,
    "checks_passed":len(checks),
}
print(json.dumps(report, indent=2, sort_keys=True))

