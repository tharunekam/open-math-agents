"""Check the entire stated triple/quadruple failure space from frozen G22.

This rebuilds each graph from the original repository bytes, rather than
trusting the discovery seed family's graph or its solver status.
"""

from pathlib import Path
from itertools import combinations
from collections import Counter
import hashlib
import json

root = Path(__file__).parent


def identity(name):
    raw = (root / name).read_bytes()
    return {"filename": name, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


source_id = identity("repository_witness_22.json")
assert source_id["git_blob"] == "fd32c37c435b28f8ea52cbf240649e74e5f2f4bc"
assert source_id["sha256"] == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
source = json.loads((root / "repository_witness_22.json").read_text())
rows = json.loads((root / "witness25_third_class_seed_journal.json").read_text())
old = [set() for _ in range(22)]
for v, w in source["edges"]:
    old[v].add(w)
    old[w].add(v)
first, second = {16, 17}, {10, 11}
available = sorted(set(range(22)) - first - second)
expected = {S for size in [3, 4] for S in combinations(available, size)
            if all(w not in old[v] for v, w in combinations(S, 2))}
actual = [tuple(row["third_class"]) for row in rows]
assert len(actual) == len(set(actual)) == len(expected) == 741
assert set(actual) == expected
sizes = Counter(map(len, expected))
assert sizes == {3: 298, 4: 443}

for row in rows:
    third = set(row["third_class"])
    classes = [first, second, third]
    base_edges = {tuple(e) for e in source["edges"]}
    for z, S in enumerate(classes, 22):
        base_edges.update((v, z) for v in S)
    keep = sorted(set(range(22)) - set.union(*classes))
    families = [old[v] | {22 + i for i, S in enumerate(classes) if old[v].isdisjoint(S)}
                for v in keep]
    assert len(families) == row["cover_size"] == 18 - len(third)
    edges = base_edges.copy()
    for clone, I in enumerate(families, 25):
        assert all((min(v, w), max(v, w)) not in base_edges for v, w in combinations(I, 2))
        edges.update((v, clone) for v in I)
    apex = 25 + len(families)
    edges.update((clone, apex) for clone in range(25, apex))
    assert apex + 1 == row["extension_order"] == 44 - len(third)
    colors = row["oracle"]["colors"]
    assert len(colors) == apex + 1
    assert all(type(c) is int and 0 <= c < 5 for c in colors)
    assert all(colors[v] != colors[w] for v, w in edges)
    # Extract and check the failed cover requirement directly too.
    for clone, I in enumerate(families, 25):
        assert colors[clone] != colors[apex]
        assert all(colors[v] != colors[clone] for v in I)

report = {
    "status": "independently_verified_complete_stated_failure_space",
    "files": [identity(n) for n in ["repository_witness_22.json",
        "witness25_third_class_seed_journal.json", "verify_third_class_failures.py",
        "verify_third_class_independent_review.py", "WITNESS25_THREE_CLASS_COVER_GAIN.md"]],
    "fixed_first_classes": [sorted(first), sorted(second)],
    "remaining_old_indices": available,
    "independent_triples": 298, "independent_quadruples": 443,
    "candidate_families": 741, "complete_set_equality_verified": True,
    "all_graphs_rebuilt_from_frozen_G22": True,
    "all_five_colorings_checked_on_every_actual_edge": True,
    "all_failed_cover_requirements_extracted_and_checked": True,
    "extension_orders": {"triples": 41, "quadruples": 40},
    "solver_status_used_as_proof": False, "resource_cutoff": False,
    "ordinary_finite_check_only": True, "specific_instance_lean_verified": False,
    "scope": "All stated third-class triples/quadruples with first two classes fixed fail for this literal neighborhood family. Other independent covers on those bases and changed first two classes remain unrestricted."
}
out = root / "THIRD_CLASS_FAILURES_INDEPENDENT_REVIEW.json"
out.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(identity(out.name)))
