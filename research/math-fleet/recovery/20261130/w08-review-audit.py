"""Independent exact arithmetic review, not Lean/kernel or geometry verification.

Run from any directory with Python 3. This script has no network access, imports
no repository code, and writes only its JSON output to stdout.
"""

from collections import Counter
from itertools import combinations, product
import json


def linear(**coefficients):
    return {key: value for key, value in coefficients.items() if value}


def combine(*weighted_forms):
    answer = {}
    for weight, form in weighted_forms:
        assert isinstance(weight, int)
        for key, value in form.items():
            answer[key] = answer.get(key, 0) + weight * value
    return {key: value for key, value in answer.items() if value}


def evaluate(form, values):
    return sum(coefficient * (1 if key == "constant" else values[key])
               for key, coefficient in form.items())


shadow = linear(E=1, d=25, constant=-389277)
cap = linear(A=-1, deficit=-1, constant=22644)
collision = linear(A=1, d=-2, d22=-2, d4=-10)
certificates = []

for factor, tail in ((16, 234), (12, 238)):
    refined = linear(E=-2, A=-4, EX=1, d4=factor, constant=279720)
    goal = linear(EX=1, deficit=-21, d22=-50, d4=-tail, constant=-23310)
    assert combine((2, shadow), (1, refined), (21, cap), (25, collision)) == goal
    certificates.append({"theorem": f"collision_budget{factor}",
                         "inequality_multipliers": {"shadow": 2, "refined": 1, "cap": 21},
                         "equality_multiplier": {"collision": 25},
                         "coefficient_identity": "verified"})

fan = linear(E=-2, A=-6, EX=1, d4=24, I=4, constant=303030)
fan_goal = linear(EX=1, I=4, deficit=-19, d22=-50, d4=-226, constant=-45288)
assert combine((2, shadow), (1, fan), (19, cap), (25, collision)) == fan_goal
certificates.append({"theorem": "fan_cycle_budget",
                     "inequality_multipliers": {"shadow": 2, "refined": 1, "cap": 19},
                     "equality_multiplier": {"collision": 25},
                     "coefficient_identity": "verified"})

weighted = linear(d=46, E1=1, constant=-778554)
pending_fan = linear(E1=-1, deficit=-18, constant=803862)
pending_goal = linear(deficit=-41, d22=-46, d4=-230, constant=546120)
assert combine((1, weighted), (1, pending_fan), (23, cap), (23, collision)) == pending_goal
certificates.append({"theorem": "pending_weighted_tradeoff",
                     "inequality_multipliers": {"weighted": 1, "fan": 1, "cap": 23},
                     "equality_multiplier": {"collision": 23},
                     "coefficient_identity": "verified"})

budget = linear(EX=1, deficit=-21, d22=-50, d4=-238, constant=-23310)
dense_cap = linear(EX=-1, constant=31968)
dense_goal = linear(deficit=-21, d22=-50, d4=-238, constant=8658)
assert combine((1, budget), (1, dense_cap)) == dense_goal
assert 50 * 173 <= 8658 < 50 * 174
assert 238 * 36 <= 8658 < 238 * 37
certificates.append({"theorem": "one_dense_tradeoff",
                     "inequality_multipliers": {"budget": 1, "cap": 1},
                     "integer_bounds": {"d22": 173, "d4": 36},
                     "coefficient_identity": "verified"})

partitions = Counter()
valid_multiplicity_patterns = 0
rejected_three_one_patterns = 0
for assignment in product(range(4), repeat=4):
    partition = tuple(sorted(Counter(assignment).values(), reverse=True))
    partitions[partition] += 1
    ordered_pairs = sum(size * (size - 1) for size in partition)
    proposed = 2 * (ordered_pairs > 0) + 2 * (partition == (2, 2)) + 10 * (partition == (4,))
    if partition == (3, 1):
        assert ordered_pairs == 6 and proposed == 2
        rejected_three_one_patterns += 1
    else:
        assert ordered_pairs == proposed
        valid_multiplicity_patterns += 1
assert valid_multiplicity_patterns == 208
assert rejected_three_one_patterns == 48
assert sum(partitions.values()) == 256

four_set = frozenset(range(4))
faces = [frozenset(face) for face in combinations(four_set, 3)]
all_flags = {(a, face) for a in four_set for face in faces}
incidence_flags = {(a, face) for a, face in all_flags if a in face}
assert len(all_flags) == 16 and len(incidence_flags) == 12

# An abstract numerical model satisfies every hypothesis of all five helpers.
# This is deliberately NOT a planar configuration or a counterexample to Erdos827.
witness = dict(E=106227, d=11322, A=22644, d22=0, d4=0,
               EX=31968, deficit=0, I=3330, E1=257742)
assert all(value >= 0 for value in witness.values())
assert evaluate(collision, witness) == 0
hypothesis_slacks = {
    "shadow": evaluate(shadow, witness),
    "refined16": evaluate(linear(E=-2, A=-4, EX=1, d4=16, constant=279720), witness),
    "refined12": evaluate(linear(E=-2, A=-4, EX=1, d4=12, constant=279720), witness),
    "cap": evaluate(cap, witness),
    "dense_budget": evaluate(budget, witness),
    "dense_cap": evaluate(dense_cap, witness),
    "fan_refined": evaluate(fan, witness),
    "pending_weighted": evaluate(weighted, witness),
    "pending_fan": evaluate(pending_fan, witness),
}
assert all(value >= 0 for value in hypothesis_slacks.values())

print(json.dumps({
    "scope": "independent exact arithmetic and finite incidence review",
    "lean_run": False,
    "geometry_verified": False,
    "catalog_obligation_closed": False,
    "certificates": certificates,
    "face_colorings": 256,
    "patterns_with_valid_multiplicity_formula": valid_multiplicity_patterns,
    "three_one_patterns_requiring_geometric_exclusion": rejected_three_one_patterns,
    "partition_counts": {str(key): value for key, value in sorted(partitions.items())},
    "generic_four_set_flags": len(all_flags),
    "incident_flags": len(incidence_flags),
    "arithmetic_relaxation_witness": witness,
    "witness_hypothesis_slacks": hypothesis_slacks,
}, indent=2, sort_keys=True))
