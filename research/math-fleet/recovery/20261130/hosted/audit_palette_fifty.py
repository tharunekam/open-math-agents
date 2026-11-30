#!/usr/bin/env python3
"""Exact bounded min-cost packing for a palette of at least fifty radii.

The optimization deliberately credits every dense partial class to the
palette. It is a relaxation of geometric color incidence. Integer dynamic
programming and explicit witnesses establish its exact minimum; this is an
ordinary certificate, not a Lean check or a geometric realization.
"""

from collections import Counter
from itertools import combinations_with_replacement
import json


MASS = 630
PALETTE = 50
APICES = 37
DENSE_TOTAL = 61
MAX_PARTIAL = 4
MAX_FULL = MASS // 36
INF = 10**12


def thin_loss(m):
    assert 0 <= m <= 12
    return m * (12 - m)


def partial_loss(m):
    assert 13 <= m <= 35
    return (36 - m) * (m + 24)


def histogram(values):
    return {str(k): v for k, v in sorted(Counter(values).items())}


def main():
    # For arbitrary optional thin classes, exact minimum at mass M is
    # q(M mod12). Both pair-merging inequalities are checked explicitly.
    for a in range(13):
        for b in range(13):
            assert thin_loss(a) + thin_loss(b) >= thin_loss((a + b) % 12)

    # The concise proof needs only the following tiny enumeration. With
    # thin loss<52 there are at most4 non12 parts, since each costs>=11.
    short_survivors = []
    short_cases = 0
    for length in range(5):
        for parts in combinations_with_replacement(range(1, 12), length):
            short_cases += 1
            cost = sum(map(thin_loss, parts))
            if sum(parts) % 12 == 6 and cost < 52:
                padding = (558-sum(parts)) // 12
                at_least_two = padding + sum(m >= 2 for m in parts)
                assert padding >= 0 and at_least_two == 47
                short_survivors.append({"non12_parts": list(parts), "thin_loss": cost,
                                        "padding12_count": padding,
                                        "classes_of_size_at_least_two": at_least_two})
    assert [row["non12_parts"] for row in short_survivors] == [[6], [1, 5], [7, 11]]
    assert short_cases == 1365
    assert min(partial_loss(m) for m in range(13, 36)) == 59
    for m in range(13, 37):
        dense_loss = 0 if m == 36 else partial_loss(m)
        assert dense_loss + 2*(m-12) >= 48

    mandatory = [[INF] * (MASS + 1) for _ in range(PALETTE + 1)]
    mandatory_choice = [[None] * (MASS + 1) for _ in range(PALETTE + 1)]
    mandatory[0][0] = 0
    for n in range(1, PALETTE + 1):
        for mass in range(2*n, min(12*n, MASS) + 1):
            for part in range(2, 13):
                if mass >= part and mandatory[n-1][mass-part] < INF:
                    value = mandatory[n-1][mass-part] + thin_loss(part)
                    if value < mandatory[n][mass]:
                        mandatory[n][mass] = value
                        mandatory_choice[n][mass] = part

    # Exactly n marked palette-thin classes, plus arbitrary optional thin
    # classes. This is equivalent to at least n thin classes of size >=2.
    thin_min = [[INF] * (MASS + 1) for _ in range(PALETTE + 1)]
    thin_marked_mass = [[None] * (MASS + 1) for _ in range(PALETTE + 1)]
    for n in range(PALETTE + 1):
        best_by_residue = [(INF, None) for _ in range(12)]
        for mass in range(MASS + 1):
            residue = mass % 12
            if mandatory[n][mass] < best_by_residue[residue][0]:
                best_by_residue[residue] = (mandatory[n][mass], mass)
            for residue, (base, marked_mass) in enumerate(best_by_residue):
                if base < INF:
                    value = base + thin_loss((mass - residue) % 12)
                    if value < thin_min[n][mass]:
                        thin_min[n][mass] = value
                        thin_marked_mass[n][mass] = marked_mass

    partial = [[INF] * (35*MAX_PARTIAL + 1) for _ in range(MAX_PARTIAL + 1)]
    partial_choice = [[None] * (35*MAX_PARTIAL + 1) for _ in range(MAX_PARTIAL + 1)]
    partial[0][0] = 0
    for j in range(1, MAX_PARTIAL + 1):
        for mass in range(13*j, 35*j + 1):
            for part in range(13, 36):
                if mass >= part and partial[j-1][mass-part] < INF:
                    value = partial[j-1][mass-part] + partial_loss(part)
                    if value < partial[j][mass]:
                        partial[j][mass] = value
                        partial_choice[j][mass] = part

    def local_witness(k, j, partial_mass, thin_mass, n):
        dense_parts = []
        jm, pm = j, partial_mass
        while jm:
            part = partial_choice[jm][pm]
            assert part is not None
            dense_parts.append(part)
            jm, pm = jm-1, pm-part
        assert pm == 0
        marked_mass = thin_marked_mass[n][thin_mass]
        assert marked_mass is not None
        marked = []
        nn, mm = n, marked_mass
        while nn:
            part = mandatory_choice[nn][mm]
            assert part is not None
            marked.append(part)
            nn, mm = nn-1, mm-part
        assert mm == 0
        remaining = thin_mass - marked_mass
        optional = [12] * (remaining // 12)
        if remaining % 12:
            optional.append(remaining % 12)
        assert 36*k + sum(dense_parts) + sum(marked) + sum(optional) == MASS
        assert k + j + len(marked) >= PALETTE
        assert len(dense_parts) == j and all(13 <= m <= 35 for m in dense_parts)
        assert all(2 <= m <= 12 for m in marked)
        assert all(1 <= m <= 12 for m in optional)
        cost = sum(map(partial_loss, dense_parts)) + sum(map(thin_loss, marked+optional)) - 36
        return cost, {
            "full36_classes": k,
            "partial_sizes": histogram(dense_parts),
            "marked_palette_thin_sizes": histogram(marked),
            "optional_thin_sizes": histogram(optional),
        }

    local = {}
    records = []
    for k in range(MAX_FULL + 1):
        for j in range(MAX_PARTIAL + 1):
            n = max(0, PALETTE-k-j)
            best = INF
            best_data = None
            for partial_mass in range(13*j, 35*j + 1):
                thin_mass = MASS - 36*k - partial_mass
                if (partial[j][partial_mass] < INF and 0 <= thin_mass <= MASS
                        and thin_min[n][thin_mass] < INF):
                    value = partial[j][partial_mass] + thin_min[n][thin_mass] - 36
                    if value < best:
                        best = value
                        best_data = (partial_mass, thin_mass)
            if best < INF:
                observed, witness = local_witness(k, j, *best_data, n)
                assert observed == best and best >= 0
                dual = 16*(k+j-1) + 58*j
                assert best >= dual
                local[k, j] = best
                records.append({"k_full": k, "j_partial": j,
                                "minimum_F": best, "linear_lower_bound": dual,
                                "dual_slack": best-dual, "witness": witness})

    # Independent aggregation of exactly37 local states; retain backpointers.
    layers = [{(0, 0): 0}]
    parents = [{}]
    for count in range(1, APICES + 1):
        current, previous = {}, {}
        for (dense_used, partial_used), value in layers[-1].items():
            for (k, j), cost in local.items():
                target = (dense_used+k+j, partial_used+j)
                if target[0] > DENSE_TOTAL or target[1] > MAX_PARTIAL:
                    continue
                candidate = value + cost
                if candidate < current.get(target, INF):
                    current[target] = candidate
                    previous[target] = ((dense_used, partial_used), k, j)
        layers.append(current)
        parents.append(previous)

    aggregate = []
    for total_j in range(MAX_PARTIAL + 1):
        target = (DENSE_TOTAL, total_j)
        value = layers[-1][target]
        assert value == 384 + 58*total_j
        state_counts = Counter()
        for count in range(APICES, 0, -1):
            target, k, j = parents[count][target]
            state_counts[k, j] += 1
        assert target == (0, 0)
        assert sum(state_counts.values()) == APICES
        assert sum((k+j)*n for (k, j), n in state_counts.items()) == DENSE_TOTAL
        assert sum(j*n for (k, j), n in state_counts.items()) == total_j
        assert sum(local[k, j]*n for (k, j), n in state_counts.items()) == value
        aggregate.append({
            "total_partial_classes": total_j,
            "total_full_classes": DENSE_TOTAL-total_j,
            "minimum_F_in_relaxation": value,
            "minimizing_apex_state_counts": [
                {"k_full": k, "j_partial": j, "apices": n}
                for (k, j), n in sorted(state_counts.items())
            ],
        })

    assert min(row["minimum_F_in_relaxation"] for row in aggregate) == 384
    assert thin_min[48][558] == 52
    assert thin_min[48][559] == 55
    assert thin_min[48][560] == 56
    print(json.dumps({
        "status": "exact_integer_dynamic_program_passed",
        "lean_check": False,
        "scope": "Exact minima of a relaxed partition problem, not an asserted geometric realization.",
        "parameters": {"mass_per_apex": MASS, "palette_lower_bound": PALETTE,
                       "apices": APICES, "total_dense_classes": DENSE_TOTAL,
                       "maximum_total_partial_classes": MAX_PARTIAL},
        "relaxation": "Every full and partial dense class is credited to the palette; require at least max(0,50-k-j) thin classes of sizes2..12; additional thin classes may have sizes1..12.",
        "local_feasible_states": len(records),
        "local_linear_certificate": "F_a >= 16*(k_a+j_a-1) + 58*j_a",
        "global_linear_certificate": "F >= 384 + 58*J",
        "global_minimum_F": 384,
        "short_proof_certificate": {
            "global_bound_without_partial_count_assumption": "F >=16*(61-37)=384",
            "general_local_palette_bound": "F_a >=48*h_a-96",
            "partial_dense_minimum_loss": 59,
            "non12_multisets_examined": short_cases,
            "mass558_and_loss_below52_survivors": short_survivors,
            "required_size_at_least_two_classes_when_h2_both_full": 48,
            "conclusion": "F_a >=16*(h_a-1) for every apex, including h_a=0.",
        },
        "contradiction_with_G_at_most_266": "G=F+2Z >= F >=384 >266, so the palette cannot have at least50 radii.",
        "aggregate_minima": aggregate,
        "local_states": records,
    }, indent=2))


if __name__ == "__main__":
    main()
