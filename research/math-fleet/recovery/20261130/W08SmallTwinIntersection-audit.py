#!/usr/bin/env python3
"""Exact finite checks for W08SmallTwinIntersection-notes.md.

This is an ordinary rational/finite audit, not a Lean proof or a catalogue
checker. It reads no files, makes no network calls, and changes no state.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb
import json


LABELS = ("a", "b", "p0", "p1", "p2", "p3", "p4")


def unit(index):
    return [F(int(i == index)) for i in range(7)]


def center(cycle, edge, apex):
    """Actual center of an edge in a five-cycle full at the given apex."""
    index = next(
        i for i in range(5)
        if frozenset((cycle[i], cycle[(i + 1) % 5])) == edge
    )
    result = [value / 2 for value in unit(apex)]
    for offset, sign in enumerate((1, 1, -1, 1, -1)):
        result[2 + cycle[(index + offset) % 5]] += F(sign, 2)
    return result


def edges(cycle):
    return {
        frozenset((cycle[i], cycle[(i + 1) % 5]))
        for i in range(5)
    }


def row_basis(rows):
    width = len(rows)
    work = [row[:] + [F(int(i == j)) for j in range(width)]
            for i, row in enumerate(rows)]
    pivots = []
    rank = 0
    for column in range(7):
        pivot = next((i for i in range(rank, width) if work[i][column]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        scale = work[rank][column]
        work[rank] = [value / scale for value in work[rank]]
        for i in range(width):
            if i != rank:
                scale = work[i][column]
                work[i] = [x - scale * y for x, y in zip(work[i], work[rank])]
        pivots.append(column)
        rank += 1
    return [(column, work[i][:7], work[i][7:])
            for i, column in enumerate(pivots)]


def span_certificate(rows, target):
    remainder = target[:]
    coefficients = [F(0) for _ in rows]
    for pivot, row, witness in row_basis(rows):
        scale = remainder[pivot]
        remainder = [x - scale * y for x, y in zip(remainder, row)]
        coefficients = [x + scale * y
                        for x, y in zip(coefficients, witness)]
    if any(remainder):
        return None
    reconstructed = [sum((coefficients[i] * rows[i][j]
                          for i in range(len(rows))), F(0))
                     for j in range(7)]
    assert reconstructed == target
    return coefficients


def five_cycle_check():
    first = (0, 1, 2, 3, 4)
    first_edges = edges(first)
    cycles = [(0,) + p for p in permutations(range(1, 5)) if p[0] < p[-1]]
    assert len(cycles) == 12
    records = []
    distribution = {}
    for second in cycles:
        shared = sorted(first_edges & edges(second), key=lambda e: tuple(sorted(e)))
        distribution[len(shared)] = distribution.get(len(shared), 0) + 1
        rows = []
        for edge in shared:
            left, right = center(first, edge, 0), center(second, edge, 1)
            row = [x + y for x, y in zip(left, right)]
            for point in edge:
                row[point + 2] -= 1
            rows.append(row)
        record = {"second_cycle": second, "shared_edges": [sorted(e) for e in shared]}
        if not shared:
            assert edges(second) == {
                frozenset(pair) for pair in combinations(range(5), 2)
            } - first_edges
            record["status"] = "complementary_case_not_excluded"
        else:
            targets = []
            for i, j in combinations(range(5), 2):
                targets.append((f"p{i}=p{j}",
                                [x - y for x, y in zip(unit(i + 2), unit(j + 2))]))
            for i in range(5):
                targets.append((f"a+b=2*p{i}",
                                [x + y - 2 * z for x, y, z
                                 in zip(unit(0), unit(1), unit(i + 2))]))
            witness = next(((description, target, certificate)
                            for description, target in targets
                            if (certificate := span_certificate(rows, target)) is not None), None)
            assert witness is not None, second
            description, target, certificate = witness
            record.update({
                "status": "excluded_by_distinctness_or_GP",
                "forced_relation": description,
                "relation_coefficients": [str(value) for value in target],
                "shared_edge_linear_combination": [str(value) for value in certificate],
            })
        records.append(record)
    assert distribution == {5: 1, 3: 5, 2: 5, 0: 1}
    assert sum(r["status"] == "complementary_case_not_excluded" for r in records) == 1
    return {"cycles": 12, "shared_edge_distribution": distribution,
            "coordinate_labels": LABELS, "records": records}


def intersection_count_check():
    table = []
    for budget in range(9):
        feasible = []
        for cycles in range(9):
            for paths in range(12):
                for isolated_edges in range(17):
                    vertices = 4 * cycles + 3 * paths + 2 * isolated_edges
                    pairs = 1 + 2 * cycles + paths
                    if vertices <= 33 and comb(pairs, 2) <= budget:
                        feasible.append((4 * cycles + 2 * paths + isolated_edges,
                                         cycles, paths, isolated_edges))
        maximum = max(row[0] for row in feasible)
        table.append({"x_upper_bound": budget, "ordinary_common_edges_max": maximum,
                      "total_including_optional_cd_max": maximum + 1})
        if budget == 8:
            assert max(row[1] for row in feasible) == 1
            assert max(4 * row[1] + row[2] for row in feasible) == 5
            assert maximum == 19
            assert (19, 1, 1, 13) in feasible
    assert [row["ordinary_common_edges_max"] for row in table] == [16, 17, 17, 18, 18, 18, 19, 19, 19]
    return table


def main():
    result = {
        "status": "PASS_EXACT_FINITE_AUDIT",
        "scope": "ordinary linear identities and finite counting; no geometry realization or Lean claim",
        "five_cycle_pairings": five_cycle_check(),
        "intersection_count": intersection_count_check(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
