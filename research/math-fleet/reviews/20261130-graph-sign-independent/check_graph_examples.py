"""Exact finite checks of the color-cover definitions; not a proof of general claims."""
from itertools import combinations, product
import json


def independent(mask, edges):
    return all(not (mask >> u & 1 and mask >> v & 1) for u, v in edges)


def colorings(n, edges, k):
    return [c for c in product(range(k), repeat=n)
            if all(c[u] != c[v] for u, v in edges)]


def chromatic(n, edges):
    for k in range(n + 1):
        if colorings(n, edges, k):
            return k
    raise AssertionError("finite graph has no coloring")


def minimum_cover(n, edges, k):
    cs = colorings(n, edges, k)
    conditions = [(c, a) for c in cs for a in range(k)]
    target = (1 << len(conditions)) - 1
    candidates = []
    for mask in range(1 << n):
        if not independent(mask, edges):
            continue
        hits = 0
        for index, (c, a) in enumerate(conditions):
            seen = {c[v] for v in range(n) if mask >> v & 1}
            if set(range(k)) - {a} <= seen:
                hits |= 1 << index
        if hits:
            candidates.append((mask, hits))
    for count in range(len(candidates) + 1):
        for family in combinations(candidates, count):
            covered = 0
            for _, hits in family:
                covered |= hits
            if covered == target:
                return count, [mask for mask, _ in family]
    raise AssertionError("no cover exists for finite positive exact chromatic graph")


def inspect(name, n, edges):
    k = chromatic(n, edges)
    tau, family = minimum_cover(n, edges, k)
    return {"name": name, "vertices": n, "chromatic": k,
            "proper_optimal_colorings": len(colorings(n, edges, k)),
            "tau": tau,
            "minimum_family": [[v for v in range(n) if mask >> v & 1]
                               for mask in family],
            "extension_order": n + tau + 1}


def main():
    results = [
        inspect("K1", 1, []),
        inspect("K2", 2, [(0, 1)]),
        inspect("P4", 4, [(0, 1), (1, 2), (2, 3)]),
        inspect("C5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]),
    ]
    assert [(r["chromatic"], r["tau"]) for r in results] == [
        (1, 1), (2, 2), (2, 1), (3, 5)]
    # Every graph on at most three vertices with chi=2 and no triangle has tau>=2.
    # This independently checks that P4 is a smallest two-chromatic tau=1 base.
    examined = 0
    for n in range(1, 4):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [edge for j, edge in enumerate(pairs) if mask >> j & 1]
            if chromatic(n, edges) == 2:
                assert minimum_cover(n, edges, 2)[0] >= 2
                examined += 1
    print(json.dumps({"kind": "exact_finite_sanity_checks_not_general_proof",
                      "examples": results,
                      "small_two_chromatic_graphs_checked": examined}, indent=2))


if __name__ == "__main__":
    main()
