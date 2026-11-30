"""Small exact checks for the mathematical handoff; not a Lean verification.

The order and subgroup lower bounds come from the proofs in HANDOFF.md.
This program does not enumerate the enormous wreath product P_8.
"""

import json


def generators(r):
    """Recursive generators of C2 wr ... wr C2 on 2**r labelled points."""
    if r == 0:
        return []
    n = 1 << r
    swap = list(range(n))
    swap[0], swap[1] = swap[1], swap[0]
    lifted = []
    for top in generators(r - 1):
        lifted.append(tuple(2 * top[i // 2] + i % 2 for i in range(n)))
    return [tuple(swap), *lifted]


def orbit_of_zero(gs, n):
    seen = {0}
    frontier = [0]
    while frontier:
        x = frontier.pop()
        for g in gs:
            y = g[x]
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return seen


def graph_checks(a, b):
    """All linear maps F2^b -> F2^a, represented by b column vectors."""
    graphs = set()
    for code in range(1 << (a * b)):
        cols = tuple((code >> (a * j)) & ((1 << a) - 1) for j in range(b))
        graph = set()
        for x in range(1 << b):
            y = 0
            for j, col in enumerate(cols):
                if x & (1 << j):
                    y ^= col
            graph.add((y << b) | x)
        assert len(graph) == 1 << b
        assert all((u ^ v) in graph for u in graph for v in graph)
        assert {z & ((1 << b) - 1) for z in graph} == set(range(1 << b))
        assert {z >> b for z in graph if not z & ((1 << b) - 1)} == {0}
        graphs.add(frozenset(graph))
    assert len(graphs) == 1 << (a * b)
    return len(graphs)


def main():
    actions = []
    order_exponent = 0
    for r in range(1, 11):
        n = 1 << r
        gs = generators(r)
        assert len(gs) == r
        assert all(sorted(g) == list(range(n)) for g in gs)
        assert all(all(g[g[x]] == x for x in range(n)) for g in gs)
        assert len(orbit_of_zero(gs, n)) == n
        order_exponent += n // 2
        assert order_exponent == n - 1
        actions.append({"r": r, "degree": n, "listed_generators": r,
                        "orbit_size_checked": n,
                        "log2_order_from_proved_recurrence": order_exponent})

    examples = []
    for r in range(8, 61):
        n = 1 << r
        k = n // 32
        lower_exponent = (n // 4) ** 2
        proposed_upper_exponent = (n - 1) * k
        assert r <= k
        assert n // 2 > k
        assert lower_exponent > proposed_upper_exponent
        examples.append({"r": r, "degree": n, "k": k,
                         "graph_subgroup_lower_exponent": lower_exponent,
                         "false_upper_exponent": proposed_upper_exponent})

    graph_count = sum(graph_checks(a, b) for a in range(4) for b in range(4))
    result = {
        "status": "passed",
        "verification_scope": "Exact permutation/transitivity, elementary integer arithmetic, and small binary graph-subgroup checks; no Lean verification or huge group enumeration.",
        "action_checks": actions,
        "graph_subgroups_checked": graph_count,
        "graph_dimension_pairs_checked": 16,
        "counterexample_at_degree_256": examples[0],
        "large_degree_inequality_cases_checked": len(examples),
        "recurrence_caveat": "Group order 2^(n-1) and subgroup lower bound 2^(n^2/16) are justified by the ordinary mathematical proofs in HANDOFF.md, not independently enumerated."
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
