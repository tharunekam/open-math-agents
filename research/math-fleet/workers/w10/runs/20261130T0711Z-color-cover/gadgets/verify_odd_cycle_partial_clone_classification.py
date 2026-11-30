"""Check all independent pairs, including all rotations, on C5 through C19.

The general theorem is proved in ODD_CYCLE_PARTIAL_CLONE_CLASSIFICATION.md.
This exact finite check is additional evidence, not its universal proof.
"""
from itertools import combinations
from pathlib import Path
from partial_clone_hypothesis_probe import partial_clone, coloring
import json

rows = []
for n in range(5, 20, 2):
    G = [{(v - 1) % n, (v + 1) % n} for v in range(n)]
    count = {"cycle_order": n, "independent_pairs": 0,
             "output_chromatic_3": 0, "output_chromatic_4": 0,
             "premise_true": 0, "premise_and_nonvacuity": 0,
             "explicit_colorings_checked": 0, "solver_nodes": 0}
    for s, t in combinations(range(n), 2):
        if t in G[s]:
            continue
        p, q = t - s, n - (t - s)
        odd, even = (p, q) if p % 2 else (q, p)
        H, T, indices, families = partial_clone(G, {s, t})
        assert len(H) == 2 * n
        assert all(v not in H[w] for I in families for w, v in combinations(I, 2))
        result = coloring(H, 3, {len(H) - 1: 0})
        assert result["status"] != "resource_limit"
        expected = "colorable" if odd == 3 else "not_colorable"
        assert result["status"] == expected, (n, s, t, result)
        if odd == 3:
            # Orient the three-edge arc from an endpoint so the proof's formula
            # applies literally, including every rotation of that endpoint.
            start = s if p == 3 else t
            x, y, end = [(start + i) % n for i in (1, 2, 3)]
            c = [-1] * len(H)
            c[start] = c[end] = 0
            c[x], c[y] = 1, 2
            for i in range(1, even):
                c[(end + i) % n] = 2 if i % 2 else 0
            c[n] = 2
            for j, v in enumerate(indices, start=n + 1):
                c[j] = 2 if v == y else 1
            c[-1] = 0
            assert all(c[v] in (0, 1, 2) for v in range(len(H)))
            assert all(c[v] != c[w] for v, row in enumerate(H) for w in row)
            count["explicit_colorings_checked"] += 1
        T_has_edge = any(v in T for w in T for v in G[w])
        assert T_has_edge == (max(p, q) >= 5)
        one_colorable = not T_has_edge
        if one_colorable:
            remaining = sorted(set(range(n)) - {s, t})
            inverse = {v: i for i, v in enumerate(remaining)}
            residual = [{inverse[w] for w in G[v] if w in inverse}
                        for v in remaining]
            extension = coloring(residual, 2, {inverse[v]: 0 for v in T})
            assert extension["status"] == "colorable"
            premise = False
        else:
            premise = True
        count["independent_pairs"] += 1
        count["output_chromatic_3" if odd == 3 else "output_chromatic_4"] += 1
        count["premise_true"] += int(premise)
        count["premise_and_nonvacuity"] += int(premise and one_colorable)
        count["solver_nodes"] += result["nodes"]
    assert count["independent_pairs"] == n * (n - 3) // 2
    rows.append(count)
    print(json.dumps(count), flush=True)

report = {"status": "passed", "ordinary_finite_check": True,
          "universal_proof": "ODD_CYCLE_PARTIAL_CLONE_CLASSIFICATION.md",
          "cycle_orders": list(range(5, 20, 2)),
          "all_independent_pairs_and_rotations": True,
          "total_pairs": sum(r["independent_pairs"] for r in rows),
          "total_explicit_colorings": sum(r["explicit_colorings_checked"] for r in rows),
          "premise_and_nonvacuity_instances": 0,
          "rows": rows,
          "scope": "Exact classification of the specified construction; no general existential order bound or R2.H2 is disproved."}
Path(__file__).with_name("odd_cycle_partial_clone_classification_verified.json").write_text(
    json.dumps(report, indent=2) + "\n")
