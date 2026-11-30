"""Exact, bounded probes of graph-only repairs to the partial-clone rule.

The solver returns a literal proper coloring, an exhaustive failure, or an
explicit resource limit. A resource limit is never counted as a proof.
"""
from itertools import combinations
from pathlib import Path
import json


def partial_clone(G, S):
    n = len(G)
    S = set(S)
    assert all(v not in G[u] for u, v in combinations(S, 2))
    T = set(range(n)) - S - set().union(*(G[v] for v in S))
    H = [set(row) for row in G] + [S.copy()]
    for s in S:
        H[s].add(n)
    originals = sorted(set(range(n)) - S)
    families = [set(G[v]) | ({n} if v in T else set()) for v in originals]
    for I in families:
        j = len(H)
        H.append(I.copy())
        for x in I:
            H[x].add(j)
    a = len(H)
    H.append(set(range(n + 1, a)))
    for j in range(n + 1, a):
        H[j].add(a)
    return H, T, originals, families


def coloring(G, k, fixed=None, node_limit=2000000):
    colors = [-1] * len(G)
    for v, c in (fixed or {}).items():
        colors[v] = c
    assert all(colors[u] < 0 or colors[v] < 0 or colors[u] != colors[v]
               for u, row in enumerate(G) for v in row)
    nodes = 0

    def search():
        nonlocal nodes
        nodes += 1
        if nodes > node_limit:
            raise TimeoutError
        pending = [v for v, c in enumerate(colors) if c < 0]
        if not pending:
            return colors.copy()
        used = {colors[v] for v in range(len(G)) if colors[v] >= 0}
        v = max(pending, key=lambda x: (len({colors[y] for y in G[x]
                                          if colors[y] >= 0}), len(G[x])))
        forbidden = {colors[y] for y in G[v] if colors[y] >= 0}
        new_used = False
        for c in range(k):
            if c in forbidden:
                continue
            # Unused colors are interchangeable, including with a fixed apex.
            if c not in used:
                if new_used:
                    continue
                new_used = True
            colors[v] = c
            answer = search()
            if answer is not None:
                return answer
            colors[v] = -1
        return None

    try:
        answer = search()
        return {"status": "colorable" if answer is not None else "not_colorable",
                "colors": answer, "nodes": nodes}
    except TimeoutError:
        return {"status": "resource_limit", "nodes": nodes}


def main():
    rows = []
    for n in range(5, 20, 2):
        G = [{(v - 1) % n, (v + 1) % n} for v in range(n)]
        for d in range(2, n // 2 + 1):
            S = {0, d}
            H, T, originals, families = partial_clone(G, S)
            common = sorted(G[0] & G[d])
            premise = any(v in T for u in T for v in G[u])
            result = coloring(H, 3, {len(H) - 1: 0})
            if result["status"] == "colorable":
                c = result["colors"]
                assert all(c[u] != c[v] for u, row in enumerate(H) for v in row)
            rows.append({"cycle_order": n, "S": sorted(S), "T": sorted(T),
                         "common_neighbors": common,
                         "nonextension_premise": premise, **result})
    report = {"scope": "Exact cycle probes, not a universal theorem.",
              "rows": rows,
              "common_neighbor_counterexamples": [r for r in rows
                  if r["common_neighbors"] and r["nonextension_premise"]
                  and r["status"] == "colorable"]}
    out = Path(__file__).with_name("partial_clone_hypothesis_probe.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    for r in rows:
        print(r["cycle_order"], r["S"], "common=" + str(r["common_neighbors"]),
              "premise=" + str(r["nonextension_premise"]), r["status"], r["nodes"])


if __name__ == "__main__":
    main()
