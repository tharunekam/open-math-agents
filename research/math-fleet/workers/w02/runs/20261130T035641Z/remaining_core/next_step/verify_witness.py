"""Verify the explicit labeled graph directly, without the clone-cover search."""
import json
from pathlib import Path


def graph_from_edges(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def search_colorings(graph, k, count_all=False):
    """Dynamic vertex order and labeled colors. No quotient by color symmetry."""
    colors = [-1] * len(graph)
    first = None
    visited = 0

    def search(remaining):
        nonlocal first, visited
        visited += 1
        if not remaining:
            if first is None:
                first = colors.copy()
            return 1
        available = {v: set(range(k)) - {colors[w] for w in graph[v]} for v in remaining}
        v = min(remaining, key=lambda w: (len(available[w]), -len(graph[w]), w))
        count = 0
        for c in sorted(available[v]):
            colors[v] = c
            count += search(remaining - {v})
            colors[v] = -1
            if count and not count_all:
                return count
        return count

    result = search(set(range(len(graph))))
    return result, first, visited


def maximal_independent_sets(graph):
    # Include/exclude vertices in a clique of the complement with the
    # Bron-Kerbosch earlier-candidate set to emit maximal cliques only.
    vertices = set(range(len(graph)))
    complement = {v: vertices - graph[v] - {v} for v in vertices}
    def extend(chosen, candidates, earlier):
        if not candidates and not earlier:
            yield tuple(sorted(chosen))
        while candidates:
            v = min(candidates)
            yield from extend(chosen | {v}, candidates & complement[v], earlier & complement[v])
            candidates.remove(v)
            earlier.add(v)
    return set(extend(set(), vertices.copy(), set()))


def verify():
    witness = json.loads(Path(__file__).with_name('witness_22.json').read_text())
    graph = graph_from_edges(witness['vertices'], witness['edges'])
    assert len(graph) == 22 and all(not (graph[u] & graph[v]) for u,v in witness['edges'])
    coloring = witness['five_coloring']
    assert len(coloring) == 22 and set(coloring) == set(range(5))
    assert all(coloring[u] != coloring[v] for u,v in witness['edges'])
    count4, _, visited = search_colorings(graph, 4)
    assert count4 == 0
    grotzsch = [neighbors & set(range(11)) for neighbors in graph[:11]]
    assert search_colorings(grotzsch, 3)[0] == 0
    assert search_colorings(grotzsch, 4, True)[0] == 12480
    assert len(maximal_independent_sets(grotzsch)) == 16
    base12 = [neighbors & set(range(12)) for neighbors in graph[:12]]
    assert search_colorings(base12, 4, True)[0] == 30096
    assert len(maximal_independent_sets(base12)) == 18
    print(f'22 vertices, {len(witness["edges"])} edges, zero triangles, explicit 5-coloring; '
          f'no 4-coloring ({visited} recursion nodes, all four labeled colors tried).')
    print('Independent checks: 11-vertex base 12480 labeled 4-colorings / 24 = 520, 16 maximal independent sets; '
          '12-vertex base 30096 / 24 = 1254, 18 maximal independent sets.')


if __name__ == '__main__':
    verify()
