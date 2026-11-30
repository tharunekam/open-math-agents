"""Exact independent-neighborhood clone cover for the Mycielskian of C5."""
from itertools import combinations


def mycielski_cycle_five():
    neighbors = [set() for _ in range(11)]
    def add(u, v):
        neighbors[u].add(v)
        neighbors[v].add(u)
    for u in range(5):
        v = (u + 1) % 5
        add(u, v)
        add(u, v + 5)
        add(v, u + 5)
        add(u + 5, 10)
    return neighbors


def maximal_independent_sets(neighbors):
    n = len(neighbors)
    result = []
    for mask in range(1, 1 << n):
        vertices = tuple(i for i in range(n) if mask >> i & 1)
        if any(v in neighbors[u] for u, v in combinations(vertices, 2)):
            continue
        if all(v in vertices or neighbors[v].intersection(vertices) for v in range(n)):
            result.append(vertices)
    return result


def canonical_colorings(neighbors, k):
    n = len(neighbors)
    filling = []
    def extend(used):
        if len(filling) == n:
            if used == k:
                yield tuple(filling)
            return
        u = len(filling)
        for color in range(min(k, used + 1)):
            if any(v < u and filling[v] == color for v in neighbors[u]):
                continue
            filling.append(color)
            yield from extend(max(used, color + 1))
            filling.pop()
    yield from extend(0)


def cover_requirements(colorings, sets, k):
    masks = set()
    for color in colorings:
        palettes = [sum(1 << c for c in {color[v] for v in independent}) for independent in sets]
        for apex in range(k):
            required = ((1 << k) - 1) ^ (1 << apex)
            mask = sum(1 << i for i, palette in enumerate(palettes) if palette & required == required)
            assert mask
            masks.add(mask)
    # If A is contained in B, hitting A already hits B.
    minimal = [mask for mask in masks if not any(other != mask and other & mask == other for other in masks)]
    return minimal, len(masks)


def smallest_cover(requirements, n):
    for size in range(1, n + 1):
        for selected in combinations(range(n), size):
            mask = sum(1 << i for i in selected)
            if all(mask & required for required in requirements):
                return selected
    raise ArithmeticError('No solution')


if __name__ == '__main__':
    graph = mycielski_cycle_five()
    independent = maximal_independent_sets(graph)
    colors = list(canonical_colorings(graph, 4))
    minimal, distinct = cover_requirements(colors, independent, 4)
    selected = smallest_cover(minimal, len(independent))
    print('graph', len(graph), sum(map(len, graph)) // 2)
    print('canonical colorings', len(colors), 'maximal independent sets', len(independent))
    print('distinct requirements', distinct, 'minimal requirements', len(minimal))
    print('minimum clone count', len(selected))
    print('selected maximal independent neighborhoods', [independent[i] for i in selected])
