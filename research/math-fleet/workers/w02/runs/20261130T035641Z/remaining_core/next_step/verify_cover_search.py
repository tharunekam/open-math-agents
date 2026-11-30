"""Reproduce the orbit enumeration and the small lower certificate, with only stdlib."""
from functools import lru_cache
from itertools import combinations
from clone_cover import (canonical_colorings, cover_requirements, maximal_independent_sets,
                         mycielski_cycle_five, smallest_cover)
from pathlib import Path
import json


def extension_representatives(base):
    def perm(v, rotation, sign):
        if v == 10:
            return v
        return 5 * (v // 5) + (rotation + sign * (v % 5)) % 5
    representatives = set()
    for mask in range(1 << len(base)):
        block = tuple(v for v in range(len(base)) if (mask >> v) & 1)
        if any(y in base[x] for x, y in combinations(block, 2)):
            continue
        orbit = [tuple(sorted(perm(v, r, sign) for v in block)) for r in range(5) for sign in (-1, 1)]
        representatives.add(min(orbit))
    return sorted(representatives)


def optimum(masks):
    @lru_cache(None)
    def solve(remaining):
        if not remaining:
            return 0
        small = min(remaining, key=int.bit_count)
        choices = [1 << i for i in range(small.bit_length()) if (small >> i) & 1]
        return 1 + min(solve(tuple(m for m in remaining if not m & choice)) for choice in choices)
    return solve(tuple(sorted(masks)))


def cover_certificate():
    base = mycielski_cycle_five()
    sets = maximal_independent_sets(base)
    cases = [
        ((0,1,2,0,1,3,1,3,0,1,2), 1, {(0,2,5,7)}),
        ((0,1,2,0,1,0,1,2,0,1,3), 1, {(0,2,10)}),
        ((0,1,0,1,2,0,2,0,1,2,3), 3, {(3,5,6,8), (5,6,7,8,9)})]
    for color, apex, expected in cases:
        assert all(color[u] != color[v] for u,row in enumerate(base) for v in row)
        others = set(range(4)) - {apex}
        viable = {s for s in sets if others <= {color[v] for v in s}}
        assert viable == expected
    originals = {tuple(sorted(base[v])) for v in range(5)}
    clones = {tuple(sorted(base[v])) for v in range(5,10)}
    assert tuple(sorted(cases[0][2].copy().pop())) in originals
    assert tuple(sorted(cases[1][2].copy().pop())) in clones
    assert len(originals | clones) == 10
    assert (originals | clones).isdisjoint(cases[2][2])
    print('Three explicit colorings, with rotations, force at least eleven clones.')


if __name__ == '__main__':
    cover_certificate()
    witness = json.loads(Path(__file__).with_name('witness_22.json').read_text())
    base = mycielski_cycle_five()
    reps = extension_representatives(base)
    assert len(reps) == 20
    results = []
    for block in reps:
        graph = [row.copy() for row in base] + [set(block)]
        for v in block:
            graph[v].add(11)
        sets = maximal_independent_sets(graph)
        colors = list(canonical_colorings(graph, 4))
        masks, _ = cover_requirements(colors, sets, 4)
        n = optimum(masks)
        results.append((block,n))
        if block == (5,7):
            expected = tuple(tuple(s) for s in witness['clone_neighborhoods'])
            stored = [sets.index(s) for s in expected]
            selected_mask = sum(1 << i for i in stored)
            assert all(m & selected_mask for m in masks)
            assert len(stored) == n == 9
    assert [block for block,n in results if n == 9] == [(5,7)]
    assert all(n >= 9 for _,n in results)
    print('optimum over the 20 one-vertex extensions up to dihedral symmetry:')
    for block, n in results:
        print(f'{str(block):24s} {n}')
