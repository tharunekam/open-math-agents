"""Exhaust all equality patterns of the ten triangle colours of a labelled 5-set."""

from itertools import combinations
from math import comb
import json


def colour_patterns(n):
    # Canonical colour indices ordered by first occurrence enumerate each set partition once.
    values = [0] * n

    def visit(k, maximum):
        if k == n:
            yield tuple(values)
            return
        for colour in range(maximum + 2):
            values[k] = colour
            yield from visit(k + 1, max(maximum, colour))

    yield from visit(1, 0)


if __name__ == "__main__":
    points = frozenset(range(5))
    triangles = list(map(frozenset, combinations(points, 3)))
    faces = [tuple(i for i, t in enumerate(triangles) if v not in t) for v in points]
    links = [tuple(i for i, t in enumerate(triangles) if v in t) for v in points]
    ordered_types = [(i, j, len(t & u)) for i, t in enumerate(triangles)
                     for j, u in enumerate(triangles) if i != j]
    totals = dict(patterns=0, rainbow=0, clean_nonrainbow=0, has_bad_four=0)
    for colours in colour_patterns(10):
        totals["patterns"] += 1
        d = sum(len({colours[i] for i in f}) < len(f) for f in faces)
        rainbow = len(set(colours)) == 10
        # Source E counts every clean set. The lower bound for E assumes no rainbow.
        clean = d == 0
        totals["rainbow" if rainbow else "clean_nonrainbow" if clean else "has_bad_four"] += 1
        c1 = sum(1 for i, j, k in ordered_types if k == 1 and colours[i] == colours[j])
        c2 = sum(1 for i, j, k in ordered_types if k == 2 and colours[i] == colours[j])
        e1 = sum(sum(colours[i] == colours[j] for j in link) - 1
                 for link in links for i in link)
        assert e1 == c1 + 2*c2
        assert c2 >= 2*d
        if not rainbow:
            assert c1 >= 2 * clean and e1 >= 2 * clean + 4*d
    assert totals["patterns"] == 115975
    assert comb(37,5) == 435897 and comb(37,3) == 7770
    assert 435897 - 46620 == 389277 and 2*389277 == 778554
    assert 2*25 - 4 == 46
    print(json.dumps(totals, sort_keys=True, indent=2))
