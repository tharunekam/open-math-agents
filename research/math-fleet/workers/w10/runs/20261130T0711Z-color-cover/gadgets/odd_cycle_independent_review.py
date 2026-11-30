"""Independent ordinary finite check of the two-vertex odd-cycle transform.

This does not invoke Lean and does not assert the bare existential order bound.
"""

from itertools import combinations
from pathlib import Path
import hashlib
import json


def construct(n, S):
    old = [{(v - 1) % n, (v + 1) % n} for v in range(n)]
    T = set(range(n)) - S - set().union(*(old[v] for v in S))
    base = [row.copy() for row in old] + [S.copy()]
    for s in S:
        base[s].add(n)
    indices = sorted(set(range(n)) - S)
    family = [old[v] | ({n} if v in T else set()) for v in indices]
    output = [row.copy() for row in base]
    for I in family:
        clone = len(output)
        output.append(I.copy())
        for x in I:
            output[x].add(clone)
    apex = len(output)
    output.append(set(range(n + 1, apex)))
    for j in range(n + 1, apex):
        output[j].add(apex)
    return old, T, base, indices, family, output, apex


def three_coloring(adj):
    # Fixing the apex to zero loses no coloring under palette permutation.
    initial = [7] * len(adj)
    initial[-1] = 1

    def solve(domains):
        domains = domains.copy()
        todo = [v for v, mask in enumerate(domains) if mask.bit_count() == 1]
        done = set()
        while todo:
            v = todo.pop()
            if v in done:
                continue
            done.add(v)
            bit = domains[v]
            for w in adj[v]:
                if domains[w] & bit:
                    domains[w] &= ~bit
                    if not domains[w]:
                        return None
                    if domains[w].bit_count() == 1:
                        todo.append(w)
        open_vertices = [v for v, mask in enumerate(domains) if mask.bit_count() > 1]
        if not open_vertices:
            return [mask.bit_length() - 1 for mask in domains]
        v = min(open_vertices, key=lambda x: (domains[x].bit_count(), -len(adj[x])))
        mask = domains[v]
        while mask:
            bit = mask & -mask
            mask -= bit
            child = domains.copy()
            child[v] = bit
            answer = solve(child)
            if answer is not None:
                return answer
        return None

    return solve(initial)


def explicit_odd_three_coloring(n, S, indices, apex):
    starts = [s for s in S if (s + 3) % n in S]
    assert len(starts) == 1
    s = starts[0]
    t = (s + 3) % n
    colors = [None] * (apex + 1)
    colors[s] = colors[t] = 0
    colors[(s + 1) % n] = 1
    colors[(s + 2) % n] = 2
    for step in range(1, n - 3):
        colors[(t + step) % n] = 2 if step % 2 else 0
    colors[n] = 2
    for j, v in enumerate(indices, n + 1):
        colors[j] = 2 if v == (s + 2) % n else 1
    colors[apex] = 0
    return colors


def t_monochrome_extends(old, S, T):
    # The unique 1-coloring of T fixes it to zero.  Color each G-S path.
    colors = {x: 0 for x in T}
    for seed in sorted(set(range(len(old))) - S):
        if seed in colors:
            continue
        component = []
        todo = [seed]
        parity = {seed: 0}
        while todo:
            v = todo.pop()
            component.append(v)
            for w in old[v] - S:
                if w not in parity:
                    parity[w] = 1 - parity[v]
                    todo.append(w)
                else:
                    assert parity[w] != parity[v]
        fixed = {parity[v] for v in component if v in T}
        if len(fixed) > 1:
            return False
        shift = next(iter(fixed), 0)
        for v in component:
            colors[v] = parity[v] ^ shift
    return all(colors[v] != colors[w] for v in colors for w in old[v] - S)


rows = []
for n in range(5, 20, 2):
    for pair in combinations(range(n), 2):
        S = set(pair)
        p = pair[1] - pair[0]
        q = n - p
        if min(p, q) < 2:
            continue
        old, T, base, indices, family, output, apex = construct(n, S)
        assert len(output) == 2 * n
        assert all(w not in base[v] for I in family for v, w in combinations(I, 2))
        assert not any(output[v] & output[w] for v in range(len(output)) for w in output[v])
        answer = three_coloring(output)
        odd_arc = p if p % 2 else q
        expected = odd_arc == 3
        assert (answer is not None) == expected, (n, pair, p, q)
        if answer is not None:
            assert all(answer[v] != answer[w] for v in range(len(output)) for w in output[v])
            explicit = explicit_odd_three_coloring(n, S, indices, apex)
            assert all(explicit[v] != explicit[w] for v in range(len(output)) for w in output[v])
        t_independent = all(w not in old[v] for v, w in combinations(T, 2))
        assert t_independent == (max(p, q) <= 4)
        if t_independent:
            assert t_monochrome_extends(old, S, T)
        rows.append({"n": n, "S": list(pair), "arc_lengths": [p, q],
                     "output_chromatic_number": 3 if expected else 4,
                     "T_one_colorable": t_independent,
                     "nonextension_premise_holds": not t_independent,
                     "premise_holds_nonvacuously": False})

result = {
    "status": "passed",
    "ordinary_finite_check_only": True,
    "lean_verification_performed": False,
    "tested_cycle_orders": list(range(5, 20, 2)),
    "all_independent_pairs_and_rotations_included": True,
    "test_case_count": len(rows),
    "classification": "For every odd cycle order at least 5 and independent pair S, output chi=3 iff the odd S-S arc has length 3; otherwise chi=4.",
    "proof_review": [
        "A hypothetical three-coloring has distinct apex color a and new-original color d, since equality permits the standard original a-class recoloring of the odd cycle.",
        "For an odd arc length L at least 5, clones of T positions 2 through L-2 all take the third color b. Their original neighbors cover every internal position, which must therefore alternate a,d.",
        "If either internal endpoint takes a, its S endpoint takes b and its next internal neighbor takes d. Its clone then sees all three colors. Thus both internal endpoints take d, impossible for L-1 even internal vertices.",
        "When the odd arc has length 3, endpoints zero, odd-arc internals one and two, alternating two/zero on the even arc, new original two, apex zero, exceptional odd-arc clone two and every other clone one give a proper coloring.",
        "T is independent precisely when both arc lengths are at most 4, yielding unordered arc pairs (2,3) or (3,4). Then T is empty or a singleton and its unique one-coloring extends to two-color both components of G-S."
    ],
    "nonextension_scope": "The stated premise has no nonvacuous examples in this odd-cycle family. It holds vacuously iff max(p,q)>=5.",
    "failed_inputs_satisfying_stated_premise": "Exactly odd arc 3 and even arc at least 6, starting at C9.",
    "bare_existential_order_bound_refuted": False,
    "cases": rows,
}
out = Path(__file__).with_name("ODD_CYCLE_INDEPENDENT_REVIEW.json")
raw = (json.dumps(result, indent=2) + "\n").encode()
out.write_bytes(raw)
print(json.dumps({"filename": out.name, "bytes": len(raw),
                  "sha256": hashlib.sha256(raw).hexdigest(),
                  "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
                  "test_case_count": len(rows), "status": "passed"}))
