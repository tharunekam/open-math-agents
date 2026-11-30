"""Independent proof checker. It uses no integer optimizer or graph library."""
import hashlib
import json
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
raw = (here.parent / 'next_step' / 'witness_22.json').read_bytes()
data = json.loads(raw)
packing = json.loads((here / 'W22_PACKING.json').read_text())
assert hashlib.sha256(raw).hexdigest() == packing['graph_sha256']
n = data['vertices']
adj = [0] * n
for x,y in data['edges']:
    adj[x] |= 1 << y
    adj[y] |= 1 << x


def maximal_independent(members, remaining):
    if not remaining:
        # Test that every unchosen point has some neighbour in the chosen set.
        if all((members >> i) & 1 or adj[i] & members for i in range(n)):
            yield members
        return
    bit = remaining & -remaining
    v = bit.bit_length() - 1
    yield from maximal_independent(members | bit, (remaining ^ bit) & ~adj[v])
    yield from maximal_independent(members, remaining ^ bit)


independent = list(maximal_independent(0, (1 << n) - 1))
assert len(independent) == len(set(independent)) == 81
families = []
for c in packing['colorings']:
    assert len(c) == n and set(c) == set(range(5))
    assert all(c[x] != c[y] for x,y in data['edges'])
    need = set(range(5)) - {packing['apex_color']}
    eligible = {b for b in independent if need <= {c[i] for i in range(n) if b >> i & 1}}
    assert eligible and all(not (eligible & old) for old in families)
    families.append(eligible)
assert len(families) == n == 22
print('22 disjoint nonempty palettes among the 81 maximal independent vertex sets.')
print('Family sizes:', sorted(map(len, families)))
