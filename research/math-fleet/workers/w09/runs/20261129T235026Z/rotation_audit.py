from itertools import product
from math import gcd, prod

# MSF strings are the reversals of Lean's little-endian lists. Reversal
# preserves the multiset of rotation values, the number of offsets, and periodicity.
for n in range(1, 12, 2):
    count = hits = maxh = 0
    for w in product((3, 5, 7, 9), repeat=n):
        s = ''.join(map(str, w))
        if any(s[i:] + s[:i] < s for i in range(1, n)):
            continue
        count += 1
        P = prod(w)
        M = 9 * P
        g = gcd(M, 10**n - 1)
        assert 9*n % g == 0
        offsets = [i for i in range(n) if int(s[i:] + s[:i]) % M == 0]
        hits += bool(offsets)
        maxh = max(maxh, len(offsets))
        limit = 1 if n*n*10**n <= P*P else 2
        primitive = all(s[i:] + s[:i] != s for i in range(1, n))
        assert len(offsets) <= limit and (not offsets or primitive), (s, offsets)
    print(n, count, hits, maxh, flush=True)
