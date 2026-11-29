"""Exhaustive finite regression, not a theorem prover or Lean check."""
from fractions import Fraction
from itertools import product, combinations_with_replacement
import json

counts = dict(identity=0, active_jump=0, capped=0)
for n in range(5):
    for a in product(range(-2, 3), repeat=n):
        S = [0]
        for x in a:
            S.append(S[-1] + x)
        for u in combinations_with_replacement(range(4), n + 1):
            w = u[::-1]
            total = sum(w[i] * a[i] for i in range(n))
            assert total == w[n] * S[n] + sum((w[i]-w[i+1])*S[i+1] for i in range(n))
            counts['identity'] += 1
            active = {i+1 for i in range(n) if w[i] != w[i+1]} | {n}
            B = max((Fraction(abs(S[k]), k) for k in active if k), default=Fraction(0))
            assert abs(total) <= B * sum(w[:n])
            counts['active_jump'] += 1
            for m in range(n+1):
                B = max((Fraction(abs(S[k]), k) for k in range(max(1,m),n+1)), default=Fraction(0))
                C = max(map(abs, a[:m]), default=0)
                v = [w[max(i,m)] for i in range(n+1)]
                assert all(v[i] == v[i+1] for i in range(m))
                assert abs(sum(v[i]*a[i] for i in range(n))) <= B*sum(v[:n])
                assert abs(total) <= B*sum(w[:n]) + C*sum(w[:m])
                counts['capped'] += 1
print(json.dumps(counts, sort_keys=True))
