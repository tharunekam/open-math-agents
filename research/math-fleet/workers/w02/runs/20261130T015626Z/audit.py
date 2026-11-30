from fractions import Fraction as F
from itertools import permutations

# A 2-factor can give a two-matching subpool with edge marginal <= 1/2,
# without giving that bound to the uniform distribution on ALL perfect matchings.
rows = ({0, 1, 2}, {0, 1}, {0, 2})
all_matchings = [p for p in permutations(range(3)) if all(p[i] in rows[i] for i in range(3))]
subpool = [(1, 0, 2), (2, 1, 0)]
assert all(p in all_matchings for p in subpool)
assert all(subpool[0][i] != subpool[1][i] for i in range(3))
edge = (1, 1)
frequency = lambda pool: F(sum(p[edge[0]] == edge[1] for p in pool), len(pool))
assert frequency(all_matchings) == F(2, 3)
assert frequency(subpool) == F(1, 2)
# For alpha*M >= 100, K = ceil(alpha*M/2) <= .51*alpha*M.
# Adding the large-cut threshold r <= .01*alpha*M stays below min degree.
assert F(1, 2) + F(1, 100) + F(1, 100) == F(52, 100) < F(99, 100)
# Room inequality coefficients after scaling by mu^2*p*n.
assert F(160, 10**10) + F(3, 10**16) < F(1, 400000)
print('all matchings:', all_matchings)
print('edge (1,1) marginals:', frequency(all_matchings), frequency(subpool))
print('factor-degree and potential-room coefficient checks passed (exact rational arithmetic)')
