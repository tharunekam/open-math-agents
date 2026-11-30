#!/usr/bin/env python3
"""Independent exact review; imports none of the author's Python modules."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json

parser = ArgumentParser()
parser.add_argument('--packet', type=Path, required=True)
parser.add_argument('--frozen-root', type=Path, required=True)
parser.add_argument('--receipt', type=Path)
args = parser.parse_args()
source = args.packet / 'FOUR_PRIME_DYADIC_CERTIFICATE.json'
raw = source.read_bytes()
cert = json.loads(raw)
checks = Counter()
for name, expected in cert['dependency_sha256'].items():
    assert sha256((args.frozen_root / name).read_bytes()).hexdigest() == expected, name
    checks['frozen_dependencies'] += 1

@lru_cache(None)
def core(primes):
    """Newton recurrence from Ramanujan sums, then exact series division.

    log(Phi_D)=-sum_j c_D(j)x^j/j, with c_D(j) the product of
    (p-1) for p|j and -1 otherwise, since D is squarefree.
    """
    D = prod(primes)
    degree = prod(p - 1 for p in primes)
    ramanujan = [0] + [prod(p-1 if j % p == 0 else -1 for p in primes)
                         for j in range(1, degree + 1)]
    poly = [1]
    for n in range(1, degree + 1):
        value = -sum(ramanujan[j] * poly[n-j] for j in range(1, n+1))
        assert value % n == 0
        poly.append(value // n)
    assert poly[-1] == 1
    period = [1]
    nonzero = [(j, value) for j, value in enumerate(poly) if j and value]
    for n in range(1, D):
        period.append(-sum(value * period[n-j] for j, value in nonzero if j <= n))
    # Verify the finite polynomial identity Phi_D * period = 1 - x^D.
    convolution = [0] * (len(poly) + len(period) - 1)
    for i, a in enumerate(poly):
        if a:
            for j, b in enumerate(period):
                if b:
                    convolution[i+j] += a*b
    assert convolution[0] == 1 and convolution[D] == -1
    assert all(v == 0 for i, v in enumerate(convolution) if i not in (0, D))
    checks['newton_polynomials'] += 1
    checks['reciprocal_period_identities'] += 1
    return D, poly, period

def twice_h(primes, k):
    D, poly, period = core(primes)
    return (poly[k] if k < len(poly) else 0) + period[k % D]

def numerator(primes, t, k):
    # Direct weighted sum, rather than the author's update between t values.
    return (3 * (2**t) * twice_h(primes, 2**t * k)
            - twice_h(primes, k)
            + sum(2**j * twice_h(primes, 2**j * k) for j in range(1, t)))

@lru_cache(None)
def minima(primes, t):
    D = prod(primes)
    values, counts = {}, Counter()
    for k in range(1, 3*D+1, 2):
        key = tuple(p for p in primes if k % p != 0)
        pair = numerator(primes, t, k), k
        values[key] = min(values.get(key, pair), pair)
        counts[key] += 1
    assert len(values) == 2**len(primes)
    return values, counts

core_records = {row['modulus']: row for row in cert['core_records']}
for D, row in core_records.items():
    D2, poly, period = core(tuple(row['primes']))
    assert D == D2 and len(poly)-1 == row['degree']
    payload = json.dumps({'cyclotomic_coefficients': poly, 'inverse_period': period},
                         sort_keys=True, separators=(',', ':')).encode()
    assert sha256(payload).hexdigest() == row['arrays_sha256']
    checks['independent_core_hash_matches'] += 1

def verify_case(row):
    ps, t = tuple(row['primes']), row['two_valuation']
    bounds = {}
    expected_rows = []
    for mask in range(1, 2**len(ps)):
        support = tuple(p for i, p in enumerate(ps) if mask & (1 << i))
        vals, counts = minima(support, t)
        for key, (num, witness) in vals.items():
            missing = sum(1 << i for i, p in enumerate(ps) if p in key)
            expected_rows.append([mask, missing, num, witness, counts[key]])
            bounds[mask, missing] = Q(num, 2**(t+2))
    assert sorted(expected_rows) == row['class_minima']
    checks['class_minima_with_witness_and_count'] += len(expected_rows)
    vertices = {}
    for states in product(range(3), repeat=len(ps)):
        value = Q(1) - Q(3, 2**(t+2))
        for mask in range(1, 2**len(ps)):
            present = [i for i in range(len(ps)) if mask & (1 << i)]
            if any(states[i] == 0 for i in present):
                continue
            missing = sum(1 << i for i in present if states[i] == 1)
            denom = prod(ps[i] if states[i] == 1 else ps[i]-1 for i in present)
            value += bounds[mask, missing] / denom
        vertices[states] = value
    assert vertices == {tuple(s): Q(a, b) for s, a, b in row['vertices']}
    assert min(vertices.values()) == Q(row['raw_minimum'])
    checks['exact_product_vertices'] += len(vertices)
    return vertices

base_bounds = {}
for row in cert['base_357_envelopes']:
    vertices = verify_case(row)
    t = row['two_valuation']
    base_bounds[t] = Q(3, 20) if t == 1 else min(vertices.values())
    assert base_bounds[t] == Q(row['proved_lower_bound'])

# Independently recompute the complete correlated base, including m=1.
base_supports = [tuple(p for i,p in enumerate((3,5,7)) if mask & (1 << i))
                 for mask in range(1, 8)]
base_candidates = []
for k in range(1, 316, 2):
    if gcd(k, 105) != 1:
        continue
    value = Q(3, 4) if k == 1 else Q(5, 8)
    value += sum((Q(numerator(ps, 1, k), 8*prod(ps)) for ps in base_supports), Q(0))
    base_candidates.append((value, k))
assert len(base_candidates) == 72 and min(base_candidates) == (Q(13,60),53)
checks['correlated_base_degrees'] = len(base_candidates)

delta = Q(29,327040)
finite_min = []
for row in cert['finite_four_prime_cases']:
    values = verify_case(row)
    r, t = row['r'], row['two_valuation']
    if t != 1:
        lower = min(values.values())
    else:
        repair = row['repair']
        outside = min(v for states,v in values.items() if states[:3] != (1,1,1))
        assert outside == Q(repair['outside_BBB_line_minimum'])
        restricted = []
        for endpoint in repair['restricted_endpoints']:
            p, last = endpoint['restricted_prime'], endpoint['fourth_state']
            i = (3,5,7).index(p)
            edge = (1,1,1,last)
            inner = list(edge)
            inner[i] = 2
            new = (values[edge] + (p-1)*values[tuple(inner)]) / p
            assert values[edge] == Q(endpoint['boundary_value'])
            assert values[tuple(inner)] == Q(endpoint['interior_value'])
            assert new == Q(endpoint['restricted_value'])
            restricted.append(new)
        checks['restricted_mass_endpoints'] += len(restricted)
        coupled, counts = {}, Counter()
        for k in range(1,315*r+1,2):
            if gcd(k,105) != 1:
                continue
            cls = int(k % r != 0)
            val = sum((Q(numerator(ps+(r,),1,k), 8*prod(ps))
                       for ps in [()] + base_supports), Q(0))
            pair = val,k
            coupled[cls] = min(coupled.get(cls,pair),pair)
            counts[cls] += 1
        for clsrow in repair['correlated_block']['classes']:
            cls = clsrow['r_boundary']
            assert coupled[cls] == (Q(clsrow['minimum']),clsrow['witness_odd_k'])
            assert coupled[cls][0]*840 == clsrow['numerator']
            assert counts[cls] == clsrow['candidate_count']
        endpoints = [Q(13,60), Q(13,60)+coupled[0][0]/(r-1), Q(13,60)+coupled[1][0]/r]
        assert endpoints == list(map(Q,repair['correlated_block']['three_mass_vertices']))
        lower = min(outside,*restricted,*endpoints)
        assert lower == Q(repair['corrected_lower_bound'])
        checks['correlated_r_classes'] += 2
        checks['correlated_r_degrees'] += sum(counts.values())
    assert lower == Q(row['proved_lower_bound']) and lower >= delta
    finite_min.append((lower,t,r))

assert len(finite_min) == 37
assert min(x[0] for x in finite_min if x[1] == 1) == Q(113,76440)
assert min(x[0] for x in finite_min if x[1] > 1) == Q(1,20)
expected_pairs = set()
for row in cert['large_prime_ranges']:
    t = row['two_valuation']
    beta = base_bounds[t]
    alpha = 2-Q(1,2**(t+1))
    budget = alpha*Q(131,48)
    threshold = row['large_r_threshold']
    assert row['base_lower'] == str(beta)
    assert row['absolute_weight_sum'] == str(alpha)
    assert beta-budget/(threshold-1) == Q(row['large_r_lower_bound']) >= delta
    ps = [p for p in range(11,threshold) if all(p % j for j in range(2,isqrt(p)+1))]
    assert ps == row['finite_r']
    assert all(beta-budget/(p-1) < delta for p in ps)
    expected_pairs.update((t,p) for p in ps)
assert expected_pairs == {(t,r) for _,t,r in finite_min}
L,U = Q(29,163520),Q(731,480)
assert Q(5,4)+Q(131,48*10) == U
tail = (2-Q(1,4096))*L-U/8192
assert tail == Q(84769,502333440) > delta == L/2
checks['large_prime_ranges'] = 11
checks['large_dyadic_tail'] = 1
assert source.read_bytes() == raw
result = {
    'status':'PASS_EXACT_INDEPENDENT_ARITHMETIC_NOT_LEAN',
    'certificate_sha256':sha256(raw).hexdigest(),
    'reviewer_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
    'construction':'Ramanujan/Newton polynomial recurrence, separate reciprocal series division, finite inverse identity; no author Python imports',
    'checks':dict(checks),
    'uniform_lower_bound':str(delta),
    't1_finite_minimum':'113/76440',
    'other_finite_minimum':'1/20',
    'scope':'Independent arithmetic and exact identity audit. The accompanying review must separately assess the universal mathematical case exhaustion. No Lean or catalogue acceptance.',
}
if args.receipt:
    args.receipt.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result))
