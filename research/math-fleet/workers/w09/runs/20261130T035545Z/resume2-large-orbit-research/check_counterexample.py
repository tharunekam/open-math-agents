"""Independent finite checks only; no Lean or external group package is used."""
from pathlib import Path
import hashlib
import itertools
import json
import math

ROOT = Path(__file__).resolve().parent
S3 = tuple(itertools.permutations(range(3)))
ONE = (0, 1, 2)
def mul(a, b):
    return tuple(a[b[i]] for i in range(3))
def inv(a):
    return tuple(a.index(i) for i in range(3))
def closure(generators):
    found = {ONE, *generators}
    while True:
        grown = found | {mul(a, b) for a in found for b in found}
        if grown == found:
            return found
        found = grown

t = (1, 0, 2)
conjugates = {mul(mul(g, t), inv(g)) for g in S3}
ordinary = closure([t])
normal = closure(conjugates)
commutators = {mul(mul(mul(a, b), inv(a)), inv(b)) for a in S3 for b in S3}
derived = closure(commutators)
second = closure({mul(mul(mul(a, b), inv(a)), inv(b)) for a in derived for b in derived})
singleton_sizes = sorted(len(closure([g])) for g in S3)
pair = next((a, b) for a, b in itertools.combinations(S3, 2) if len(closure([a, b])) == 6)
assert len(ordinary) == 2 and len(normal) == 6
assert max(singleton_sizes) == 3 and len(closure(pair)) == 6
assert len(derived) == 3 and len(second) == 1

# Exact coefficient comparison, not a finite sample used as an infinite proof.
def expand_shift_power(a, power):
    return [math.comb(power, i) * a ** (power - i) for i in range(power + 1)]
fourth = expand_shift_power(3, 4)
cubic = expand_shift_power(4, 3) + [0]
coefficients = [a - b for a, b in zip(fourth, cubic)]
assert coefficients == [17, 60, 42, 11, 1]
small = [{'m': m, 'lhs': (m + 1) ** 3, 'rhs': 64 * 2 ** (m - 1)} for m in (1, 2)]
assert all(row['lhs'] <= row['rhs'] for row in small)
assert 64 + 3 * 256 // 4 == 256
assert (32 * 256) ** 2 == 67108864

report = {
    'status': 'finite_group_and_exact_polynomial_checks_only',
    's3': {
        'order': 6, 'transposition': t,
        'ordinary_singleton_closure_order': len(ordinary),
        'normal_closure_order': len(normal),
        'all_singleton_closure_orders': singleton_sizes,
        'ordinary_generating_pair': pair,
        'derived_orders': [6, len(derived), len(second)],
        'normal_generator_count': 1, 'ordinary_generator_count': 2
    },
    'arithmetic': {
        'identity': '(t+3)^4-(t+4)^3 = t^4+11*t^3+42*t^2+60*t+17',
        'coefficients_ascending': coefficients,
        'cubic_bound_small_cases': small,
        'recurrence_constant': 256,
        'threshold_power_exponent': 67108864,
        'full_recurrence': 'mathematical derivation in RESEARCH.md, not a numerical sampling claim'
    },
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'lean_compilation_run': False,
    'kernel_checked': False,
    'external_calls': False
}
(ROOT / 'CHECKS.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
