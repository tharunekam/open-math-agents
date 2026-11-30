"""Reproduce one reported same-repository counterexample, with exact arithmetic.

This checks only n=106. It compares the frozen w07 closed local formula with
the direct finite sum of prime-power Ramanujan values at every partition.
It does not test or refute the sign of the complete cyclotomic average.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import importlib.util
import json

source = Path(__file__).with_name('fourth_order_probe.py')
spec = importlib.util.spec_from_file_location('w07_frozen_fourth_order', source)
frozen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(frozen)

def prime_power_ramanujan(p, exponent, k):
    if exponent == 0:
        return 1
    if k % (p ** exponent) == 0:
        return (p - 1) * p ** (exponent - 1)
    if k % (p ** (exponent - 1)) == 0:
        return -(p ** (exponent - 1))
    return 0

def direct_moment(n, parts):
    value = Fraction(1)
    for p in set().union(*(frozen.FACTORS[j].keys() for j in parts)):
        max_exponent = frozen.FACTORS[n].get(p, 0) + 1
        local = sum((Fraction(prod(prime_power_ramanujan(p, v, j) for j in parts), p ** v)
                     for v in range(max_exponent + 1)), Fraction(0))
        value *= local / Fraction(p + 1, p)
    return value

def main():
    n = 106
    count = negative_count = 0
    positive = negative = Fraction(0)
    smallest = None
    for parts in frozen.length_four_partitions(n):
        direct = direct_moment(n, parts)
        assert direct == frozen.fourth_moment(parts), parts
        z = prod(parts) * prod(factorial(m) for m in Counter(parts).values())
        term = direct / z
        count += 1
        if term < 0:
            negative += term
            negative_count += 1
            if smallest is None or term < smallest[1]:
                smallest = (parts, term)
        else:
            positive += term
    assert count == frozen.length_four_count(n)
    result = {
        'n': n, 'order': 4, 'partition_count': count,
        'negative_partition_count': negative_count,
        'positive_subtotal': str(positive), 'negative_subtotal': str(negative),
        'E_4_106': str(positive + negative), 'strictly_negative': positive + negative < 0,
        'most_negative_partition': list(smallest[0]), 'most_negative_term': str(smallest[1]),
        'closed_local_formula_matches_direct_prime_power_sum_at_every_partition': True,
        'independent_partition_count': count,
        'frozen_formula_source_sha256': sha256(source.read_bytes()).hexdigest(),
        'reproduction_source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': ('Refutes componentwise positivity of all even logarithmic orders. '
                  'Does not refute full nonnegativity, which sums every even order.'),
        'lean_checked': False,
    }
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
