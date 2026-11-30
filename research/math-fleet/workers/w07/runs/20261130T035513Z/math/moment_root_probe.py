#!/usr/bin/env python3
"""Reproduce the exact-root-count experiment on existing moment probe data.

This is the code already executed inline in the session, preserved as a file.
It does not enlarge the original n<=30 data and stops at the first failure.
"""
import json
from pathlib import Path
import sympy as sp

base = Path(__file__).resolve().parent
rows = json.loads((base / 'moment_sign_probe.json').read_text())['rows']
z = sp.Symbol('z')
out = []
for row in rows:
    poly = sp.Poly(sum(sp.Rational(c) * z ** (int(r) // 2 - 1)
                       for r, c in row['groups'].items()), z)
    negative = poly.count_roots(-sp.oo, 0)
    out.append({'n': row['n'], 'degree': poly.degree(),
                'negative_real_roots': int(negative),
                'polynomial': str(poly.as_expr())})
    if negative != poly.degree():
        print(out[-1])
        break
else:
    print('All checked polynomials have all roots on negative real axis.')
(base / 'moment_root_probe.json').write_text(json.dumps({
    'hypothesis': 'E_n(sqrt(z))/z is real-rooted with only negative roots',
    'rows': out,
    'status': 'refuted' if out[-1]['negative_real_roots'] != out[-1]['degree']
              else 'not_refuted_in_available_data',
    'method': 'exact SymPy polynomial real-root counting; existing n<=30 data only',
}, indent=2) + '\n')
