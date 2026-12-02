"""Recover a Gaussian Fermat–Catalan witness from a point on a Klein quartic.

Requires Python and SymPy. All operations use exact polynomial or integer arithmetic.
The defining quartic and covariants follow Poonen, Schaefer and Stoll,
“Twists of X(7) and primitive solutions to x²+y³=z⁷”, Sections 7.1–7.3.
"""
from itertools import permutations
from math import gcd
from sympy import Poly, QQ, Rational, integer_nthroot, symbols

x, y, z = variables = symbols('x y z')
point = {x: 4, y: -20, z: 1}
a, b = -30, 272
F = Poly(a*x**4 + 7*b*x**3*z + 3*x**2*y**2 - 3*a*a*x**2*z**2
         - 6*b*x*y*z**2 - 5*a*b*x*z**3 + 2*y**3*z + 3*a*y*y*z*z
         + 2*a*a*y*z**3 - 4*b*b*z**4, *variables, domain=QQ)
assert F.eval(point) == 0


def determinant(rows):
    n = len(rows)
    result = Poly(0, *variables, domain=QQ)
    for order in permutations(range(n)):
        inversions = sum(order[i] > order[j] for i in range(n) for j in range(i+1, n))
        term = (-1)**inversions * rows[0][order[0]]
        for i in range(1, n):
            term *= rows[i][order[i]]
        result += term
    return result


def gradient(poly):
    return [poly.diff(t) for t in variables]


def exact_root(value, exponent):
    root, exact = integer_nthroot(value, exponent)
    assert exact
    return int(root)


dF = gradient(F)
H = [gradient(component) for component in dF]
psi6 = determinant(H).mul_ground(Rational(-1, 54))
d6 = gradient(psi6)
bordered = [row + [entry] for row, entry in zip(H, d6)]
bordered.append(d6 + [Poly(0, *variables, domain=QQ)])
psi14 = determinant(bordered).mul_ground(Rational(1, 9))
psi21 = determinant([dF, d6, gradient(psi14)]).mul_ground(Rational(1, 14))
h14, h21 = int(psi14.eval(point)), int(psi21.eval(point))
assert h14 == 41824692406854600798738170511360
assert h21 == 147297388626703519861530784329575345945164382208
common = gcd(h14**3, h21**2)
assert common == 2**69 * 3**90
large_cube, twice_square = h14**3 // common, h21**2 // common
u = exact_root(large_cube - twice_square, 7)
assert twice_square % 2 == 0
v = exact_root(twice_square // 2, 2)
w = exact_root(large_cube, 3)
assert (u, v, w) == (26823, 1451071247740792, 24216156455)
assert u**7 + 2*v**2 == w**3
norms = (u**2, 2*v**2, w**2)
assert all(gcd(a,b)==1 for a,b in ((norms[0],norms[1]),(norms[0],norms[2]),(norms[1],norms[2])))
print(f'({u}i)^7 + ({v} - {v}i)^2 = ({w}i)^3')
