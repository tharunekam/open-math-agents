"""Exact homogeneous-coordinate verification, independent of the proposed manuscript."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd
from random import Random
import json


def primitive(*coordinates):
    scale = reduce(gcd, coordinates)
    return tuple(v // scale for v in coordinates)


def product(z, w):
    x, y = z
    u, v = w
    return primitive(x*u-y*v, x*v+y*u)


def conjugate(z):
    return z[0], -z[1]


def difference(p, q):
    x, y, w = p
    a, b, c = q
    return x*c-a*w, y*c-b*w


def squared_length_numerator(p, q):
    x, y = difference(p,q)
    return x*x+y*y


def triple(p, q, r):
    return (p[0]*(q[1]*r[2]-q[2]*r[1]) - p[1]*(q[0]*r[2]-q[2]*r[0])
            + p[2]*(q[0]*r[1]-q[1]*r[0]))


def lifted(p):
    x, y, w = p
    return x*w, y*w, x*x+y*y, w*w


def circle(p, q, r):
    rows = list(map(lifted, (p,q,r)))
    return tuple((-1)**j * triple(*(v[:j]+v[j+1:] for v in rows)) for j in range(4))


def point_on_ray(slope, scale):
    # Pull the parameter t=scale*(u+iv) back by the inverse of t=z/(z-1).
    u, v = slope[0]*scale, slope[1]*scale
    return primitive(u*(u-1)+v*v, -v, (u-1)**2+v*v)


def configuration(slopes):
    # Deterministic integer trial scales give one witness on each required angle locus.
    rng = Random(8272026)
    pts = [(0,0,1), (1,0,1)]
    circles = []
    for slope in slopes:
        for _ in range(100):
            new = point_on_ray(slope, rng.randint(2,2000))
            if new in pts or any(triple(p,q,new)==0 for p,q in combinations(pts,2)):
                continue
            lens = lifted(new)
            if any(sum(x*y for x,y in zip(eq,lens))==0 for eq in circles):
                continue
            circles.extend(circle(p,q,new) for p,q in combinations(pts,2))
            pts.append(new)
            break
        else:
            raise AssertionError("ran out of distinct general-position choices")
    return pts


def radius_squared(i,j,k,points):
    p,q,r = (points[t] for t in (i,j,k))
    sides = squared_length_numerator(p,q)*squared_length_numerator(q,r)*squared_length_numerator(r,p)
    det = triple(p,q,r)*p[2]*q[2]*r[2]
    return Fraction(sides,4*det*det)


def analyze(points):
    verts = range(len(points))
    pairs = list(combinations(verts,2))
    w = {}
    for a,b in pairs:
        dist = difference(points[a],points[b])
        w[a,b] = w[b,a] = product(dist,dist)
    u = {a: reduce(product,(w[a,b] for b in verts if b!=a),(1,0)) for a in verts}
    D = {}
    for a,b in pairs:
        D[a,b] = D[b,a] = product(w[a,b], conjugate(product(u[a],u[b])))
    # Compute each punctured derivative directly and square its direction, eliminating
    # the sign of a real multiple. This bypasses the derivative quotient used in D.
    punctured = {}
    for c in verts:
        for a in verts:
            if a!=c:
                v = reduce(product,(difference(points[a],points[k]) for k in verts
                                    if k not in (a,c)),(1,0))
                punctured[c,a] = product(v,v)
    radii = {t:radius_squared(*t,points) for t in combinations(verts,3)}
    saturated = predicted = 0
    example = None
    cap = (len(points)-2)//2
    for a,b in pairs:
        classes = defaultdict(list)
        for c in verts:
            if c not in (a,b):
                classes[radii[tuple(sorted((a,b,c)))]].append(c)
        assert max(map(len,classes.values()))<=2
        two = sum(len(f)==2 for f in classes.values())
        candidates = [c for c in verts if c not in (a,b) and D[c,a]==D[c,b]]
        assert candidates == [c for c in verts if c not in (a,b) and punctured[c,a]==punctured[c,b]]
        assert len(candidates)<=1
        predicted += len(candidates)
        saturated += int(two==cap)
        if two==cap:
            assert candidates == [f[0] for f in classes.values() if len(f)==1]
        if (a,b)==(0,1):
            example = dict(repeated_radii=two,candidate_centers=candidates)
    budget = sum(sum(v*(v-1)//2 for v in Counter(D[c,a] for a in verts if a!=c).values())
                 for c in verts)
    assert budget==predicted and saturated<=budget<=len(pairs)
    return dict(points=len(points), chords=len(pairs), checked_noncollinear_triples=len(radii),
                checked_nonconcyclic_quadruples=len(list(combinations(verts,4))),
                saturated=saturated, predicted=predicted, anchor=example)


if __name__ == "__main__":
    sat = [value for j in range(1,18) for value in ((1,j),(1,-j))]+[(0,1)]
    first = analyze(configuration(sat))
    assert first['anchor']==dict(repeated_radii=17,candidate_centers=[36])
    directions=[(1,1),(1,2),(2,3)]
    inverse_product=conjugate(reduce(product,directions,(1,0)))
    nonsat=directions+[inverse_product,(0,1)]
    second=analyze(configuration(nonsat))
    assert second['anchor']==dict(repeated_radii=0,candidate_centers=[6])
    extra_pairs=[v for j in range(11,26) for v in ((1,j),(1,-j))]
    third=analyze(configuration(nonsat+extra_pairs))
    assert third['anchor']==dict(repeated_radii=15,candidate_centers=[6])
    print(json.dumps(dict(saturated_37=first,unsaturated_predicted_7=second,
                          unsaturated_predicted_37=third),indent=2))
