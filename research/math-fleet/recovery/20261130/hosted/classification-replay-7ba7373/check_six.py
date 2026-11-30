"""Exact check: six GP points with all four-faces bad have a special four-face.

The default run generates every case from scratch. It does not consume stored
candidate lists or invoke floating-point or numerical root finding.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import lcm
import json

import numpy as np
import sympy as sp
from sympy.polys.matrices.normalforms import smith_normal_decomp


class PointLabels:
    def __init__(self, n):
        self.labels = tuple(range(n))
        self.edges = tuple(combinations(self.labels, 2))
        self.fours = tuple(combinations(self.labels, 4))
        self.chords = [tuple(combinations(four, 2)) for four in self.fours]

        # Subtract the last edge direction from all directions. Every tested
        # relation has total coefficient zero, so that direction can be set to 0.
        self.dim = len(self.edges) - 1
        basis = np.vstack((np.eye(self.dim, dtype=object),
                           np.zeros((1, self.dim), dtype=object)))

        def edge(i, j):
            return basis[self.edges.index(tuple(sorted((i, j))))]

        self.events = []
        for four, choices in zip(self.fours, self.chords):
            vectors = []
            for i, j in choices:
                k, l = [k for k in four if k not in (i, j)]
                vectors.append(edge(i,k)+edge(i,l)-edge(j,k)-edge(j,l))
            self.events.append(vectors)

        self.gp = []
        for tri in combinations(self.labels, 3):
            for e, f in combinations(combinations(tri, 2), 2):
                self.gp.append(edge(*e)-edge(*f))
        for i, j, k, l in self.fours:
            opposite = [edge(i,j)+edge(k,l), edge(i,k)+edge(j,l),
                        edge(i,l)+edge(j,k)]
            self.gp.extend(a-b for a,b in combinations(opposite, 2))

        # A base-eight digit encodes the chosen chord on one four-set.
        # These exact bounded integer operations use at most 45 bits for n=6.
        self.image_digits = np.zeros((len(self.fours), 6, sp.factorial(n)),
                                     dtype=np.int64)
        for col, p in enumerate(permutations(self.labels)):
            for i, four in enumerate(self.fours):
                j = self.fours.index(tuple(sorted(p[v] for v in four)))
                for choice, edge_pair in enumerate(self.chords[i]):
                    dest = tuple(sorted(p[v] for v in edge_pair))
                    self.image_digits[i, choice, col] = self.chords[j].index(dest)*8**j

    def orbit(self, pattern):
        codes = sum(self.image_digits[j,k,:] for j,k in enumerate(pattern))
        return set(map(int, codes))

    def pattern(self, code):
        return tuple((code // 8**j) % 8 for j in range(len(self.fours)))

    def encode(self, pattern):
        return sum(k*8**j for j,k in enumerate(pattern))

    def matrix(self, pattern):
        rows = [vecs[choice] for vecs,choice in zip(self.events, pattern)]
        return np.array(rows, dtype=object).T

    def forbidden(self, pattern):
        extra = [vec for vecs,choice in zip(self.events, pattern)
                 for k,vec in enumerate(vecs) if k != choice]
        return np.array(self.gp+extra,dtype=object).T


def exact_smith(model, pattern):
    input_matrix = model.matrix(pattern)
    m = sp.Matrix(input_matrix)
    d, s, t = (x.to_Matrix() for x in smith_normal_decomp(m.to_DM()))
    assert s*m*t == d
    # Positive entries are conventional; signed diagonal entries work as well.
    diag = [int(d[i,i]) if i < min(d.shape) else 0 for i in range(model.dim)]
    assert all(d[i,j] == 0 for i in range(d.rows) for j in range(d.cols) if i != j)
    return input_matrix, diag, s, t


def first_forbidden(model, pattern, exhaustive_torsion=False):
    m, diag, s, t = exact_smith(model, pattern)
    forbid = model.forbidden(pattern)
    coordinates = np.asarray(s, dtype=object) @ forbid
    implied = np.ones(forbid.shape[1], dtype=bool)
    for row, div in zip(coordinates, diag):
        implied &= (row % abs(div) == 0) if div else (row == 0)
    indices = np.flatnonzero(implied)
    if len(indices):
        i = int(indices[0])
        witness = np.zeros(m.shape[1], dtype=object)
        for j, div in enumerate(diag):
            if div:
                witness[j] = coordinates[j,i] // div
        # Independently verify the particular rejection by direct multiplication
        # in Z: the forbidden vector is a sum of chosen tie vectors.
        assert np.array_equal(m @ np.asarray(t,dtype=object) @ witness, forbid[:,i])
        return ('gp' if i<len(model.gp) else 'extra'), None
    if not exhaustive_torsion:
        return 'open', None
    # In surviving cases actual completeness of the parameterization is needed.
    assert abs(s.det()) == abs(t.det()) == 1
    torsion = [j for j, d in enumerate(diag) if abs(d)>1]
    free = [j for j, d in enumerate(diag) if not d]
    order = lcm(*(abs(d) for d in diag if d))
    fixed = np.all(coordinates[free] == 0, axis=0)
    tor_matrix = coordinates[torsion][:,fixed]
    left = np.asarray(s,dtype=object)
    components = []
    for orbit in product(*(range(abs(diag[j])) for j in torsion)):
        phase = np.array([k*(order//abs(diag[j])) for k,j in zip(orbit,torsion)],
                         dtype=object)
        if np.any((phase @ tor_matrix) % order == 0):
            continue
        phases = list(map(int,(phase @ left[torsion]) % order))+[0]
        powers = [tuple(map(int,left[free,j])) for j in range(model.dim)]
        powers.append((0,)*len(free))
        components.append((phases,powers))
    return 'open', (order,components)


def no_repeated_completions(model, pattern):
    pairs = [tuple(v for v in four if v not in choices[choice])
             for four,choices,choice in zip(model.fours,model.chords,pattern)]
    return len(set(pairs)) == len(pairs)


def five_patterns(model):
    universe = {model.encode(p) for p in product(range(6),repeat=5)}
    representatives = []
    valid = set()
    while universe:
        pattern = model.pattern(min(universe))
        orbit = model.orbit(pattern)
        universe.difference_update(orbit)
        if not no_repeated_completions(model, pattern):
            continue
        if first_forbidden(model, pattern)[0] != 'open':
            continue
        representatives.append(pattern)
        valid.update(model.pattern(code) for code in orbit)
    return representatives, sorted(valid)


def extend(five_reps, valid, model):
    # A bitset denotes the currently viable five-patterns on each five-set.
    fives = tuple(combinations(model.labels,5))
    local_faces = [tuple(model.fours.index(t) for t in combinations(f,4))
                   for f in fives]
    incident = [[(k,indices.index(i)) for k,indices in enumerate(local_faces)
                 if i in indices] for i in range(15)]
    bits = [[sum(1<<idx for idx,p in enumerate(valid) if p[f]==choice)
             for choice in range(6)] for f in range(5)]
    accepted = set()

    def visit(states, fixed):
        best = None
        for i, current in enumerate(fixed):
            if current >= 0:
                continue
            options = [a for a in range(6)
                       if all(states[k] & bits[j][a] for k,j in incident[i])]
            if not options:
                return
            if best is None or len(options)<len(best[1]):
                best = i,options
            if len(options)==1:
                break
        if best is None:
            accepted.add(model.encode(fixed))
            return
        i,options = best
        for a in options:
            child=states.copy()
            for k,j in incident[i]:
                child[k] &= bits[j][a]
            next_fixed=fixed.copy()
            next_fixed[i]=a
            visit(child,next_fixed)

    for base in five_reps:
        states=[(1<<len(valid))-1]*len(fives)
        fixed=[-1]*15
        for i,a in zip(local_faces[0],base):
            fixed[i]=a
            for k,j in incident[i]:
                states[k]&=bits[j][a]
        visit(states,fixed)
    anchored = len(accepted)
    representatives=[]
    while accepted:
        pattern=model.pattern(min(accepted))
        representatives.append(pattern)
        accepted.difference_update(model.orbit(pattern))
    return anchored,representatives


def color_test(model, pattern):
    triples=list(combinations(model.labels,3))
    parent=list(range(len(triples)))
    def color(*tri):
        i=triples.index(tuple(sorted(tri)))
        while parent[i]!=i:
            i=parent[i]
        return i
    for four,choices,h in zip(model.fours,model.chords,pattern):
        a,b=choices[h]
        c,d=(c for c in four if c not in (a,b))
        parent[color(a,b,c)]=color(a,b,d)
    for four in model.fours:
        if len({color(*tri) for tri in combinations(four,3)})!=3:
            return False
    for a,b in model.edges:
        counts=Counter(color(a,b,c) for c in model.labels if c not in (a,b))
        if max(counts.values())>2:
            return False
    for f in combinations(model.labels,5):
        for ring in permutations(f):
            if ring[0]!=min(f) or ring[1]>ring[-1]:
                continue
            cycle=ring+ring[:2]
            if len({color(*cycle[j:j+3]) for j in range(5)})==1:
                return False
    return True


def planar_residuals(edges, values):
    def q(i,j):
        return values[edges.index(tuple(sorted((i,j))))]
    for i,j in combinations(range(4),2):
        yield ((q(i,4)-q(i,j))*(1-q(i,5))*(q(j,4)-q(j,5)) -
               (q(j,4)-q(i,j))*(1-q(j,5))*(q(i,4)-q(i,5)))


def reject_finite(model, period, phases):
    for n in range(1,50):
        p=1+n*period
        if not sp.isprime(p):
            continue
        generator=pow(int(sp.primitive_root(p)),n,p)
        assert pow(generator,period,p)==1
        assert all(pow(generator,period//ell,p)!=1 for ell in sp.factorint(period))
        values=[pow(generator,k,p) for k in phases]
        if any(f%p for f in planar_residuals(model.edges,values)):
            return p
    raise AssertionError('Finite direction assignment has not been excluded.')


def reject_one_parameter(model, pattern, period, phases, powers):
    z=sp.Symbol('z')
    if period==2:
        omega=sp.Integer(-1)
        options={'domain':'QQ'}
    elif period==6:
        omega=(1+sp.sqrt(-3))/2
        options={'extension':omega}
    else:
        raise AssertionError('Unexpected coefficient field.')
    roots=[sp.expand_complex(omega**i).expand() for i in range(period)]
    values=[roots[k]*z**e[0] for k,e in zip(phases,powers)]
    def polynomial(f):
        shift=10+8*max(abs(e[0]) for e in powers)
        p=sp.Poly((f*z**shift).expand(),z,**options)
        if p.is_zero:
            return p
        low=min(exp[0] for exp in p.monoms())
        return p.exquo(sp.Poly(z**low,z,**options))
    gcd=None
    for f in planar_residuals(model.edges,values):
        p=polynomial(f)
        gcd=p if gcd is None else gcd.gcd(p)
    assert gcd is not None and not gcd.is_zero
    start_degree=gcd.degree()
    for f in model.forbidden(pattern).T:
        if gcd.degree()==0:
            break
        phase=sum(int(h)*a for h,a in zip(f,phases))%period
        exponent=sum(int(h)*e[0] for h,e in zip(f,powers))
        bad=polynomial(roots[phase]*z**exponent-1)
        assert not bad.is_zero
        while gcd.degree()>0:
            common=gcd.gcd(bad)
            if common.degree()==0:
                break
            gcd=gcd.exquo(common)
    assert gcd.degree()==0, 'A common zero outside the forbidden loci remains.'
    return start_degree


def main():
    five=PointLabels(5)
    reps,valid=five_patterns(five)
    six=PointLabels(6)
    anchored,patterns=extend(reps,valid,six)
    counts=Counter()
    residual_orbits=[]
    for pat in patterns:
        status,params=first_forbidden(six,pat,exhaustive_torsion=True)
        counts[status]+=1
        if params is None or not color_test(six,pat):
            continue
        period,components=params
        if not components:
            continue
        kinds=Counter()
        for phases,powers in components:
            free=len(powers[0])
            if free==0:
                p=reject_finite(six,period,phases)
                kinds['nonzero reduction mod '+str(p)]+=1
            elif free==1:
                degree=reject_one_parameter(six,pat,period,phases,powers)
                kinds['univariate gcd degree '+str(degree)]+=1
            else:
                raise AssertionError('More than one free direction parameter.')
        residual_orbits.append({'pattern':pat,'period':period,'rejections':dict(kinds)})
    result={'five representatives':len(reps),'five labeled patterns':len(valid),
            'six anchored extensions':anchored,'six orbits':len(patterns),
            'six integer-span test':dict(counts),'final orbits':residual_orbits,
            'unexcluded orbits':0}
    print(json.dumps(result,indent=2),flush=True)


if __name__=='__main__':
    main()
