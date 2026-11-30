"""Exact certificate that no off-conic parallelogram extension occurs in a full six.

Run with Python 3 and SymPy 1.14. All elimination uses rational numbers or
irreducible number fields. The input is the combinatorics of four labelled
parallelogram corners and their two labelled extension points.
"""
from collections import Counter
from itertools import combinations, product
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.rings import ring
from sympy.polys.groebnertools import groebner

s,t=sp.symbols('s t')
points=[(0,0),(1,0),(1,1),(0,1),(s,t)]
quads=list(combinations(range(5),4))
chords=[list(combinations(q,2)) for q in quads]
off_quad=quads.index((0,1,2,4))
off_chord=chords[off_quad].index((1,4))
forbidden_lines=[s,t,s-1,t-1,s-t,s+t-1]

def orbit(pattern):
    for sign, k in product((-1,1),range(4)):
        perm=[(sign*i+k)%4 for i in range(4)]+[4]
        out=[None]*4
        for j,h in enumerate(pattern,1):
            q=quads[j]
            e=chords[j][h]
            qi=quads.index(tuple(sorted(perm[i] for i in q)))
            out[qi-1]=chords[qi].index(tuple(sorted(perm[i] for i in e)))
        yield tuple(out)

def dir_vectors():
    edges=list(combinations(range(5),2))
    def edge(i,j):return sp.eye(10)[:,edges.index(tuple(sorted((i,j))))]
    bad=[]
    for q in quads:
        row=[]
        for i,j in combinations(q,2):
            k,l=(v for v in q if v not in (i,j))
            row.append(edge(i,k)+edge(i,l)-edge(j,k)-edge(j,l))
        bad.append(row)
    gp=[]
    for tri in combinations(range(5),3):
        for p,q in combinations(combinations(tri,2),2):
            gp.append(edge(*p)-edge(*q))
    for i,j,k,l in quads:
        sums=[edge(i,j)+edge(k,l),edge(i,k)+edge(j,l),edge(i,l)+edge(j,k)]
        gp.extend(p-q for p,q in combinations(sums,2))
    parallel=[edge(0,1)-edge(2,3),edge(0,3)-edge(1,2)]
    return parallel,bad,sp.Matrix.hstack(*gp,bad[off_quad][off_chord])

def forced_columns(columns,tests):
    basis=hermite_normal_form(sp.Matrix.hstack(*columns))
    independent=list(basis.T.rref()[1])
    coeff=basis[independent,:].inv()*tests[independent,:]
    exact=basis*coeff-tests
    return [all(v.is_Integer for v in coeff[:,j]) and all(v==0 for v in exact[:,j])
            for j in range(tests.cols)]

def tie_row(q,pair):
    i,j=pair
    k,l=(v for v in q if v not in (i,j))
    a,b,c,d=[points[h] for h in (i,j,k,l)]
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    def det(a,b):return a[0]*b[1]-a[1]*b[0]
    def gram(a,b):return (a[0]*b[0],a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    p=det(sub(b,a),sub(d,a));r=det(sub(b,a),sub(c,a))
    return [sp.expand(p*x+r*y) for x,y in zip(gram(sub(a,c),sub(b,c)),gram(sub(a,d),sub(b,d)))]

def remove_collinear_factors(polynomial):
    if polynomial==0:return sp.Integer(0)
    factors=sp.factor_list(polynomial)[1]
    return sp.prod(f**e for f,e in factors if not any(sp.expand(f-h)==0 or sp.expand(f+h)==0 for h in forbidden_lines))

def check(p,sol,metric):
    K=sp.QQ.alg_field_from_poly(sp.Poly(p,t),'a')
    R,u,v=ring('u,v',K,order='grevlex')
    def coeff(a):
        acc=K.zero
        for (i,),c in sp.Poly(a,t).terms():
            acc+=K.unit**i*K.convert(c)
        return R.ground_new(acc)
    A,B,C=map(coeff,metric)
    z=R.zero;one=R.one
    X=[(z,z),(one,z),(one,one),(z,one),(coeff(sol),coeff(t)),(u,v)]
    def sub(a,b):return (a[0]-b[0],a[1]-b[1])
    def det(a,b):return a[0]*b[1]-b[0]*a[1]
    def dot(a,b):return A*a[0]*b[0]+B*a[1]*b[1]+C*(a[0]*b[1]+a[1]*b[0])
    def line(a,b,c):return det(sub(b,a),sub(c,a))
    forbid=[line(X[i],X[j],X[5]).monic() for i,j in combinations(range(5),2)]
    def clean(f):
        if not f:return f
        for ell in forbid:
            while True:
                q,r=f.div(ell)
                if r:break
                f=q
        return f.monic()
    def options(tri):
        q=(*tri,5); out=[]
        for i,j in combinations(q,2):
            k,l=(h for h in q if h not in (i,j))
            a,b,c,d=(X[h] for h in (i,j,k,l))
            f=clean(line(a,b,d)*dot(sub(a,c),sub(b,c))+line(a,b,c)*dot(sub(a,d),sub(b,d)))
            if f==z:return None
            if f!=one and f not in out:out.append(f)
        return out
    order=[(0,1,2),(0,3,4)]+[r for r in combinations(range(5),3) if r not in [(0,1,2),(0,3,4)]]
    tests=[q for tri in order if (q:=options(tri)) is not None]
    hist=Counter()
    def search(G,idx):
        if G==[one]:
            hist['empty']+=1
            return
        if G and any(not ell.rem(G) for ell in forbid):
            hist['collinear']+=1
            return
        if idx==len(tests):
            # A vanishing power of the product rules out any GP point.
            d=one
            for ell in forbid:d=(d*ell).rem(G)
            for _ in range(3):d=(d*d).rem(G)
            if d:raise AssertionError(('unresolved sixth-point intersection',G))
            else:hist['collinear union']+=1
            return
        opts=tests[idx]
        if not G or idx<2:
            for f in opts:
                search(groebner(G+[f],R),idx+1)
        else:
            rem=one
            for f in opts:
                rem=(rem*f).rem(G)
                if not rem:break
            if not rem:search(G,idx+1)
            else:search(groebner(G+[rem],R),idx+1)
    search([],0)
    return dict(sorted(hist.items()))

def run():
    parallel,bad,tests=dir_vectors()
    rows=[[tie_row(q,e) for e in row] for q,row in zip(quads,chords)]
    patterns=set(product(range(6),repeat=4))
    counts=Counter()
    while patterns:
        pat=min(patterns)
        images=set(orbit(pat))
        patterns-=images
        counts['label patterns']+=len(images)
        counts['dihedral orbits']+=1
        # A single orientation suffices to exclude a geometric orbit.
        forced=forced_columns(parallel+[bad[j][h] for j,h in enumerate(pat,1)],tests)
        if any(forced[:-1]):
            counts['forbidden directions']+=1
            continue
        if forced[-1]:
            counts['on canonical conic']+=1
            continue
        B=sp.Matrix([rows[j][h] for j,h in enumerate(pat,1)])
        minors=[remove_collinear_factors(B[list(indices),:].det()) for indices in combinations(range(4),3)]
        gb=sp.groebner(minors,s,t,order='lex')
        equations=[b.as_expr() for b in gb.polys]
        if equations==[1]:
            counts['unit minor ideal']+=1
            continue
        assert len(equations)==2 and sp.degree(equations[0],s)==1 and sp.degree(equations[1],s)==0, (pat,equations)
        leading=sp.Poly(equations[0],s).LC()
        assert leading.is_Rational and leading!=0
        S=-equations[0].subs(s,0)/leading
        for p,_ in sp.factor_list(equations[1])[1]:
            def red(v):return sp.rem(sp.sympify(v).subs(s,S).expand(),p,t)
            if any(red(v)==0 for v in forbidden_lines):
                counts['collinear factors']+=1
                continue
            rr=[sp.Matrix([red(x) for x in B[j,:]]) for j in range(4)]
            metric=None
            for a,b in combinations(rr,2):
                v=[red(x) for x in a.cross(b)]
                if any(v):
                    metric=v
                    break
            assert metric is not None,(pat,p,'unresolved metric')
            assert all(red(sum(v*w for v,w in zip(metric,row)))==0 for row in rr)
            A,Bnorm,C=metric
            if red(sum(v*w for v,w in zip(metric,rows[off_quad][off_chord])))==0:
                counts['on canonical conic factors']+=1
                continue
            if sp.degree(p,t)==1:
                assert red(A*Bnorm-C*C)<=0,(pat,p,metric)
                counts['nonpositive metric factors']+=1
                continue
            stats=check(p,S,metric)
            counts['sixth-point fields']+=1
            print(pat, str(p), stats,flush=True)
    print(dict(sorted(counts.items())),flush=True)
    assert counts['label patterns']==1296

if __name__=='__main__':
    run()
