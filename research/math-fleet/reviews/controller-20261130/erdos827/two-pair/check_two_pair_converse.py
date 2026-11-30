#!/usr/bin/env python3
"""Symbolic checks for the ordinary two-pair converse; no Lean invocation."""
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
import sympy as S

x,y,u,v,t=S.symbols("x y u v t", real=True)
C2=x*x+y*y; B2=(x-1)**2+y*y; K=x*x-x+y*y; A2=u*u+v*v
E=C2*A2*((x-1)*v-y*(u-1))**2-B2*((u-1)**2+v*v)*(x*v-y*u)**2
ut=(y-K*t)/(y*(1+t*t)); vt=t*ut
factor=-4*t*t*C2*K*(t*(x-1)-y)*(t*y+x-1)*(K*t-y)**2/(y**3*(1+t*t)**3)
checks={
    "companion_circle_parametrization":S.cancel((y*(A2-u)+K*v).subs({u:ut,v:vt}))==0,
    "nonvertical_factorization":S.cancel(E.subs({u:ut,v:vt})-factor)==0,
    "vertical_factorization":S.cancel(E.subs({u:0,v:-K/y})+4*(x-1)*C2*K**3/y**2)==0,
    "parallelogram_x":S.cancel(ut.subs(t,y/(x-1))-(1-x))==0,
    "parallelogram_y":S.cancel(vt.subs(t,y/(x-1))+y)==0,
    "orthocenter_x":S.cancel(ut.subs(t,(1-x)/y)-x)==0,
    "orthocenter_y":S.cancel(vt.subs(t,(1-x)/y)-x*(1-x)/y)==0,
}
h=x*(1-x)/y
ad2=x*x+h*h; cd2=(y-h)**2; area=x*h-y*x
checks["orthocenter_equal_squared_radius"]=S.cancel(C2*ad2*cd2/(4*area**2)-C2*B2/(4*y*y))==0
av,bv,cv=S.symbols("av bv cv", real=True)
d1=av+bv-cv;d2=av+cv-bv;d3=bv+cv-av
checks["first_two_completions_midpoint_A"]=S.expand(d1+d2-2*av)==0
checks["first_third_completions_midpoint_B"]=S.expand(d1+d3-2*bv)==0
checks["last_two_completions_midpoint_C"]=S.expand(d2+d3-2*cv)==0
assert all(checks.values()),checks

def sqdist(p,q): return sum((a-b)**2 for a,b in zip(p,q))
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def radius2(a,b,c):
    d=orient(a,b,c)
    assert d
    return sqdist(a,b)*sqdist(a,c)*sqdist(b,c)/(4*d*d)
def det(matrix):
    n=len(matrix); total=Q(0)
    for p in permutations(range(n)):
        sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        term=Q(sign)
        for i in range(n):term*=matrix[i][p[i]]
        total+=term
    return total
def cyclic(a,b,c,d):
    return det([[p[0],p[1],p[0]**2+p[1]**2,Q(1)] for p in (a,b,c,d)])==0
def gp(points):
    return len(set(points))==len(points) and all(orient(*z)!=0 for z in combinations(points,3)) and all(not cyclic(*z) for z in combinations(points,4))
def point(a,b):return (Q(a),Q(b))
a=point(0,0);b=point(1,0)
cases=[
 ("vertical_D",point(1,2),point(0,-2)),
 ("right_at_A",point(0,2),point(1,-2)),
 ("perpendicular_diagonals",point(Q(1,2),1),point(Q(1,2),-1)),
 ("generic_parallelogram",point(2,1),point(-1,-1)),
]
examples=[]
for name,c,d in cases:
    rs=[radius2(*z) for z in [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]]
    assert gp([a,b,c,d]) and rs[0]==rs[1] and rs[2]==rs[3] and rs[0]!=rs[2]
    assert tuple(a[i]+b[i] for i in range(2))==tuple(c[i]+d[i] for i in range(2))
    examples.append({"name":name,"gp":True,"radius_squared":[str(z) for z in rs]})
c=point(2,2);d=point(2,-1)
rs=[radius2(*z) for z in [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]]
assert gp([a,b,c,d]) and len(set(rs))==1
assert tuple(a[i]+b[i] for i in range(2))!=tuple(c[i]+d[i] for i in range(2))
examples.append({"name":"orthocentric_branch_requires_unequal_radii","gp":True,"radius_squared":[str(z) for z in rs]})
c=point(Q(1,2),Q(1,2));d=point(Q(1,2),Q(-1,2))
assert cyclic(a,b,c,d)
assert len({radius2(*z) for z in combinations([a,b,c,d],3)})==1
examples.append({"name":"rectangle_excluded","concyclic":True})
# The published local five-set counting step cannot always choose an equal pair
# whose union contains all five points: these two collisions both share an edge.
points=[a,b,point(2,1),point(-1,-1),point(3,4)]
assert gp(points)
triangles=list(combinations(range(5),3))
radii={tri:radius2(*(points[i] for i in tri)) for tri in triangles}
collisions=[(p,q) for p,q in combinations(triangles,2) if radii[p]==radii[q]]
assert len(collisions)==2 and all(len(set(p)|set(q))==4 for p,q in collisions)
print(json.dumps({
 "scope":"ordinary_coordinate_proof_symbolic_verification_no_Lean",
 "symbolic_checks":checks,
 "packing_bound_arithmetic":{
   "point_count":37,"unordered_pairs":37*36//2,
   "max_disjoint_complementary_pairs":35//2,
   "pairs_per_parallelogram":6,
   "upper_bound":((37*36//2)*(35//2))//6,
   "combinatorial_reasoning":"Proof in TWO_PAIR_CONVERSE.md; arithmetic alone is not the packing proof",
 },
 "exact_special_cases":examples,
 "five_point_overlap_example":{
   "points":[[str(z) for z in p] for p in points],
   "general_position":True,
   "equal_radius_pairs":collisions,
   "all_collisions_share_two_vertices":True,
   "counterexample_to_37_point_theorem":False,
 },
},indent=2))
