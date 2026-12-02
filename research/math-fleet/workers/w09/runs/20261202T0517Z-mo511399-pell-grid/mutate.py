"""For three old witnesses p,q,r vary one coefficient on a dual elliptic twist.
Positive candidate triples are accepted only by three exact integer-square tests.
"""
from fractions import Fraction as F
from itertools import combinations
import json, math, sys
from pathlib import Path
from pell_grid import add, elliptic

outdir=Path(__file__).parent

def square(x):
    if x<0: return None
    t=math.isqrt(x)
    return t if t*t==x else None

def changes(xs,ab,old):
    p,q,r=xs;g=math.gcd(*xs)
    poly=lambda x:(p*x+1)*(q*x+1)*(r*x+1)
    twist=poly(old);K=p*q*r*twist
    A=(p*q+p*r+q*r)*twist;B=(p+q+r)*p*q*r*twist**2
    points=set();coord0=F(K*old),F(K*twist)
    # Finite points on Y^2=twist*poly(T) with small rational T, plus old coefficient data.
    tests={F(a) for a in [*ab,old,*range(2001)]}
    for d in range(2,33):
        tests.update(F(n,d) for n in range(-d,110) if math.gcd(n,d)==1)
    for t in tests:
        if t< -1/min(xs):continue
        n,d=t.as_integer_ratio()
        z=square(twist*d*(p*n+d)*(q*n+d)*(r*n+d))
        if z is not None:
            points.add((K*t,F(K*z,d*d)));points.add((K*t,-F(K*z,d*d)))
    ts=[(F(-K,s),F(0)) for s in xs]
    doubled=[z for x in points if (z:=add(x,x,A,B)) is not None]
    candidates={x[0]/K for x in points}
    intermediate=[coord0,*[z for v in doubled if (z:=add(coord0,v,A,B)) is not None]]
    # Odd class P + 2Q + 2R preserves all three Kummer square classes.
    for z in intermediate:
        candidates.add(z[0]/K)
        for w in doubled:
            z2=add(z,w,A,B)
            if z2:candidates.add(z2[0]/K)
        # Test all torsion translates as well; direct verification enforces the individual classes.
        for w in ts:
            z2=add(z,w,A,B)
            if z2:candidates.add(z2[0]/K)
    for t in candidates:
        n,d=t.as_integer_ratio()
        if n<=0 or g%d or t in [*ab,old]:continue
        aa=tuple(sorted([ab[0]*d,ab[1]*d,n]));common=math.gcd(*aa)
        abc=tuple(z//common for z in aa);xx=tuple(sorted(x//d*common for x in xs))
        if all(square(math.prod(s*x+1 for s in abc)) is not None for x in xx):
            yield abc,xx

def seeds():
    allseeds={}
    for fn in ['pell-grid-2.jsonl','chords-2.jsonl']:
        for line in (outdir/fn).read_text().splitlines():
            for row in json.loads(line).get('records',[]):
                a=row['a'];g=math.gcd(*a);t=tuple(i//g for i in a)
                allseeds.setdefault(t,set()).update(g*x for x in row['x'])
    published=[[1,55,276],[1,2,53],[1,5,26],[1,10,1407],[1,11,316075],[1,24,97],[1,84,10333],[5,24,3749],[1,571,27409],[1,8,28440881],[3,19,7858099]]
    for a in map(tuple,published):
        allseeds.setdefault(a,set()).update(x for x in range(1,140000) if square(math.prod(z*x+1 for z in a)) is not None)
        allseeds[a].update(elliptic(a,allseeds[a],2))
    for t in [4,47,9932]:
        s=math.isqrt(33*t*t+46*t+17);a=(1,12*t+7,12*t*t+19*t+8)
        xs=[t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
        allseeds.setdefault(a,set()).update(xs)
    return allseeds

if __name__=='__main__':
    src=seeds();hits={};attempts=0
    for ii,(abc,xset) in enumerate(src.items()):
        for xs in combinations(sorted(xset),3):
            for i,old in enumerate(abc):
                others=[a for j,a in enumerate(abc) if i!=j];attempts+=1
                for t,xnew in changes(xs,others,old):
                    if t==abc:continue
                    hits.setdefault(t,set()).update(xnew)
        print(ii+1,abc,len(xset),attempts,len(hits),flush=True)
    records=[]
    for a,s in hits.items():
        s |= {x for x in range(1,10001) if square(math.prod(z*x+1 for z in a)) is not None}
        xs=elliptic(a,s,2)
        row={'a':a,'x':xs,'y':[math.isqrt(math.prod(z*x+1 for z in a)) for x in xs]}
        records.append(row)
        if len(xs)>=6:print('SIX',row,flush=True)
    result={'seed_triples':len(src),'three_witness_one_coefficient_twists':attempts,
            'mutated_triples':len(hits),'records':records}
    (outdir/'mutations.json').write_text(json.dumps(result,indent=2)+'\n')
