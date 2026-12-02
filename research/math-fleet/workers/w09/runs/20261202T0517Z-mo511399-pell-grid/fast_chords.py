"""Enumerate low elliptic words integrally without needing a third small input."""
import argparse,collections,itertools,json,math
from pathlib import Path
from pell_grid import candidates,generate,kernels

def update(abc,xs):
    a,b,c=abc;A=a*b+a*c+b*c;B=a+b+c;K=a*b*c
    def f(x):return (a*x+1)*(b*x+1)*(c*x+1)
    pts=[(x,math.isqrt(f(x))) for x in [0,*xs]]
    assert all(r*r==f(x) for x,r in pts)
    new=set(xs)
    def collect(n,d):
        if n>0 and n%d==0:new.add(n//d)
    # Translate zero or another known solution by the largest rational 2-torsion root.
    for x,_ in pts:collect(c-a-b-a*b*x,a*b*(c*x+1))
    for i,(x,y) in enumerate(pts):
        d=(2*y)**2;collect((3*K*x*x+2*A*x+B)**2-d*(A+2*K*x),d*K)
        for z,w in pts[:i]:
            d=(x-z)**2;D=d*K;T=d*(A+K*(x+z))
            collect((y-w)**2-T,D);collect((y+w)**2-T,D)
    assert all(math.isqrt(f(x))**2==f(x) for x in new)
    return tuple(sorted(new))

def main():
    p=argparse.ArgumentParser()
    for k,v in [('inputs',14),('classes',120),('seed',40000),('powers',10),('cap',10**36)]:
        p.add_argument('--'+k,type=int,default=v)
    p.add_argument('--output',required=True);cfg=p.parse_args()
    ks=kernels(cfg.inputs*cfg.seed+1);known={}
    with Path(cfg.output).open('w') as out:
        out.write(json.dumps({'parameters':vars(cfg)})+'\n')
        for u,v in itertools.combinations(range(1,cfg.inputs+1),2):
            groups=candidates(u,v,cfg,ks);coeffs,triples=generate(groups)
            hist=collections.Counter();four=[]
            for i,j,k in triples:
                a,b,c=sorted((coeffs[i],coeffs[j],coeffs[k]))
                d=math.gcd(a,math.gcd(b,c));abc=a//d,b//d,c//d
                known_xs=known.get(abc,())
                xs=tuple(sorted(set(known_xs) | {u*d,v*d}))
                if abc not in known or len(xs)>len(known_xs):
                    for _ in range(4):
                        nx=update(abc,xs)
                        if nx==xs:break
                        xs=nx
                    if len(xs)>=3:known[abc]=xs
                    if len(xs)>=4:
                        row={'a':abc,'x':xs,'y':[math.isqrt(math.prod(q*x+1 for q in abc)) for x in xs]}
                        four.append(row)
                        if len(xs)>=6:print('SIX',row,flush=True)
                hist[len(xs)]+=1
            out.write(json.dumps({'u':u,'v':v,'triples':len(triples),'hits':hist,'records':four})+'\n');out.flush()
            print(u,v,len(triples),dict(hist),flush=True)
if __name__=='__main__':main()
