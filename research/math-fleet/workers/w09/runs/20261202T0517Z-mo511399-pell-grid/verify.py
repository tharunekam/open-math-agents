"""Check every recorded witness with exact arithmetic and cross-check the bounded sieve."""
import json
import math
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path

root=Path(__file__).resolve().parent

def square(x):
    return math.isqrt(x)**2==x

def check_record(row):
    a=row['a'];xs=row['x'];ys=row['y']
    assert len(set(a))==3 and min(a)>0
    assert len(xs)==len(ys)==len(set(xs)) and min(xs)>0
    assert all(y*y==math.prod(c*x+1 for c in a) for x,y in zip(xs,ys))

for p in [root/'pell-grid-1.jsonl',root/'pell-grid-2.jsonl',root/'chords-2.jsonl']:
    for s in p.read_text().splitlines():
        for rec in json.loads(s).get('records',[]):check_record(rec)
for rec in json.loads((root/'mutations.json').read_text())['records']:check_record(rec)
for s in (root/'extend-2.out').read_text().splitlines():
    a,b,c,cap,*xs=map(int,s.split())
    assert cap==10**15 and all(0<x<=cap and square((a*x+1)*(b*x+1)*(c*x+1)) for x in xs)

# For a small independent box, compare the filtered enumerator with every integer x directly.
import sympy
cases=[]
for a,b,c in combinations(range(1,14),3):
    cap=2400
    ks=[1]
    for p in sorted(set(sympy.factorint(b-a))|set(sympy.factorint(c-a))):
        if a%p:ks += [p*k for k in ks]
    cases.append((a,b,c,cap,ks))
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'extend'
    subprocess.run(['g++','-O2','-std=c++17',str(root/'extend.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
    inp=''.join(' '.join(map(str,[a,b,c,cap,len(ks),*ks]))+'\n' for a,b,c,cap,ks in cases)
    result=subprocess.run([str(exe)],input=inp,text=True,capture_output=True,check=True)
    lines=result.stdout.splitlines()
    assert len(lines)==len(cases)
    for line,(a,b,c,cap,_) in zip(lines,cases):
        vals=list(map(int,line.split()))
        assert vals[:4]==[a,b,c,cap]
        assert vals[4:]==[x for x in range(1,cap+1) if square((a*x+1)*(b*x+1)*(c*x+1))]
print('All witness rows verified. Filtered sieve equals direct enumeration in all 286 validation boxes.')
