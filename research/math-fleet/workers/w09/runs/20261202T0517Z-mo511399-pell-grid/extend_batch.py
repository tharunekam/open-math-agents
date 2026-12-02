import json,sys,math
from itertools import chain
from pathlib import Path
import sympy
items={}
for f in sys.argv[1:]:
 for line in Path(f).read_text().splitlines():
  for row in json.loads(line).get('records',[]):
   abc=row['a'];d=math.gcd(*abc);a,b,c=(z//d for z in abc)
   if c<=20000:continue
   items[a,b,c]=max(items.get((a,b,c),0),len(row['x']))
for a,b,c in sorted(items,key=lambda abc:abc[-1],reverse=True):
 limit=10**15
 assert a*limit<2**64
 primes=sorted(set(sympy.factorint(b-a))|set(sympy.factorint(c-a)))
 ks=[1]
 for p in primes:
  if a%p!=0:ks+= [p*k for k in ks if p*k<=a*limit+1]
 print(a,b,c,limit,len(ks),*ks)
