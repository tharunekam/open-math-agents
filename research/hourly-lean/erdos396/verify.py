"""Independent verifier: no SymPy, no factorization. Deterministic Miller–Rabin for p<2^64,
then independent repeated-division valuation of each block term and digitwise Kummer carry count.
Reference for 64-bit bases: https://miller-rabin.appspot.com/ (Jim Sinclair seven-base set).
"""
import argparse,csv
from collections import Counter
M=59_397_021_684_000
K=18
BASES=(2,325,9375,28178,450775,9780504,1795265022)
def prime64(n):
    if not 2<=n<2**64: return False
    if n%2==0: return n==2
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in BASES:
        a%=n
        if not a: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def v(n,p):
    e=0
    while n%p==0: n//=p;e+=1
    return e

def carries(n,p):
    carry=count=0
    while n:
        n,d=divmod(n,p)
        carry=(2*d+carry)//p
        count+=carry
    return count

def main():
    pa=argparse.ArgumentParser();pa.add_argument('start',type=int);pa.add_argument('end',type=int);pa.add_argument('files',nargs='+');a=pa.parse_args()
    c=Counter();expected=a.start
    for file in a.files:
        with open(file,newline='') as f:
            for row in csv.DictReader(f):
                t=int(row['t']); assert t==expected; expected+=1
                n=M*t-1
                if not row['prime']:
                    c['uncertified']+=1;continue
                p=int(row['prime']); assert prime64(p)
                need=sum(v(n-j,p) for j in range(K+1)); have=carries(n,p)
                assert need==int(row['required']) and have==int(row['available']) and need>have
                c['certified']+=1
                c['p<=19' if p<=19 else 'p>19']+=1
                if p>2*K:
                    j=n%p; assert j<=K
                    e=v(n-j,p); P=p**e
                    if 2*(n-j)<P*(P+1):c['prime_power_bound']+=1
                    if p*p>2*n:c['old_bound']+=1
                    if p*p<=2*n and 2*(n-j)<P*(P+1):c['new_bound_only']+=1
    assert expected==a.end+1
    print(dict(c))
if __name__=='__main__':main()
