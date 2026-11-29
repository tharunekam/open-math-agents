from bisect import bisect_left,bisect_right
from math import isqrt

def counts(N):
    # Euler pentagonal recurrence, then Q(x)=P(x)/P(x^2).
    g=[]
    for k in range(1,N+1):
        a=k*(3*k-1)//2; b=k*(3*k+1)//2
        if a>N: break
        s=1 if k%2 else -1
        g.append((a,s))
        if b<=N:g.append((b,s))
    p=[1]+[0]*N
    for n in range(1,N+1):
        p[n]=sum(s*p[n-j] for j,s in g if j<=n)
    q=[p[n]-sum(s*p[n-2*j] for j,s in g if 2*j<=n) for n in range(N+1)]
    return p,q

def direct(N):
    p=[1]+[0]*N;q=p.copy()
    for j in range(1,N+1):
        for i in range(j,N+1):p[i]+=p[i-j]
        for i in range(N,j-1,-1):q[i]+=q[i-j]
    return p,q

def main(N=20000):
    assert counts(300)==direct(300)
    p,q=counts(N)
    assert all(x<=y for x,y in zip(q,q[1:]))
    assert q[45]==2048
    print('nondivisibility exceptions',[(i,p[i]%q[i]) for i in range(8,N+1) if p[i]%q[i] in (0,1,q[i]-1)],flush=True)
    Q=sorted(set(q[1:])); qlo=bisect_left(Q,1000)
    start1=30020900773769688559070113208459541809716021698140392739697
    start2=1679994603391465890567050011123964902522794012673156461548944387
    print('first indices',bisect_left(q,start1),bisect_left(q,start2),flush=True)
    # each value lives for integer x in [ceil(2a/3), min(a,d*d-1)]
    # where d is its least q-divisor >=1000 (or no relevant divisor).
    events=[]; live_at_birth=0
    for a in Q[bisect_left(Q,start1):]:
        b=(2*a+2)//3
        if b>q[-1]*2//3:break
        hi=bisect_right(Q,isqrt(a))
        d=next((d for d in Q[qlo:hi] if a%d==0),None)
        end=min(a,d*d-1) if d else a
        if b<=end:
            events.append((b,1,a));events.append((end+1,-1,a));live_at_birth+=1
    # complete windows only through floor(2*q(N)/3), since q is nondecreasing.
    last=2*q[-1]//3
    events.extend((x,0,0) for x in (start1,start2,last) if x<=last)
    j=(start1.bit_length()-1)//32
    while 2**(32*j)<=last:
        x=2**(32*j)
        if x>=start1:events.append((x,0,0))
        j+=1
    events.sort(); active=set();bad1=None;bad2=None;min1=10**9;min2=10**9
    from itertools import groupby
    for x,group in groupby(events,key=lambda e:e[0]):
        for _,delta,a in group:
            if delta==1:active.add(a)
            elif delta==-1:active.remove(a)
        if x>last:break
        if x>=start1:
            margin=len(active)-(x.bit_length()-1)//32
            min1=min(min1,margin)
            if margin<=0 and bad1 is None:
                bad1=(x,len(active),(x.bit_length()-1)//32,sorted(active))
        if x>=start2:
            min2=min(min2,len(active))
            if len(active)<2 and bad2 is None:bad2=(x,sorted(active))
    print('complete endpoint range',start1,last,flush=True)
    print('live arrivals',live_at_birth,'minimum supply margin',min1,'minimum pair supply',min2,flush=True)
    print('R1 counterexample window',bad1,flush=True)
    print('R2 counterexample window',bad2,flush=True)
    if bad1:
        x=bad1[0]
        # Print all q indices in window, least q divisor witnessing exclusion.
        for i in range(bisect_left(q,x),bisect_right(q,3*x//2)):
            a=q[i];j=next((j for j in range(bisect_left(q,1000),bisect_right(q,isqrt(x))) if a%q[j]==0),None)
            print(i,a,j,q[j] if j is not None else None)
if __name__=='__main__':
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 20000)
