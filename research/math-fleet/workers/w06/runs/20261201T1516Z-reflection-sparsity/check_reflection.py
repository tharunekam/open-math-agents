from math import gcd

def P(k):
    return k*(7*k-5)//2

cases=0
max_m=2000
max_ratio=(0,1,0,0)
for m in range(1,max_m+1):
    if m%7 not in (1,2,4):
        continue
    j=pow(m,-1,7)
    assert j in (1,2,4)
    assert (5+2*m*j)%7==0
    s=(5+2*m*j)//7
    assert 0<=s<2*m
    for k in range(2*m):
        l=(s-k)%(2*m)
        assert 0<=l<2*m
        assert (P(k)-P(l))%m==0
        z=min(k,l)
        assert 14*z<=22*m+5
        if z*max_ratio[1]>max_ratio[0]*m:
            max_ratio=(z,m,k,l)
        cases+=1
print(f"reflection checks: {cases} (all residues for 1<=m<={max_m}, m mod 7 in 1,2,4)")
print(f"max smaller-root ratio in diagnostic: {max_ratio[0]}/{max_ratio[1]} at k={max_ratio[2]}, l={max_ratio[3]}")
print("all checks passed; finite diagnostic only")
