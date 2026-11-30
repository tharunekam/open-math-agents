"""Independent literal divisor sum, using inverse/multiplication of the Mobius Euler factors."""
from fractions import Fraction
from functools import cache
import json
from math import isqrt, prod
from pathlib import Path


def trial_primes(n):
    return [j for j in range(2,n+1) if all(j%k for k in range(2,isqrt(j)+1))]


@cache
def mu(a):
    p = 2
    sign = 1
    while p*p <= a:
        if a % p == 0:
            a //= p
            sign = -sign
            if a % p == 0:
                return 0
        p += 1
    return -sign if a>1 else sign


def divisors_using_primes(m, primes):
    ds = [1]
    for p in primes:
        if m % p:
            continue
        ds0 = list(ds)
        power = 1
        while m % p == 0:
            m //= p
            power *= p
            ds.extend(d*power for d in ds0)
    assert m == 1
    return ds


def pair_coefficient(d, k):
    pair = [[1]+[0]*k, [1]+[0]*k]
    for j in range(1,k+1):
        if d % j:
            continue
        e = mu(d//j)
        if not e:
            continue
        for s, row in zip([1,-1],pair):
            if s*e==1:
                for i in range(k,j-1,-1):
                    row[i] -= row[i-j]
            else:
                for i in range(j,k+1):
                    row[i] += row[i-j]
    return pair[0][k],pair[1][k]


def direct(m, k, primes, layer_filter=None):
    terms = 0
    ds = divisors_using_primes(m,primes)
    for d in ds:
        if layer_filter is not None and d//prod(p for p in primes if d%p==0)!=layer_filter:
            continue
        a,b=pair_coefficient(d,k)
        terms += (m//d)*(a+b)
    return Fraction(terms,2*m), len(ds)


def main():
    rows = json.loads(Path(__file__).with_name("full_coefficients_512.json").read_text())["rows_n_e_n_scaled_integer"]
    assert len(rows)==511 and [row[0] for row in rows]==list(range(2,513))
    ds_checked = 0
    for n,rat,b in rows:
        primes=trial_primes(n)
        v=Fraction(rat)
        assert v>0 and int(b)==v*n*prod(p+1 for p in primes)
        if n<=35:
            m=n*prod(primes)
            s,dcount=direct(m,n,primes)
            assert s==v*prod(Fraction(p+1,p) for p in primes),(m,n,s,v)
            ds_checked+=dcount
    expected=[Fraction(1),Fraction(1,6),Fraction(3,4),Fraction(1,3),Fraction(1,2),Fraction(1,4)]
    for j in range(3,31):
        assert direct(6,j,[2,3])[0]==expected[j%6]
    count_sectors=0
    for n in range(2,64):
        R=[p for p in trial_primes(n) if 2*p>n]
        L=prod(p*(p if n==p else 1) for p in R)
        D=prod(Fraction(p+1,p) for p in R)
        actual=direct(L,n,R)[0]/D
        answer=(1-sum(Fraction(1,p+1) for p in R if p<n)-Fraction(int(n-1 in R),n))/2
        assert answer==actual
        assert n<4 or actual>=Fraction(1,4)
        count_sectors+=1
    # Only here load the implementation under test, after all full-coefficient checks.
    from verify_cutoff import layer
    probes = []
    for N,n,ell in [(22,22,11),(35,2,1),(35,6,1),(35,35,5),(35,4,2)]:
        divisors_at_n = trial_primes(n)
        m = n*prod(divisors_at_n)
        direct_sum = direct(m,n,divisors_at_n,layer_filter=ell)[0]
        reference = direct_sum/prod(Fraction(p+1,p) for p in divisors_at_n)
        nums,den = layer(ell,N//ell,trial_primes(N))
        assert Fraction(nums[n//ell],den)==reference
        probes.append([N,n,ell,str(reference)])
    assert probes[0][-1]=="1/264"
    signed7=[]
    for d in (5,10,15,30,35,70,105,210):
        a,b=pair_coefficient(d,7)
        signed7.append([d,a,b])
        assert Fraction(a+b,2)==(0 if d%3 else (1 if d%2==0 else -1))
    def U6(j):
        out=Fraction(0)
        for d in (1,2,3,6):
            a,b=pair_coefficient(d,j)
            out+=Fraction(mu(d)*(a-b),2*d)
        return out
    expected_U=[Fraction(-1,6),Fraction(-1),Fraction(-1,4),Fraction(-1,2),Fraction(-1,3),Fraction(-3,4)]
    assert [U6(j) for j in range(3)]==[0,-2,Fraction(-1,3)]
    assert all(U6(j)==expected_U[j%6] for j in range(3,31))
    extensions=0
    for n in range(2,30):
        primes=trial_primes(n)
        R=[p for p in primes if p*2>n and 6%p]
        for mask in range(1<<len(R)):
            P=[p for i,p in enumerate(R) if mask>>i&1]
            L=6*prod(p*(p if n==p else 1) for p in P)
            D=prod(Fraction(p+1,p) for p in P)
            value=direct(L,n,[2,3]+P)[0]/D
            formula=direct(6,n,[2,3])[0]+sum(U6(n-p)/(p+1) for p in P)
            assert value==formula and value>0
            extensions+=1
    print(json.dumps({"method":"literal divisors and Euler Mobius factors",
                      "direct_range":[2,35],"direct_divisors_total":ds_checked,
                      "scaled_positive_rows_checked":len(rows),"layer_probes":probes,
                      "signed7":signed7,"core6_extension_checks":extensions,"core6_residue_checks":28,"rough_sectors_checked":count_sectors},indent=2))


if __name__=="__main__":
    main()
