#!/usr/bin/env python3
"""Independent integer checks for the odd-prime threshold and quotient-carry formula.
Finite audits are not proofs of the universal claims."""
from math import comb, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def valuation(m,p):
    assert m > 0
    c=0
    while m%p==0:
        m//=p; c+=1
    return c


def carries(n,p):
    c=0
    carry=0
    while n:
        n,d=divmod(n,p)
        carry=int(2*d+carry>=p)
        c+=carry
    return c


def factorial_valuation(n,p):
    result=0
    while n:
        n//=p
        result+=n
    return result


counts={'threshold_equivalences':0,'quotient_identities':0,'actual_binomial_crosschecks':0,'large_prime_payment_checks':0,'sharp_threshold_examples':0}
for p in filter(prime,range(3,48)):
    for e in range(1,5):
        P=p**e
        for q in sorted(set(range(1,101))|{(P-1)//2,(P+1)//2,(P+3)//2,P,P+1}):
            for j in range(p):
                n=P*q+j
                v=factorial_valuation(2*n,p)-2*factorial_valuation(n,p)
                assert carries(n,p)==v
                if 2*j<p:
                    assert (P*P<=2*n)==(P*(P+1)<=2*(n-j))==(P+1<=2*q)
                    counts['threshold_equivalences']+=1
                if 2*j<P:
                    assert v==int(2*j>=p)+carries(q,p)
                    counts['quotient_identities']+=1
                    if v>=e and e>int(2*j>=p):
                        assert 2*q>=p**(e-int(2*j>=p))+1
                if q%p and j<p-1:
                    L=j+1
                    if L<p:
                        product_v=sum(valuation(n-i,p) for i in range(L))
                        assert product_v==e
                        assert (product_v<=v)==(e<=v)
                        if 2*j<P:
                            assert (product_v<=v)==(e<=int(2*j>=p)+carries(q,p))
                        else:
                            assert e==1 and v>=1
                        counts['large_prime_payment_checks']+=1
                if n<=150:
                    assert valuation(comb(2*n,n),p)==v
                    counts['actual_binomial_crosschecks']+=1
        q=(P+1)//2
        assert carries(q,p)==e
        assert carries((P-1)//2,p)==0
        counts['sharp_threshold_examples']+=1
# Bound is not sufficient for payment: p=5, e=1, j=0, k=1, n=30.
assert 5*6<=2*30 and valuation(30,5)==1 and carries(30,5)==0
print(counts)
