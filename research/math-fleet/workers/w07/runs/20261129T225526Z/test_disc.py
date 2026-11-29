from sympy import Poly, Symbol, cyclotomic_poly, discriminant, factorint, totient
from math import prod
x,z=Symbol('x'),Symbol('z')
for n in range(2,81):
    phi=Poly(cyclotomic_poly(2*n,z),z)
    d=phi.degree()//2
    # D_j(x)=z^j+z^-j when x=z+z^-1.
    D0,D1=Poly(2,x),Poly(x,x)
    C=Poly(phi.nth(d),x)
    for j in range(1,d+1):
        C+=phi.nth(d+j)*D1
        D0,D1=D1,Poly(x,x)*D1-D0
    assert C.degree()==d==int(totient(2*n))//2 and C.LC()==1
    dc=int(discriminant(C.as_expr(),x)); dp=abs(int(discriminant(phi.as_expr(),z)))
    endpoint=int(phi.eval(1)*phi.eval(-1))
    assert dc>0 and dp==endpoint*dc**2,(n,dc,dp,endpoint)
    fac=factorint(n)
    if len(fac)==1:
        p,k=next(iter(fac.items()))
        expected=2 if p==2 else p**((p**(k-1)+1)//2)
    else:
        assert all(d%(p-1)==0 for p in fac if p!=2)
        expected=prod(p**(d//(p-1)) for p in fac if p!=2)
    assert n**d==dc*expected,(n,dc,expected)
print('PASS: all 79 cases n=2..80; exact integer polynomial discriminants, endpoint identity, degree, and three formula branches.')
