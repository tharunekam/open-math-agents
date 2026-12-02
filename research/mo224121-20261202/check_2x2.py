from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from collections import Counter
import sys,time
R,x,y,t = ring('x,y,t',ZZ)
o=R.one; z=R.zero
I=(o,z,z,o)
def add(*S):return tuple(sum(v,z) for v in zip(*S))
def mul(A,B):
 a,b,c,d=A;e,f,g,h=B
 return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def power(A,n):
 if n==0:return I
 if n==1:return A
 H=power(A,n//2);H=mul(H,H)
 return mul(H,A) if n%2 else H
def det(A):a,b,c,d=A;return a*d-b*c
def disc(A,B):a,b,c,d=A;e,f,g,h=B;return a*h+d*e-b*g-c*f
A=(o+x,z,z,o);B=(o+y,y*t,y*t,o+y*t*t)
C=mul(mul(A,power(B,2)),A);D=mul(mul(B,power(A,2)),B)
k=int(sys.argv[1]);iterated=int(sys.argv[2]);m=(8 if iterated else 2)*k
C=power(C,k);D=power(D,k)
if iterated: C,D=mul(mul(C,power(D,2)),C),mul(mul(D,power(C,2)),D)
Z=add(C,D);P=power(A,m);Q=power(B,m);P2=mul(P,P);Q2=mul(Q,Q)
# Recover five coefficients of scale b^m, tracking total common scale independently.
h=disc(P,Q);p=det(P);q=det(Q)
coeffs=[disc(P2,Z)-2*p*h,det(Z)+disc(P2,Q2)-h*h-2*p*q,disc(Z,Q2)-2*q*h]
for i,f in enumerate(coeffs):
 print(i+1,len(f),min(f.values()),max(f.values()),sum(1 for v in f.values() if v<0),list(((e,int(v)) for e,v in f.items() if v<0))[:8],flush=True)
