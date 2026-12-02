import numpy as np
from numpy.linalg import matrix_power as pw
from itertools import product
from scipy.linalg import null_space
import sys
rng=np.random.default_rng(982341)
def gramlog(*X):
 R=np.linalg.qr(np.concatenate(X,axis=-2),mode='r')
 return 2*np.log(np.abs(R.diagonal(axis1=-2,axis2=-1))).sum(-1)
def exact(A,B,k,j):
 import sympy as s
 A=s.Matrix(A);B=s.Matrix(B); C=A*B*B*A;D=B*A*A*B
 if j==0:L=(A**(2*k)+B**(2*k)).det()**2;R=(A**(4*k)+C**k+D**k+B**(4*k)).det()
 if j==1:L=(A**(8*k)+B**(8*k)).det()**2;R=(A**(16*k)+C**k*D**(2*k)*C**k+D**k*C**(2*k)*D**k+B**(16*k)).det()
 return (R-L),s.sign(R-L)
def main():
 for n,k in product([2,3,4,5], [1,2,3,4,8]):
  for typ in range(3):
   for seed in range(8):
    N=1000
    if typ<2:
     A=rng.integers(-3,4,size=(N,n,n));B=rng.integers(-3,4,size=(N,n,n))
     A=np.swapaxes(A,-1,-2)@A+np.eye(n,dtype=int);B=np.swapaxes(B,-1,-2)@B+np.eye(n,dtype=int)
     if typ==1: A=A*np.eye(n,dtype=int)
    else:
     A=rng.integers(1,30,size=(N,n,1))*np.eye(n,dtype=int)
     B=rng.integers(-3,4,size=(N,n,n));B=np.swapaxes(B,-1,-2)@B+np.eye(n,dtype=int)
     B=A*5+B;A=A*5
    scale=np.maximum(np.max(np.abs(A),axis=(1,2)),np.max(np.abs(B),axis=(1,2)))[:,None,None]
    a=A/scale;b=B/scale
    c=a@b@b@a;d=b@a@a@b
    f=pw(c,k//2);g=pw(d,k//2)
    if k%2: f=b@a@f;g=a@b@g
    gap1=gramlog(pw(a,2*k),pw(b,2*k),f,g)-2*gramlog(pw(a,k),pw(b,k))
    ck=pw(c,k);dk=pw(d,k)
    gap2=gramlog(pw(a,8*k),pw(b,8*k),ck@dk,dk@ck)-2*gramlog(pw(a,4*k),pw(b,4*k))
    for ix,gap in enumerate([gap1,gap2]):
     for z in np.where(gap < -1e-5)[0][:3]:
      de,sign=exact(A[z].tolist(),B[z].tolist(),k,ix)
      if sign==-1:
       print('COUNTEREX', n,k,ix, gap[z],A[z].tolist(),B[z].tolist(),de,flush=True);return
  print('tested',n,k,flush=True)
if __name__=='__main__': main()
