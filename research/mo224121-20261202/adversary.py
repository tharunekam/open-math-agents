from search import *
from scipy.optimize import differential_evolution,minimize

def calc(A,B,k):
 c=A@B@B@A;d=B@A@A@B
 f=pw(c,k//2);g=pw(d,k//2)
 if k%2:f=B@A@f;g=A@B@g
 return (gramlog(pw(A,2*k),pw(B,2*k),f,g)-2*gramlog(pw(A,k),pw(B,k)),gramlog(pw(A,8*k),pw(B,8*k),pw(c,k)@pw(d,k),pw(d,k)@pw(c,k))-2*gramlog(pw(A,4*k),pw(B,4*k)))
def sampling():
 # Parameterize near commuting matrices using exponent spectra and rotation, plus relative scale.
 N=1000
 for n,k in product([2,3,4], [1,2,3,4]):
  for q in range(55):
   a=rng.uniform(-1.5,1.5,size=(N,n));b=rng.uniform(-1.5,1.5,size=(N,n));rel=rng.uniform(-3,3,size=(N,1));a=np.exp(a+rel);b=np.exp(b)
   # Nearly commuting pairs, complex phases at n>=3, not simultaneously real in general
   m=rng.normal(size=(N,n,n))+1j*rng.normal(size=(N,n,n))
   m=m-m.conj().transpose(0,2,1)
   strength=np.exp(rng.uniform(-8,0,size=(N,1,1)))
   I=np.eye(n,dtype=complex)
   Q=np.linalg.solve(I+strength*m,I-strength*m)
   A=I*a[:,None,:];B=(Q*b[:,None,:])@Q.conj().transpose(0,2,1)
   for ix,gap in enumerate(calc(A,B,k)):
    ixWorst=np.nanargmin(gap); val=gap[ixWorst]
    if val< -1.e-5:
     z=ixWorst
     # Reject roundoff near rank-deficiency: rerun high precision from input floats.
     import mpmath as mp
     mp.mp.dps=150
     def conv(X):
      return mp.matrix([[mp.mpc(float(x.real),float(x.imag)) for x in row] for row in X])
     aa=conv(A[z]);bb=(conv(B[z])+conv(B[z]).H)/2;cc=aa*bb*bb*aa;dd=bb*aa*aa*bb
     if ix==0: L=mp.det(aa**(2*k)+bb**(2*k))**2;R=mp.det(aa**(4*k)+bb**(4*k)+cc**k+dd**k)
     else: L=mp.det(aa**(8*k)+bb**(8*k))**2;R=mp.det(aa**(16*k)+bb**(16*k)+cc**k*dd**(2*k)*cc**k+dd**k*cc**(2*k)*dd**k)
     if mp.re(R-L)<0:
      print('HIGH PRECISION CEX',n,k,ix,val,mp.re(R/L),A[z],B[z],flush=True);np.savez('mo224121-research/witness.npz',a=A[z],b=B[z],k=k,j=ix);return
  print('searched near-commuting',n,k,flush=True)
if __name__=='__main__':sampling()
