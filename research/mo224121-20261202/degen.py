from adversary import *
from scipy.linalg import expm
def run():
 N=2000
 for n in [3,4,5]:
  for k in [1,2,3,4]:
   for sample in range(70):
    eye=np.eye(n)
    # Shared eigenvalues forced within both matrices; repeated eigenspaces with varied flags
    choices=np.exp(rng.uniform(-1.5,1.5,size=(N,3)))
    aa=np.take_along_axis(choices,rng.integers(0,3,size=(N,n)),axis=1)
    bb=np.take_along_axis(choices,rng.integers(0,3,size=(N,n)),axis=1)
    if sample%3==1: bb=aa[:,::-1]
    if sample%3==2: bb=aa
    if sample%2==1:
     # random, partially aligned flags
     eps=np.exp(rng.uniform(-6,-0.5,size=(N,1,1)));m=rng.normal(size=(N,n,n))+1j*rng.normal(size=(N,n,n))
     m-=m.conj().transpose(0,2,1).copy(); Q=np.linalg.solve(eye+eps*m,eye-eps*m)
    else:
     m=rng.normal(size=(N,n,n))+1j*rng.normal(size=(N,n,n));Q=np.linalg.qr(m)[0]
    if sample%7==0:
     aa[:,0]=0;bb[:,0]=0
    A=eye*aa[:,None,:];B=(Q*bb[:,None,:])@Q.conj().transpose(0,2,1)
    for j,gaps in enumerate(calc(A,B,k)):
     if not np.any(gaps < -1e-6):continue
     for z in np.argsort(gaps)[:2]:
      import mpmath as mp
      mp.mp.dps=160
      def conv(X):return mp.matrix([[mp.mpc(float(x.real),float(x.imag)) for x in row] for row in X])
      a=conv(A[z]);b=(conv(B[z])+conv(B[z]).H)/2;c=a*b*b*a;d=b*a*a*b
      if j==0: L=mp.det(a**(2*k)+b**(2*k))**2;R=mp.det(a**(4*k)+b**(4*k)+c**k+d**k)
      if j==1: L=mp.det(a**(8*k)+b**(8*k))**2;R=mp.det(a**(16*k)+b**(16*k)+c**k*d**(2*k)*c**k+d**k*c**(2*k)*d**k)
      if mp.re(R/L)<1-mp.mpf('1e-40'):
       print('CEX', n,k,j,gaps[z],mp.re(R/L),A[z],B[z],flush=True);np.savez('mo224121-research/degen_witness.npz',a=A[z],b=B[z],k=k,j=j);return
   print('searched repeated eigenspaces',n,k,flush=True)
if __name__=='__main__':run()
