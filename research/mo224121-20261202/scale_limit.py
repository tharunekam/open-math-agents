from adversary import *
import mpmath as mp
mp.mp.dps=90
def frob(z): return np.sum(np.abs(z)**2,axis=(-2,-1))
def run():
 N=1500
 for n,k in product([2,3,4,5],[1,2,3,4,5,8]):
  e=np.eye(n)
  for seed in range(55):
   aa=np.exp(rng.uniform(-2.5,2.5,(N,n)));bb=np.exp(rng.uniform(-2.5,2.5,(N,n)))
   if seed%3==0:aa[:,0]=1e-12
   mat=rng.normal(size=(N,n,n))+1j*rng.normal(size=(N,n,n));mat-=mat.conj().transpose(0,2,1).copy()
   t=np.exp(rng.uniform(-4,0,size=(N,1,1)));Q=np.linalg.solve(e+t*mat,e-t*mat)
   A=(Q*aa[:,None,:])@Q.conj().transpose(0,2,1);B=bb[:,None,:]*e
   c=A@B@B@A;d=B@A@A@B;f=pw(c,k//2);g=pw(d,k//2)
   if k%2:f=B@A@f;g=A@B@g
   Nr=frob(f*(bb**(-2*k))[:,None,:])+frob(g*(bb**(-2*k))[:,None,:])
   De=2*frob(pw(A,k)*(bb**-k)[:,None,:])
   p=pw(c,k)@pw(d,k);q=p.conj().transpose(0,2,1)
   Nr2=frob(p*(bb**(-8*k))[:,None,:])+frob(q*(bb**(-8*k))[:,None,:]);De2=2*frob(pw(A,4*k)*(bb**(-4*k))[:,None,:])
   for j,rat in enumerate([Nr/De,Nr2/De2]):
    z=np.argmin(rat)
    if rat[z]<1-1e-7:
     def conv(X):return mp.matrix([[mp.mpc(float(x.real),float(x.imag)) for x in row] for row in X])
     a=conv(A[z]);a=(a+a.H)/2;b=conv(B[z]);cc=a*b*b*a;dd=b*a*a*b
     def tr(X):return sum(X[i,i] for i in range(n))
     if j==0:score=tr((b**(-4*k))*(cc**k+dd**k))/(2*tr(b**(-2*k)*a**(2*k)))
     if j==1:score=tr((b**(-16*k))*(cc**k*dd**(2*k)*cc**k+dd**k*cc**(2*k)*dd**k))/(2*tr(b**(-8*k)*a**(8*k)))
     if score.real<1-mp.mpf('1e-20'):
      print('SCALE-LIMIT-CEX',n,k,j,rat[z],score,A[z],B[z],flush=True);np.savez('mo224121-research/scale_witness.npz',a=A[z],b=B[z],k=k,j=j);return
  print('tested scale limit',n,k,flush=True)
if __name__=='__main__':run()
