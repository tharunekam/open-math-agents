from itertools import product
from fractions import Fraction
def mul(A,B):
 a,b,c,d=A;e,f,g,h=B
 return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def add(*args):return tuple(map(sum,zip(*args)))
def det(A):return A[0]*A[3]-A[1]*A[2]
def powers(A,exps):
 out={0:(1,0,0,1),1:A}
 def f(k):
  if k not in out:
   q=f(k//2);h=mul(q,q);out[k]=mul(h,A) if k%2 else h
  return out[k]
 for k in exps:f(k)
 return out
def main():
 ks=[1,2,3,4,5,6,7,8];es={m*t for m,t in product([2,4,8,16],ks)}
 pairs=tests=equals=0;I=(1,0,0,1)
 Bs=[]
 for x,z in product(range(1,11),repeat=2):
  for y in range(1,11):
   B=(x,y,y,z)
   if det(B)<=0:continue
   Bs.append((B,powers(B,es)))
 for u in range(1,11):
  for v in range(u+1,11):
   A=(u,0,0,v);a=powers(A,es)
   for B,b in Bs:
    C=mul(mul(A,b[2]),A);D=mul(mul(B,a[2]),B);c=powers(C,ks);d=powers(D,ks)
    pairs+=1
    for k in ks:
     E=c[k];F=d[k];EF=mul(E,F);FE=mul(F,E)
     for L,R in [(det(add(a[2*k],b[2*k]))**2,det(add(a[4*k],b[4*k],E,F))),(det(add(a[8*k],b[8*k]))**2,det(add(a[16*k],b[16*k],mul(EF,FE),mul(FE,EF))))]:
      tests+=1
      if L>R:print('CEX',A,B,k,L,R,flush=True);return
      if L==R:equals+=1
 print('exact pairs',pairs,'tested inequalities',tests,'equalities',equals)
if __name__=='__main__':main()
