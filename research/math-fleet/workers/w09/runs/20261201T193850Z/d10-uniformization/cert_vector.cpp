#include <algorithm>
#include <cassert>
#include <cstring>
#include <iostream>
#include <vector>
#include <array>
#include <fstream>
#include <string>
using namespace std;
using I=long long;
#ifndef DEG
#define DEG 8
#endif
constexpr int d=DEG,K=d-1,R=K*K,H=6*d-18,L=R+H+1,J=L-d,NMAX=1500;
static_assert(d>=8 && d<=10);
constexpr I Q=1LL*J*J*J*1000000,M=10000*Q,INF=4000000000000000000LL;
static_assert(L*M+J<INF);
I A[d+1][R+1][R+1][H+1],B[d+1][R+1][R+1][H+1];
I C[d+1],D[d+1];
I inside(int m,int r,int e,int z){
 int k=d-m; I cost[d][d];
 for(auto &row:cost)for(auto &v:row)v=INF;
 for(int a=0;a<=min(K,r);++a)for(int w=0;w<=min(K-a,e);++w){
  int u=min({k-1,K-a-w,K*(k-1)-r-e+a+w});
  for(int b=0;b<=u;++b){
   I v=a==0?0:a*A[m+1][r-a+b][e-w][min(H,z+w)];
   cost[a][w]=min(cost[a][w],v);
  }
 }
 I fbuf[R+1][R+1],gbuf[R+1][R+1];
 I (*f)[R+1]=fbuf,(*g)[R+1]=gbuf;
 f[0][0]=0;
 for(int j=0;j<k;++j){
  for(int s=max(0,r-K*(k-j-1));s<=min(r,K*(j+1));++s)
   for(int v=max(0,e+r-s-K*(k-j-1));v<=min(e,K*(j+1)-s);++v)g[s][v]=INF;
  for(int s=max(0,r-K*(k-j));s<=min(r,K*j);++s)for(int v=max(0,e+r-s-K*(k-j));v<=min(e,K*j-s);++v){
   I old=f[s][v];if(old==INF)continue;
   for(int a=max(0,r-s-K*(k-j-1));a<=min(K,r-s);++a)for(int w=max(0,e-v+r-s-a-K*(k-j-1));w<=min(K-a,e-v);++w){
    if(cost[a][w]==INF)continue;
    g[s+a][v+w]=min(g[s+a][v+w],old+cost[a][w]);
   }
  }
  swap(f,g);
 }
 assert(f[r][e]!=INF);return f[r][e];
}
// Compute the same min-plus recurrence simultaneously for all interior z.
void inside_all(int m,int r,int e,I (&out)[H]){
 int k=d-m; I cost[d][d][H];
 for(auto &row:cost)for(auto &v:row)fill(v,v+H,INF);
 for(int a=0;a<=min(K,r);++a)for(int w=0;w<=min(K-a,e);++w){
  int u=min({k-1,K-a-w,K*(k-1)-r-e+a+w});
  for(int b=0;b<=u;++b){
   if(a==0){fill(cost[a][w],cost[a][w]+H,0);continue;}
   const I* src=A[m+1][r-a+b][e-w];
   for(int z=0;z<H-w;++z)cost[a][w][z]=min(cost[a][w][z],a*src[z+w]);
   for(int z=H-w;z<H;++z)cost[a][w][z]=min(cost[a][w][z],a*src[H]);
  }
 }
 // A prefix cell contains a vector indexed by z; each lane is independent.
 // Heap buffers avoid per-thread stack-size assumptions.
 const int width=e+1;
 vector<I> buf1((r+1)*width*H),buf2(buf1.size());
 I* f=buf1.data(); I* g=buf2.data();
 auto cell=[&](I* p,int s,int v){return p+(s*width+v)*H;};
 fill(f,f+H,0);
 for(int j=0;j<k;++j){
  for(int s=max(0,r-K*(k-j-1));s<=min(r,K*(j+1));++s)
   for(int v=max(0,e+r-s-K*(k-j-1));v<=min(e,K*(j+1)-s);++v){I* dest=cell(g,s,v);fill(dest,dest+H,INF);}
  for(int s=max(0,r-K*(k-j));s<=min(r,K*j);++s)for(int v=max(0,e+r-s-K*(k-j));v<=min(e,K*j-s);++v){
   const I* old=cell(f,s,v); if(old[0]==INF)continue;
   for(int a=max(0,r-s-K*(k-j-1));a<=min(K,r-s);++a)for(int w=max(0,e-v+r-s-a-K*(k-j-1));w<=min(K-a,e-v);++w){
    const I* c=cost[a][w];if(c[0]==INF)continue;
    I* dest=cell(g,s+a,v+w);
    for(int z=0;z<H;++z)dest[z]=min(dest[z],old[z]+c[z]);
   }
  }
  swap(f,g);
 }
 const I* result=cell(f,r,e);for(int z=0;z<H;++z){assert(result[z]!=INF);out[z]=result[z];}
}
I outside(int m,int r,int e,int z){
 if(!z)return 0;
 I v=INF;
 for(int c=0;c<=min(d-m,e);++c)v=min(v,z*A[m][r+c][e-c][min(H,z+d-2-c)]);
 return v;
}
int main(int argc,char **argv){
 int start=0,stop=NMAX;
 if(argc!=1){
  assert(argc==5);
  start=stoi(argv[1]);stop=stoi(argv[2]);
  assert(0<=start && start<=stop && stop<=NMAX);
 }

 vector<array<int,4>> states;
 for(int m=1;m<d;++m)for(int e=0;e<=K*(d-m);++e)for(int r=0;r+e<=K*(d-m);++r)states.push_back({m,r,e,0});
 cout<<"d="<<d<<" H="<<H<<" L="<<L<<" interior_states="<<states.size()*H<<endl;
 if(start==0){for(int m=1;m<=d;++m){C[m]=Q;for(int e=0;e<=R;++e)for(int r=0;r+e<=K*(d-m);++r)for(int z=0;z<=H;++z)A[m][r][e][z]=Q;}}
 else {
  ifstream in(argv[3],ios::binary);int h[4];
  in.read(reinterpret_cast<char*>(h),sizeof h);
  assert(in && h[0]==264127 && h[1]==d && h[2]==H && h[3]==start);
  in.read(reinterpret_cast<char*>(A),sizeof A);
  in.read(reinterpret_cast<char*>(C),sizeof C);
  assert(in && in.peek()==char_traits<char>::eof());
 }
 for(int n=start;n<=stop;++n){
  I minGap=INF,minRate=INF; int cases=0;
  for(int e=1;e<=R;++e)for(int r=0;r<d&&r+e<=R;++r){int z=K-r;
   ++cases; I rate=inside(1,r,e,z)+outside(1,r,e,z);
   minRate=min(minRate,rate);minGap=min(minGap,A[1][r][e][z]-C[1]);
  }
  assert(cases==d*R-d*(d-1)/2);
  if(n==start||n==stop||n%10==0||minGap<0||minRate>=R*Q)cout<<"n="<<n<<" gap="<<minGap<<" rate="<<minRate<<" scale="<<Q<<endl;
  if(minGap<0)return 2;
  if(minRate>=R*Q){cout<<"PASS n="<<n<<" cases="<<cases<<endl;return 0;}
  if(n==stop && argc==5){
   ofstream out(argv[4],ios::binary);int h[4]={264127,d,H,n};
   out.write(reinterpret_cast<const char*>(h),sizeof h);
   out.write(reinterpret_cast<const char*>(A),sizeof A);
   out.write(reinterpret_cast<const char*>(C),sizeof C);out.close();
   assert(out);cout<<"CHECKPOINT n="<<n<<endl;return 4;
  }
  D[d]=Q;
  for(int m=d-1;m>=1;--m){int r=m*(d-m); D[m]=((L-m-r)*C[m]+r*C[m+1]+J-1)/J;}
  for(int m=2;m<=d;++m)D[m]=min(D[m],(K*Q+m-2)/(m-1));
  for(int z=0;z<=H;++z)B[d][0][0][z]=Q;
  for(int m=d-1;m>=1;--m){int k=d-m;
   I cap=min(M,((L-m-K*k)*A[m][0][0][H]+K*k*A[m+1][0][0][H])/J);
   for(int e=0;e<=R;++e)for(int r=0;r+e<=K*k;++r){
    B[m][r][e][H]=cap;
   }
  }
  #pragma omp parallel for schedule(dynamic,64)
  for(size_t i=0;i<states.size();++i){
   auto [m,r,e,unused]=states[i];
   (void)unused; I cost[H];inside_all(m,r,e,cost);
   for(int z=0;z<H;++z){int dummy=L-m-r-z;assert(dummy>=0);
   B[m][r][e][z]=min(M,(dummy*A[m][r][e][z]+cost[z]+outside(m,r,e,z))/J);}
  }
  memcpy(A,B,sizeof A);
  copy(D,D+d+1,C);
 }
 return 3;
}
