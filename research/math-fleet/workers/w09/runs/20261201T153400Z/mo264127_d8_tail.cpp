#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using I=long long;
constexpr int d=8,R=49,H=30;
constexpr I Q=1000000,M=Q*10,INF=1000000000000000000LL;
I C[9][50][50][31];
I inside(int m,int r,int e,int z){
  int k=d-m,W=e+1;
  I cost[8][8];
  for(auto &row:cost)for(auto &x:row)x=INF;
  for(int a=0;a<=min(7,r);++a)for(int w=0;w<=min(7-a,e);++w){
    int u=max(-1,min({k-1,7-a-w,7*(k-1)-r-e+a+w}));
    for(int b=0;b<=u;++b){
      I v=a==0?0:a*C[m+1][r-a+b][e-w][min(H,z+w)];
      cost[a][w]=min(cost[a][w],v);
    }
  }
  vector<I> f((r+1)*W,INF),g(f.size());f[0]=0;
  for(int j=0;j<k;++j){
    fill(g.begin(),g.end(),INF);
    for(int s=0;s<=r;++s)for(int v=0;v<=e;++v){
      I old=f[s*W+v];if(old==INF)continue;
      for(int a=0;a<=min(7,r-s);++a)for(int w=0;w<=min(7-a,e-v);++w){
        if(cost[a][w]==INF)continue;
        I &y=g[(s+a)*W+v+w];y=min(y,old+cost[a][w]);
      }
    }
    f.swap(g);
  }
  assert(f[r*W+e]!=INF);return f[r*W+e];
}
I outside(int m,int r,int e,int z){
  if(z==0)return 0;
  I v=INF;
  for(int c=0;c<=min(d-m,e);++c){
    int y=z+6-c;assert(y>=0);
    v=min(v,z*C[m][r+c][e-c][min(H,y)]);
  }
  assert(v!=INF);return v;
}
int main(){
  for(int z=0;z<=H;++z)C[d][0][0][z]=Q;
  int states=H+1;
  for(int m=d-1;m>=1;--m){
    int k=d-m;
    I p=Q,q=1;for(int j=0;j<k;++j){p*=7;q*=6;}
    for(int e=0;e<=7*k;++e)for(int r=0;r<=7*k-e;++r)for(int z=H;z>=0;--z){
      ++states;
      if(e==0){C[m][r][e][z]=r<=k?M:Q+(Q*k*k)/(r-k);continue;}
      if(z==H){C[m][r][e][z]=p/q;continue;}
      int den=m+r+z-d;
      if(den<=0){C[m][r][e][z]=M;continue;}
      C[m][r][e][z]=(inside(m,r,e,z)+outside(m,r,e,z))/den;
    }
  }
  int cases=0,br=-1,be=-1;I best=INF;
  for(int r=0;r<d;++r)for(int e=1;r+e<=R;++e){
    int z=d-1-r; I b=inside(1,r,e,z)+outside(1,r,e,z);
    ++cases;assert(b>49*Q);
    if(b<best){best=b;br=r;be=e;}
  }
  cout<<"states="<<states<<" positive_reserve_initial_cases="<<cases<<" scale="<<Q<<" min_scaled="<<best<<" at_r="<<br<<" at_e="<<be<<"\n";
}
