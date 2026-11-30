#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Word = uint64_t;
constexpr int N = 218;
struct Mask {
    Word u[4]{};
    void set(int p) { u[p / 64] |= Word(1) << (p % 64); }
    void erase(int p) { u[p / 64] &= ~(Word(1) << (p % 64)); }
    bool has(int p) const { return (u[p / 64] >> (p % 64)) & 1; }
};
Mask pairBan[N][N];
struct Row { int a, d; Mask mask; std::array<uint8_t,15> points; };
std::vector<Row> rows;
struct State { Mask may, red; };
std::vector<uint16_t> trace;
uint64_t nodes = 0, units = 0, splits = 0;
int maxDepth = 0;
void setRed(State &s, int p) {
    for (int i = 0; i < 4; ++i) {
        for (Word z=s.red.u[i]; z; z&=z-1) {
            int q = i*64 + std::countr_zero(z);
            for (int w=0; w<4; ++w) s.may.u[w] &= ~pairBan[p][q].u[w];
        }
    }
    s.red.set(p);
}
bool dfs(State s, int depth) {
    ++nodes;
    if ((nodes & 262143) == 0) { std::fprintf(stderr, "nodes=%llu splits=%llu units=%llu depth=%d\n", (unsigned long long)nodes,(unsigned long long)splits,(unsigned long long)units,depth); }
    maxDepth = std::max(maxDepth, depth);
    int shortest = 16, bestRow = -1;
    std::array<int,N> scores{};
    for (size_t i = 0; i < rows.size(); ++i) {
        const auto &r=rows[i]; Word seen=0;
        for (int w=0;w<4;++w) seen |= r.mask.u[w] & s.red.u[w];
        if (seen) continue;
        int count=0;
        for (int w=0;w<4;++w) count+=std::popcount(r.mask.u[w]&s.may.u[w]);
        if (count<2) {
            if (count==0) {trace.push_back(256+i); return true;}
            // Scan the rest for a direct conflict before making any forced move.
            if (shortest!=1) {shortest=1; bestRow=i;} continue;
        }
        if (shortest == 1) continue;
        if (count<shortest) {shortest=count; bestRow=i;}
        if(count<=7) for(int p:r.points) if(s.may.has(p)) scores[p]+=(1<<(7-count));
    }
    if(bestRow<0) { std::fprintf(stderr,"satisfiable\n"); return false; }
    const Row& r=rows[bestRow];
    if(shortest==1) {
        for(int p:r.points) if(s.may.has(p)) {
            ++units; trace.push_back(4096+bestRow); setRed(s,p); return dfs(s,depth+1);
        }
        std::abort();
    }
    int p=-1,best=-1;
    for(int q:r.points) if(s.may.has(q)&&scores[q]>best){best=scores[q]; p=q;}
    ++splits; trace.push_back(p);
    State red=s; setRed(red,p);
    if(!dfs(red,depth+1)) return false;
    s.may.erase(p); return dfs(s,depth+1);
}
int main(int argc,char**argv) {
    if(argc!=2 && argc!=3) return 2;
    const int next = argc == 3 ? std::atoi(argv[2]) : 114;
    if (next < 109 || next > 116) return 2;
    for(int a=0;a<N;++a)for(int b=0;b<N;++b) if(a!=b) {
        for(int v:{2*a-b,2*b-a}) if(0<=v&&v<N) pairBan[a][b].set(v);
        if((a+b)%2==0) pairBan[a][b].set((a+b)/2);
    }
    for(int d=1;14*d<N;++d)for(int a=0;a+14*d<N;++a) {
        Row r{a,d,{},{}};for(int j=0;j<15;++j){int p=a+j*d;r.points[j]=p;r.mask.set(p);}rows.push_back(r);
    }
    State s{};for(int p=0;p<N;++p) s.may.set(p);
    for(int p=109;p<next;++p) s.may.erase(p);
    for(int p:{108,next,217}) setRed(s,p);
    if(!dfs(s,0)) return 1;
    FILE *f=std::fopen(argv[1],"wb"); if(!f) return 2;
    for(uint16_t x:trace){ std::fputc(x&255,f); std::fputc(x>>8,f); }
    if(std::fclose(f)) return 2;
    std::printf("UNSAT rows=%zu words=%zu splits=%llu units=%llu leaves=%llu depth=%d\n", rows.size(),trace.size(),(unsigned long long)splits,(unsigned long long)units,(unsigned long long)(splits+1),maxDepth);
}
