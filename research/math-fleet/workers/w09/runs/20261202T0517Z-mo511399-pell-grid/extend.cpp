#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>

using u64 = unsigned long;
using u128 = unsigned __int128;
struct Filter {
    unsigned prime;
    unsigned permitted;
    std::vector<unsigned char> good;
};

u64 root(u64 n) {
    u64 r = static_cast<u64>(std::sqrt(static_cast<long double>(n)));
    while (u128(r + 1) * (r + 1) <= n) ++r;
    while (u128(r) * r > n) --r;
    return r;
}

int main() {
    u64 a,b,c,limit,count;
    const std::vector<unsigned> primes = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
    while (std::cin >> a >> b >> c >> limit >> count) {
        std::vector<u64> result;
        for (u64 i=0; i<count; ++i) {
            u64 k;
            std::cin >> k;
            u64 bound = root((a*limit+1)/k);
            std::vector<u64> classes;
            for (u64 r=0; r<a; ++r)
                if ((u128(k)*r*r)%a == (1%a)) classes.push_back(r);
            if (classes.empty()) continue;
            std::vector<Filter> filters;
            for (unsigned p: primes) {
                if (a%p==0 || k%p==0) continue;
                unsigned inverse=1;
                while (((a%p)*inverse)%p!=1) ++inverse;
                std::vector<unsigned char> squares(p,0),good(p,0);
                for (unsigned v=0; v<p; ++v) squares[(v*v)%p]=1;
                unsigned perm=0;
                for (unsigned v=0; v<p; ++v) {
                    u64 x=(p-1+(k%p)*v*v)%p*inverse%p;
                    good[v]=squares[ (k%p)*((b%p)*x+1)%p*((c%p)*x+1)%p ];
                    perm+=good[v];
                }
                if (perm<p) filters.push_back({p,perm,std::move(good)});
            }
            std::sort(filters.begin(),filters.end(),[](auto &f,auto &g){
                return f.permitted*g.prime<g.permitted*f.prime;
            });
            u64 step=a; unsigned head=0;
            while (head<filters.size() && step*filters[head].prime<=std::min(bound,250000UL)) {
                auto &filter=filters[head++];
                std::vector<u64> next;
                for (u64 start:classes) for (unsigned t=0;t<filter.prime;++t) {
                    u64 v=start+t*step;
                    if(filter.good[v%filter.prime]) next.push_back(v);
                }
                classes=std::move(next);
                step*=filter.prime;
            }
            for (u64 start:classes) for (u64 s=start ? start:step;s<=bound;s+=step) {
                unsigned j=head;
                for (;j<filters.size();++j) if (!filters[j].good[s%filters[j].prime]) break;
                if (j<filters.size()) continue;
                u64 x=static_cast<u64>((u128(k)*s*s-1)/a);
                if (x==0) continue;
                mpz_class X=x;
                mpz_class n=mpz_class(k)*(b*X+1)*(c*X+1);
                if (mpz_perfect_square_p(n.get_mpz_t())) result.push_back(x);
            }
        }
        std::sort(result.begin(),result.end());
        std::cout << a << " " << b << " " << c << " " << limit;
        for (auto x:result) std::cout << " " << x;
        std::cout << std::endl;
    }
}
