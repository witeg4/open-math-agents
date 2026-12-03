#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

// For n = 2r compute phi(2r) and sigma(4r ± 1) by segmented factorization.
using u64 = std::uint64_t;
using wide = unsigned __int128;
struct Range {
    std::vector<u64> rem, value;
    explicit Range(std::size_t n) : rem(n), value(n) {}
};

int main(int argc, char **argv) {
    if (argc != 2) { std::cerr << "usage: search largest_n\n"; return 1; }
    const u64 last = std::stoull(argv[1]) / 2;
    if (last > 10000000000ULL) throw std::invalid_argument("largest_n exceeds supported bound");
    const u64 lim = static_cast<u64>(std::sqrt(4*last+1))+1;
    std::vector<bool> composite(lim+1);
    std::vector<u64> primes;
    for (u64 p=3; p<=lim; p+=2) if (!composite[p]) {
        primes.push_back(p);
        for (u64 j=p*p; j<=lim; j+=2*p) composite[j]=true;
    }
    const u64 block=65536;
    u64 matches=0, exceptions=0;
    for (u64 lo=3; lo<=last; lo+=block) {
        const u64 size=std::min(block,last-lo+1);
        Range tot(size), minus(size), plus(size);
        for (u64 i=0; i<size; ++i) {
            u64 r=lo+i;
            tot.value[i]=r; // phi(2r) after accounting for prime 2
            tot.rem[i]=r;
            while (!(tot.rem[i]&1)) tot.rem[i]/=2;
            minus.rem[i]=4*r-1; plus.rem[i]=4*r+1;
            minus.value[i]=plus.value[i]=1;
        }
        for (u64 p:primes) {
            if (p*p>4*(lo+size-1)+1) break;
            auto offset=[&](u64 residue){ return (residue+p-lo%p)%p; };
            for (u64 i=offset(0); i<size; i+=p) {
                tot.value[i]=tot.value[i]/p*(p-1);
                do {tot.rem[i]/=p;} while (tot.rem[i]%p==0);
            }
            const u64 inv4=(p%4==1 ? 3*p+1 : p+1)/4;
            auto factor=[&](Range &t, u64 residue) {
                for (u64 i=offset(residue); i<size; i+=p) {
                    u64 geom=1;
                    do {t.rem[i]/=p; geom=geom*p+1;} while (t.rem[i]%p==0);
                    t.value[i]*=geom;
                }
            };
            factor(minus,inv4); factor(plus,p-inv4);
        }
        for (u64 i=0; i<size; ++i) {
            const u64 n=2*(lo+i), p=tot.rem[i];
            if (p>1) tot.value[i]=tot.value[i]/p*(p-1);
            if (minus.rem[i]>1) minus.value[i]*=minus.rem[i]+1;
            if (plus.rem[i]>1) plus.value[i]*=plus.rem[i]+1;
            if (wide(minus.value[i])*plus.value[i] % (wide(2)*n*tot.value[i])==0) {
                ++matches;
                if (minus.value[i]!=2*n) {
                    ++exceptions;
                    std::cout << "counterexample " << n << ' ' << tot.value[i] << ' '
                              << minus.value[i] << ' ' << plus.value[i] << std::endl;
                }
                std::cout << "match " << n << "\n";
            }
        }
    }
    std::cout << "through " << 2*last << ", matches " << matches << ", counterexamples "
              << exceptions << std::endl;
}
