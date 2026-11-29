#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U64 = std::uint64_t;
using U128 = __uint128_t;

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    unsigned width = std::stoul(argv[1]);
    std::vector<unsigned> primes;
    for (unsigned p=3; p<=5000; p+=2) {
        bool isPrime=true;
        for (unsigned q : primes) {
            if (q*q>p) break;
            if (p%q==0) { isPrime=false; break; }
        }
        if (isPrime) primes.push_back(p);
    }
    for (int i=2; i<argc; ++i) {
        unsigned k=std::stoul(argv[i]);
        if (k>50 || U128(width)*(U128(1)<<(k+1))+1 > ~U64(0)) return 2;
        U64 step=U64(1)<<(k+1);
        std::vector<unsigned char> sieve(width+1,1);
        for (unsigned p : primes) {
            unsigned first=1;
            while ((step%p*first+1)%p) ++first;
            if (step*first+1==p) first+=p;
            for (unsigned u=first; u<=width; u+=p) sieve[u]=0;
        }
        std::cout << "height " << k << std::endl;
        for (unsigned u=1; u<=width; ++u) {
            if (!sieve[u]) continue;
            U64 q=step*u+1, v=3;
            for (unsigned s=0; s<k; ++s) v=U128(v)*v%q;
            if (v==q-1) std::cout << "hit " << k << ' ' << q << std::endl;
        }
    }
}
