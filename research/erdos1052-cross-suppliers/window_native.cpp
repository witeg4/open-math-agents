#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;

static U modular_power(U base, U exp, U mod) {
    U res = 1;
    while (exp) {
        if (exp & 1) res = W(res)*base % mod;
        base = W(base)*base % mod;
        exp >>= 1;
    }
    return res;
}

static bool fermat_hit(U p, unsigned t) {
    U inv = 1;
    for (int i = 0; i != 6; ++i) inv *= 2-p*inv;
    const U r = (W(1)<<64) % p;
    U y = 2*r % p;
    for (unsigned i = 0; i < t; ++i) {
        W x = W(y)*y;
        U m = U(x)*(0-inv);
        y = U((x+W(m)*p)>>64);
        if (y >= p) y -= p;
    }
    return y == p-r;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    unsigned low = std::stoul(argv[1]), bits = std::stoul(argv[2]);
    if (low < 24 || low >= bits || bits > 60) return 2;
    const U lower = U(1)<<low, upper = U(1)<<bits;
    const unsigned bound = 32768;
    std::vector<unsigned> primes;
    std::vector<bool> sieve(bound+1,true);
    for (unsigned p = 2; p <= bound; ++p) if (sieve[p]) {
        if (p >= 5) primes.push_back(p);
        if (p <= bound/p) for (unsigned d=p*p; d<=bound; d+=p) sieve[d]=false;
    }
    for (unsigned t=20; t+2<bits; ++t) {
        if (t==25 || t==30 || t==36 || t==77) continue;
        U step=U(1)<<(t+2), stride=3*step;
        U k=(lower-1+step-1)/step;
        while ((1+k*step)%3!=2) ++k;
        U first=1+k*step;
        if (first >= upper) continue;
        U count=(upper-1-first)/stride+1;
        std::vector<U> offsets;
        for (U q:primes) offsets.push_back((q-first%q)*modular_power(stride%q,q-2,q)%q);
        const U block=U(1)<<20;
        std::vector<unsigned char> mask(block);
        for (U start=0;start<count;start+=block) {
            U n=std::min(block,count-start);
            std::fill(mask.begin(),mask.begin()+n,1);
            for (std::size_t i=0;i<primes.size();++i) {
                U q=primes[i];
                for(U j=(offsets[i]+q-start%q)%q;j<n;j+=q) mask[j]=0;
            }
            for (U j=0;j<n;++j) if (mask[j]) {
                U z=first+(start+j)*stride;
                if (fermat_hit(z,t)) std::cout<<t<<" "<<z<<std::endl;
            }
        }
    }
    std::cerr<<"Completed ["<<lower<<","<<upper<<")\n";
}
