#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using i64 = std::int64_t;
using u64 = std::uint64_t;
constexpr int block_size = 1 << 20;
constexpr int padding = 8192;

std::vector<int> primes_through(int bound) {
    std::vector<bool> flags(bound+1, true);
    flags[0] = flags[1] = false;
    for (int p=2; p<=bound/p; ++p)
        if (flags[p]) for (int j=p*p; j<=bound; j+=p) flags[j]=false;
    std::vector<int> primes;
    for (int j=2; j<=bound; ++j) if (flags[j]) primes.push_back(j);
    return primes;
}

// Bit j represents the primality of 4*(start+j)+3. Negative indices stay zero.
std::vector<u64> prime_bits(i64 start, int length, const std::vector<int>& primes) {
    const i64 end = start+length;
    std::vector<unsigned char> flags(length, 1);
    if (start<0) std::fill_n(flags.begin(), std::min<i64>(length,-start), 0);
    for (i64 p : primes) {
        if (p==2) continue;
        // p*(p+2) is the first multiple of p congruent to 3 mod 4 at or above p*p.
        i64 j=(p*(p+2)-3)/4;
        if (j>=end) break;
        if (j<start) j+=((start-j+p-1)/p)*p;
        for (; j<end; j+=p) flags[j-start]=0;
    }
    std::vector<u64> bits((length+63)/64+1,0);
    for (int j=0; j<length; ++j) bits[j/64] |= u64(flags[j])<<(j%64);
    return bits;
}

bool cover(i64 lo, int length, const std::vector<int>& primes) {
    const auto bits=prime_bits(lo-padding,length+padding,primes);
    const int words=(length+63)/64;
    std::vector<u64> missing(words,~u64(0));
    if (length%64) missing.back()=(u64(1)<<(length%64))-1;
    if (lo==0) missing[0]&=~u64(1); // The conjecture starts at k=1.
    std::vector<int> active;
    for (int w=0; w<words; ++w) if (missing[w]) active.push_back(w);
    int largest_p=0;
    i64 first_k=0, certified=0;
    for (int p : primes) {
        if (p%4!=3) continue;
        const int offset=(p-3)/4+1;
        if (offset>padding || active.empty()) break;
        const int look=(padding-offset)/64, shift=(padding-offset)%64;
        std::size_t kept=0;
        for (int w : active) {
            u64 good=bits[w+look]>>shift;
            if (shift) good|=bits[w+look+1]<<(64-shift);
            const u64 newly=missing[w]&good;
            if (newly) {
                certified+=__builtin_popcountll(newly);
                if (p!=largest_p) {
                    largest_p=p;
                    first_k=lo+64*w+__builtin_ctzll(newly);
                }
            }
            missing[w]&=~good;
            if (missing[w]) active[kept++]=w;
        }
        active.resize(kept);
    }
    if (!active.empty() || certified!=length-(lo==0)) {
        std::cerr<<"Uncovered target in block beginning at "<<lo<<'\n';
        return false;
    }
    std::cout<<lo<<'\t'<<lo+length-1<<'\t'<<certified<<'\t'<<largest_p<<'\t'<<first_k<<'\n'<<std::flush;
    return true;
}

int main(int argc, char** argv) {
    if (argc!=2) {std::cerr<<"Usage: cover LAST_K\n";return 2;}
    i64 last=std::stoll(argv[1]);
    if (last<1 || last>1000000000000LL) return 2;
    int bound=std::max(4*padding+3,int(std::sqrt(static_cast<long double>(4*last+3)))+2);
    if (i64(bound)*bound<4*last+3) return 2;
    const auto primes=primes_through(bound);
    std::cout<<"first_k\tlast_k\tcertified\tlargest_first_prime\tfirst_k_attaining_it\n";
    for (i64 lo=0; lo<=last; lo+=block_size) {
        const int len=int(std::min<i64>(block_size,last-lo+1));
        if (!cover(lo,len,primes)) return 1;
    }
}
