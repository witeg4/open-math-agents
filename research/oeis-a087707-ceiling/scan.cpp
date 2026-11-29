#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
using U = std::uint64_t;
using Wide = __uint128_t;
struct Bin { U count = 0; U first = std::numeric_limits<U>::max(); };
struct Scan {
    U bound;
    unsigned depth;
    std::map<unsigned, Bin> histogram;
    U leaves = 0;
    void record(unsigned steps, U n, U count) {
        if (!count) return;
        auto &bin = histogram[steps];
        bin.count += count;
        if (n < bin.first) bin.first = n;
    }
    void tail(unsigned d, U n, Wide y) {
        while (y%3 != 0) {
            if (y > (~Wide(0)-2)/5) throw std::overflow_error("128-bit tail overflow at " + std::to_string(n));
            y = (5*y+2)/3;
            ++d;
        }
        record(d+1,n,1);
    }
    void visit(unsigned d, U r, Wide y, U period, Wide slope) {
        if (r>bound) return;
        if (d==depth) {
            for (U q=0; q<=(bound-r)/period; ++q) {
                U n=r+q*period;
                if (n) { ++leaves; tail(d,n,Wide(y)+Wide(q)*slope); }
            }
            return;
        }
        for (U digit=0; digit<3; ++digit) {
            U start=r+period*digit;
            if (start>bound) continue;
            Wide at=y+slope*digit;
            if (at%3==0) {
                U first=start?start:3*period;
                if (first<=bound) record(d+1,first,1+(bound-first)/(3*period));
            } else {
                Wide next=(at/3)*5+((at%3)*5+2)/3;
                visit(d+1,start,next,period*3,slope*5);
            }
        }
    }
};
int main(int argc,char **argv) {
    if (argc!=3) return 1;
    Scan s{std::stoull(argv[1]),unsigned(std::stoul(argv[2]))};
    if (s.depth>39 || s.bound>4052555153018976267ULL) return 2;
    s.visit(0,0,0,1,1);
    U total=0;
    std::cout << "steps,count,least_start\n";
    for (auto [steps,b]:s.histogram) {
        total+=b.count;
        std::cout<<steps<<','<<b.count<<','<<b.first<<'\n';
    }
    std::cerr<<"bound="<<s.bound<<" depth="<<s.depth<<" individually_checked="<<s.leaves<<" total="<<total<<" max_steps="<<s.histogram.rbegin()->first<<" least_maximizer="<<s.histogram.rbegin()->second.first<<'\n';
    return total==s.bound?0:3;
}
