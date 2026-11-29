#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>
using U=std::uint64_t;
using W=__uint128_t;
struct Row { U r,y; };
struct Bin { U count=0, least=std::numeric_limits<U>::max(); };
U power(U p,unsigned e) { U v=1; while(e--) v*=p; return v; }
U inverse(U a,U m) {
    std::int64_t t=0,s=1,r=m,b=a%m;
    while (b) { auto q=r/b, tr=r-q*b, tt=t-q*s; r=b;b=tr;t=s;s=tt; }
    if (r!=1) throw std::runtime_error("no inverse");
    return t<0?t+m:t;
}
std::vector<Row> build(unsigned len) {
    std::vector<Row> alive;
    U end=power(3,len);
    for (U r=0;r<end;++r) {
        U y=r;
        unsigned j=0;
        while(j<len && y%3) {y=(5*y+2)/3; ++j;}
        if (j==len) alive.push_back({r,y});
    }
    if (alive.size()!=power(2,len)) throw std::runtime_error("incomplete block table");
    return alive;
}
int main(int argc,char **argv) {
    if(argc!=3) return 1;
    unsigned a=std::stoul(argv[1]),b=std::stoul(argv[2]),d=a+b;
    if(!a || !b || a>17 || b>17) return 2;
    U p=power(3,a), q=power(3,b), f=power(5,a), z=power(5,b);
    auto left=build(a),right=build(b);
    U inv=inverse(f,q);
    if ((f%q)*inv%q!=1) return 3;
    std::vector<Bin> bins(256);
    for(auto x:left) {
        U h=(x.y%q)*inv%q;
        for(auto y:right) {
            U lift=((y.r*inv)%q+q-h)%q;
            U n=x.r+p*lift;
            W mid=W(f)*lift+x.y;
            W v=(mid/q)*z+y.y;
            unsigned j=d+1;
            while(v%3) {
                if (v>(~W(0)-2)/5) throw std::overflow_error("overflow at " + std::to_string(n));
                v=(5*v+2)/3; ++j;
            }
            auto &bin=bins.at(j);
            ++bin.count;
            if(n<bin.least) bin.least=n;
        }
    }
    U total=0;
    std::cout<<"steps,count,least_start\n";
    for(unsigned j=d+1;j<bins.size();++j) if(bins[j].count) {
        total+=bins[j].count;std::cout<<j<<','<<bins[j].count<<','<<bins[j].least<<'\n';
    }
    std::cerr<<"bound="<<p*q<<" block_lengths="<<a<<','<<b<<" tail_count="<<total<<'\n';
    return total==power(2,d)?0:4;
}
