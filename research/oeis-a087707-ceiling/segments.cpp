#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
using W = __uint128_t;
U power(U p,unsigned d) { U a=1; while(d--) a*=p; return a; }
U inverse(U x,U m) {
    std::int64_t a=m,b=x%m,s=0,t=1;
    while(b){auto q=a/b, nr=a-q*b, nt=s-q*t;a=b;b=nr;s=t;t=nt;}
    if(a!=1) throw std::logic_error("nonunit");
    return s<0?s+m:s;
}
struct Row { U r, y; };
std::vector<Row> table(unsigned d) {
    std::vector<Row> rows={{0,0}};
    U p=1,f=1;
    for(unsigned j=0;j<d;++j) {
        std::vector<Row> next;
        next.reserve(rows.size()*2);
        for(auto e:rows) for(U k=0;k<3;++k) {
            U z=e.y+k*f;
            if(z%3) next.push_back({e.r+k*p,(5*z+2)/3});
        }
        rows.swap(next); p*=3; f*=5;
    }
    return rows;
}
unsigned big_tail(W v) {
    std::vector<std::uint32_t> a;
    while(v) {a.push_back(std::uint32_t(v)); v>>=32;}
    unsigned steps=0;
    for(;;) {
        U sum=0;
        for(auto digit:a) sum+=digit;
        if(sum%3==0) return steps;
        U carry=2;
        for(auto &digit:a) {U z=5*U(digit)+carry;digit=std::uint32_t(z);carry=z>>32;}
        if(carry) a.push_back(std::uint32_t(carry));
        U rem=0;
        for(auto i=a.rbegin();i!=a.rend();++i) {
            U z=(rem<<32)+*i; *i=std::uint32_t(z/3);rem=z%3;
        }
        if(!a.back()) a.pop_back();
        ++steps;
    }
}
unsigned tail(W y) {
    unsigned j=0;
    while(y%3) {
        if(y>(~W(0)-2)/5) return j+big_tail(y);
        y=(5*y+2)/3; ++j;
    }
    return j;
}
struct Bin { U count=0,least=std::numeric_limits<U>::max(); };
int main(int argc,char **argv) {
    if(argc==4 && std::string(argv[1])=="--wide") {
        W y=(W(std::stoull(argv[2]))<<64)+std::stoull(argv[3]);
        std::cout<<big_tail(y)<<' '<<tail(y)<<'\n';
        return 0;
    }
    if(argc!=6) return 1;
    unsigned a=std::stoul(argv[1]),b=std::stoul(argv[2]),d=a+b;
    U begin=std::stoull(argv[3]),end=std::stoull(argv[4]),mod9=std::stoull(argv[5]);
    if(a<2 || b==0 || a>20 || b>20 || d>39 || (mod9>8 && mod9!=9)) return 2;
    U p=power(3,a), q=power(3,b), f=power(5,a), z=power(5,b), inv=inverse(f,q);
    auto left=table(a),right=table(b);
    if(end>left.size() || begin>=end || W(f%q)*inv%q!=1) return 3;
    for(auto &v:right) v.r=U(W(v.r)*inv%q);
    std::array<Bin,512> bins;
    U active=0;
    for(U i=begin;i<end;++i) {
        Row x=left[i];
        if(mod9!=9 && x.r%9!=mod9) continue;
        ++active;
        U h=U(W(x.y%q)*inv%q);
        for(auto v:right) {
            U lift=v.r>=h?v.r-h:q-(h-v.r);
            U n=x.r+p*lift;
            W value=((W(f)*lift+x.y)/q)*z+v.y;
            unsigned steps=d+1+tail(value);
            auto &bin=bins.at(steps);
            ++bin.count;
            bin.least=std::min(bin.least,n);
        }
    }
    U total=0;
    std::cout<<"steps,count,least_start\n";
    for(unsigned j=d+1;j<bins.size();++j) if(bins[j].count) {
        total+=bins[j].count;
        std::cout<<j<<','<<bins[j].count<<','<<bins[j].least<<'\n';
    }
    return total==active*right.size()?0:4;
}
