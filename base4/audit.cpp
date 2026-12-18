// Independent full-block enumeration, using two halves of each 16-digit input.
// Every x < 4^16 has f(x) = 256 * f(high) + f(low).
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using U = std::uint64_t;
struct Bin { U size=0, sum=0; };

unsigned eval(unsigned n) {
    unsigned v=0;
    for(int i=30;i>=0;i-=2) v=2*v+((n>>i)&3u);
    return v;
}

unsigned height(unsigned n) {
    assert(n && !(n&1));
    unsigned h=0;
    while(n!=2) {
        unsigned next=eval(n);
        assert(next && !(next&1) && next<n);
        n=next;
        ++h;
    }
    return h;
}

int main() {
    // All inputs through the maximum at level 4.
    std::array<U,7> count{};
    for(unsigned n=2;n<=65536;n+=2) {
        auto h=height(n);
        if(h<=4) ++count[h];
    }
    // Maximum output of an 8-digit block is 3*(256-1).
    std::array<Bin,766> bins{};
    for(unsigned x=0;x<65536;x++) {
        auto &b=bins.at(eval(x));
        ++b.size;
        b.sum+=x;
    }
    // Account for 4^16 itself, the one missing endpoint at level 5.
    count[5]=1;
    U sum5=U(1)<<32;
    for(unsigned a=0;a<bins.size();a++) {
        for(unsigned b=0;b<bins.size();b+=2) {
            unsigned t=256*a+b;
            if(t==0 || height(t)!=4) continue;
            const auto &hi=bins[a], &lo=bins[b];
            count[5]+=hi.size*lo.size;
            sum5+=65536*hi.sum*lo.size + lo.sum*hi.size;
        }
    }
    assert(!(sum5&1));
    count[6]=count[5]+sum5/2;
    std::cout<<"height,count,maximum\n";
    for(unsigned h=0;h<=6;h++) {
        std::cout<<h<<','<<count[h]<<',';
        if(h<6) std::cout<<(U(1)<<(1u<<h));
        else std::cout<<"18446744073709551616";
        std::cout<<'\n';
    }
}
