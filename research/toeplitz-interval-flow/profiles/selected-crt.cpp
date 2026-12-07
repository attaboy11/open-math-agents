#include <bit>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::uint64_t;
int main(int argc,char** argv) {
    const int n=std::atoi(argv[1]),d=std::atoi(argv[2]),lo=std::atoi(argv[3]),hi=std::atoi(argv[4]);
    const unsigned p=std::strtoul(argv[5],nullptr,10);
    std::vector<unsigned> g(n); for(int i=0;i<n;++i) g[i]=std::atoi(argv[6+i]);
    g[d]=g[d+1];
    const unsigned size=1U<<n,full=size-1;
    std::vector<unsigned> a(size),rev(size);
    a[0]=1;
    for(unsigned s=1; s<full; ++s) {
        rev[s]=(rev[s>>1]>>1)|((s&1U)<<(n-1));
        unsigned k=std::popcount(s)-1;
        uint64_t total=0;
        for(unsigned t=s;t;t&=t-1) {
            const unsigned j=std::countr_zero(t);
            total+=uint64_t(a[s^(1U<<j)])*g[std::abs(int(k)-int(j))];
        }
        a[s]=total%p;
    }
    for(const int e:{d+1,d}) {
        __uint128_t total=0;
        for(unsigned s=0;s<full;++s) {
            const int i=std::popcount(s);
            if(i<lo||i>hi+(e==d))continue;
            const unsigned bit=1U<<(i+e);
            if(!(s&bit)) total+=uint64_t(a[s])*a[rev[full^(s|bit)]];
        }
        std::cout<<uint64_t(total%p)<<" ";
    }
    std::cout<<"\n";
}
