#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using u64 = uint64_t;
int mpow(int base, int exponent, int p) {
    u64 a=base, b=1;
    while(exponent) { if(exponent&1)b=b*a%p; a=a*a%p; exponent>>=1; }
    return int(b);
}
struct State { uint32_t u,v; bool seen; };
int main(int argc,char** argv) {
    if(argc!=3)return 2;
    const int L=std::stoi(argv[1]), limit=std::stoi(argv[2]);
    if(L%3 || L>10080 || limit>1000000)return 2;
    std::vector<bool> prime(limit+1,true);
    for(int i=2;i*i<=limit;++i)if(prime[i])for(int j=i*i;j<=limit;j+=i)prime[j]=false;
    std::vector<State> candidates;
    for(int i=2;i<L;i+=3)for(int j=1;j<L;j+=3)candidates.push_back({(unsigned)i,(unsigned)j,false});
    std::cout<<"period "<<L<<", after mod 7 and 13: "<<candidates.size()<<"\n";
    for(int p=7;p<=limit;++p) {
        if(!prime[p]||mpow(4,L,p)!=1||mpow(9,L,p)!=1)continue;
        std::vector<u64> four(L,1), nine(L,3);
        for(int k=1;k<L;k++){four[k]=four[k-1]*4%p; nine[k]=nine[k-1]*9%p;}
        std::vector<unsigned char> rule(p,0);
        for(int s=0;s<p;s++) {
            u64 m=(u64)s*s%p;
            if(s==1||s==p-1||m==2||m==(u64)p-2||m==3)rule[s]=1;
            if(m==(u64)p-1)rule[s]=2;
        }
        const auto old=candidates.size();
        candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[&](State& t){
            auto r=rule[(four[t.u]*nine[t.v])%p];
            if(r==1)return true;
            if(r==2 && t.seen)return true;
            if(r==2)t.seen=true;
            return false;
        }),candidates.end());
        if(old!=candidates.size())std::cout<<p<<" leaves "<<candidates.size()<<"\n";
        if(candidates.empty())break;
    }
    std::cout<<"remaining "<<candidates.size()<<"; first representatives:";
    for(unsigned i=0;i<std::min<size_t>(candidates.size(),8);i++)std::cout<<" ("<<candidates[i].u<<","<<candidates[i].v<<")";
    std::cout<<"\n";
}
