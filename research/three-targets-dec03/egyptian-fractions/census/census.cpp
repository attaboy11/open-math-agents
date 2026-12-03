#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U = uint64_t;
vector<unsigned> primes;

vector<pair<U,unsigned>> factor(U n) {
    vector<pair<U,unsigned>> fac;
    for (U p : primes) {
        if(p*p>n) break;
        if(n%p)continue;
        unsigned k=0;
        do{n/=p;++k;}while(n%p==0);
        fac.emplace_back(p,k);
    }
    if(n>1)fac.emplace_back(n,1);
    return fac;
}
vector<U> divisors(U n) {
    vector<U> ds{1};
    for(auto [p,k]:factor(n)){
        auto old=ds.size();
        for(U h=1;k--;){
            h*=p;
            for(size_t j=0;j<old;j++)ds.push_back(h*ds[j]);
        }
    }
    return ds;
}
bool allowed_shift(unsigned n) {
    for(auto [p,k]:factor(n))if(p%4==3)return false;
    return true;
}
struct Shape{
    U m,c,d,modulus;
    vector<U> s;
};
Shape get_shape(U m){
    U c=1,d=1;
    for(auto [p,k]:factor(m)){
        if(k%2)d*=p;
        for(unsigned i=0;i<k/2;i++)c*=p;
    }
    auto s=divisors(4*m+1);
    sort(s.begin(),s.end());
    return {m,c,d,4*c*d,s};
}
struct Witness{int kind; U a,k,s,q,min_raw_a;};
Witness check(const Shape& h,U p){
    U M=h.modulus;
    for(auto s:h.s)if((p+s)%M==0) return {2,0,(4*h.m+1)/s,s,0,0};
    U best=~U(0),least_raw=~U(0);
    for(auto q:divisors(4*h.m*p+1))if((q+1)%M==0){
        best=min(best,q);
        U a=(q+1)/M;
        least_raw=min(least_raw,a/gcd(h.c,a));
    }
    if(best!=~U(0))return {1,(best+1)/M,0,0,best,least_raw};
    return {0,0,0,0,0,0};
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    unsigned bound=stoul(argv[1]),max_m=stoul(argv[2]),a_cap=stoul(argv[3]);
    if(bound<100||bound>1000000000||max_m<1||max_m>20000)return 2;
    unsigned top=bound+4;
    vector<bool> prime(top+1,true);prime[0]=prime[1]=false;
    for(U p=2;p*p<=top;p++)if(prime[p])for(U j=p*p;j<=top;j+=p)prime[j]=false;
    // Trial division requires every prime through sqrt(4*max_m*bound+1).
    U maxN=4ULL*max_m*bound+1;
    for(U i=2;i<=top && (i-1)*(i-1)<=maxN;i++)if(prime[i])primes.push_back(i);
    assert(U(top)*top>maxN);
    vector<Shape> shapes;for(U m=1;m<=max_m;m++)shapes.push_back(get_shape(m));
    cout<<"p,m,kind,c,d,a,k,s,q,bounded_m\n";
    unsigned population=0,guard1=0,guard2=0,passed=0;
    for(U p=49;p<=bound;p+=120) {
        if(!prime[p])continue;
        ++population;
        if(!allowed_shift(p+1))continue;
        ++guard1;
        if(!allowed_shift(p+4))continue;
        ++guard2;
        Witness first{}; Shape h0{};U bm=0;
        for(auto &h:shapes){
            auto w=check(h,p);
            if(!first.kind && w.kind){first=w;h0=h;++passed;}
            if(w.kind && (w.kind==2 || w.min_raw_a<=a_cap)){bm=h.m;break;}
        }
        cout<<p<<','<<h0.m<<','<<first.kind<<','<<h0.c<<','<<h0.d<<','<<first.a<<','<<first.k<<','<<first.s<<','<<first.q<<','<<bm<<'\n';
    }
    cerr<<"prime_cutoff "<<bound<<" cost_cap "<<max_m<<" fixed_a_cap "<<a_cap<<" prime_class "<<population<<" first_guard "<<guard1<<" both_guards "<<guard2<<" witnesses "<<passed<<'\n';
}
