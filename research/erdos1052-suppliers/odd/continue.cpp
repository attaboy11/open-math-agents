// Exhaust all supplier continuations from fixed.py. See README.md.
// C++17, GCC/Clang on a 64-bit system with GMP and unsigned __int128.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "The assertions are part of the certificate"
#endif
using namespace std;
using Z = mpz_class;
using W = unsigned __int128;
using U = uint64_t;
constexpr int bits = 110;
constexpr W cap = W(1)<<bits;
const Z bigcap = Z(1)<<bits;
static_assert(sizeof(unsigned long)==8);
Z wide(W x) {
    if (!(x>>64)) return Z((unsigned long)x);
    return (Z((unsigned long)(x>>64))<<64) + (unsigned long)x;
}
W narrow(const Z& x) {
    assert(x>=0 && x<bigcap);
    if (mpz_fits_ulong_p(x.get_mpz_t())) return x.get_ui();
    return (W(Z(x>>64).get_ui())<<64) | x.get_ui();
}
int length(W v) {
    assert(v);
    if (v>>64) return 128-__builtin_clzll(U(v>>64));
    return 64-__builtin_clzll(U(v));
}

U nodes=0, tests=0, special=0;
int peak=0;
Z highest=0;
// Only necessary conditions for a prime. Pseudoprimes stay in the search.
bool keep(W p) {
    tests++;
    assert(p>1000);
    if(p<10000000) {
        static const vector<char> table=[]() {
            vector<char> t(10000000,true);
            for(U i=2;i*i<t.size();i++) if(t[i])
                for(U j=i*i;j<t.size();j+=i) t[j]=false;
            return t;
        }();
        return table[U(p)];
    }
    if (!(p>>64)) {
        U q=p;
        if (!(q%5 && q%7 && q%11 && q%13 && q%17 && q%19 && q%23 &&
              q%29 && q%31 && q%37 && q%41 && q%43 && q%47 && q%53 &&
              q%59 && q%61 && q%67 && q%71 && q%73 && q%79 && q%83 &&
              q%89 && q%97)) return false;
    } else {
        for (int d:{5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
            if(p%d==0) return false;
    }
    Z m=wide(p), e=m-1, r;
    for(int a:{2,3,5,7}) {
        mpz_powm(r.get_mpz_t(),Z(a).get_mpz_t(),e.get_mpz_t(),m.get_mpz_t());
        if (r!=1) return false;
    }
    return true;
}


struct Candidate { W x, y; U mask; bool ordinary; };
U skips=0;
struct State {
    vector<W> free;
    Z A, L;
    W last,lo,hi;
    int slack;
    vector<Candidate> choices;
    void consider(W x,W y,U mask,bool ordinary) {
        assert(x>=lo && x<=hi && x%y==0);
        if (keep(x-1)) choices.push_back({x,y,mask,ordinary});
    }
    void extend(W x,W y,U mask,bool ordinary) const {
        W q=x-1;
        State next;
        next.last=q;
        next.slack=slack-ordinary;
        next.A=(A/wide(y))*wide(q);
        next.L=L*wide(x/y);
        next.free.reserve(free.size()+1);
        for(size_t i=0;i<free.size();i++) if(!((mask>>i)&1)) next.free.push_back(free[i]);
        next.free.push_back(q);
        next.visit();
    }
    void subsets(W y,size_t start,U mask) {
        // q+1 = 2^a y for nonsuppliers. The parity forces q = 1 mod 3.
        int a=max(1,length(lo)-length(y));
        if((a&1)!=(y%3==1)) ++a;
        for(W x=y<<a;x<=hi;x<<=2) if(x>=lo) consider(x,y,mask,false);
        // q+1 = 2^b 3^v y for an additional ordinary supplier.
        if(slack) {
            for(W base=3*y;2*base<=hi;base*=3) {
                int b=max(1,length(lo)-length(base));
                for(W x=base<<b;x<=hi;x<<=1) if(x>=lo) consider(x,y,mask,true);
            }
        }
        for(size_t j=start;j<free.size();j++) {
            if(free[j]>(hi/2)/y) break;
            subsets(y*free[j],j+1,mask|(U(1)<<j));
        }
    }

    void visit() {
        assert(++nodes < 20000000000ULL && free.size()<63 && slack>=0 && slack<=2);
        Z D=A-L;
        if(D<=0) return;
        peak=max(peak,length(last));
        // At scale hi+1 the true deficit is strictly larger than K.
        U K=3*free.size()+7+3*slack;
        Z high=(A*K)/D;
        assert(high<(bigcap>>2));
        if(high>highest) highest=high;
        hi=narrow(high);
        lo=max(last+2,narrow(Z(A/D+1)));
        if(hi<lo) return;
        subsets(1,0,0);
        if(choices.empty()) return;
        sort(choices.begin(),choices.end(),[](auto& a,auto& b){return a.x>b.x;});
        // Missing paths above hi, Mersennes, the giant and both sources.
        constexpr U scale=4096;
        U total=(2*free.size()+4+2*slack)*scale;
        U per[64]; fill(per,per+64,2*scale);
        U charge=2*scale;
        for(auto c:choices) {
            // Ceiling of scale * 2*(hi+1)/x
            U cost=(2*scale*(hi+1)+c.x-1)/c.x;
            if(c.ordinary) {
                assert(charge<=cost);
                total+=slack*(cost-charge);
                charge=cost;
            } else if(c.mask) {
                int i=63-__builtin_clzll(c.mask);
                assert(per[i]<=cost);
                total+=cost-per[i];
                per[i]=cost;
            } else total+=cost;
            // A later ordinary supplier using a new child has
            // successor at least 6*(x-1), hence at least 5*x.
            U later=max(charge,(cost+4)/5);
            if(total+slack*(later-charge)<=K*scale){skips++; continue;}
            extend(c.x,c.y,c.mask,c.ordinary);
        }
    }
};
void solve(int mode,const string& line) {
    istringstream input(line);
    State root;
    set<int> f;
    int spent=mode==1 ? 5 : mode==2 ? 41 : 0;
    root.last=1000;
    root.A=2;root.L=1;
    Z num,den;
    assert(input>>num>>den>>root.slack);
    root.A*=den;root.L*=num;

    int p,prev=3;
    while(input>>p) {
        assert(p>prev && p<=1000); prev=p;
        
        int q=p+1;
        root.A*=p;root.L*=q;
        while(q%2==0) q/=2;
        while(q%3==0) q/=3;
        for(int i=5;i<=q;i++) if(q%i==0) {
            assert(f.erase(i)==1);
            root.A/=i; root.L/=i; q/=i;
        }
        assert(q==1);
        if(p!=spent) f.insert(p);
    }
    assert(input.eof() && prev>3 && root.slack>=0 && root.slack<=2);
    root.free.assign(f.begin(),f.end());
    root.visit();
}
int main(int argc,char**argv){
    assert(argc==2);
    int mode=0; assert(mode==0);

    string line; int rows=0;
    while(getline(cin,line)) {
        solve(mode,line); rows++;
        if(rows%100==0 || rows<=10) cerr<<"prefixes "<<rows<<" visits "<<nodes<<" peak "<<peak<<endl;
    }
    assert(cin.eof());
    assert(rows==stoi(argv[1]));
    cout<<"mode "<<mode<<" prefixes "<<rows<<" states "<<nodes
        <<" tests "<<tests<<" skips "<<skips<<" peak-bits "<<peak<<" max-hi "<<highest<<endl;
}
