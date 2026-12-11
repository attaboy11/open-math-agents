// Exhaust all supplier continuations from suppliers.py. See TAIL.md.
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
array<int,4096> extraExp{};
array<W,71> pow3{};
void initialize() {
    pow3[0]=1;
    for (int i=1;i<71;i++) {
        pow3[i]=3*pow3[i-1];
        if (i>=2) assert(pow3[i]>pow3[i-1]);
    }
    assert(pow3.back()>cap);
    // If y * 3^v = 1 mod 4096, v is uniquely determined below 71.
    for (int y=1;y<4096;y+=2) {
        for (int v=1;v<71;v++) if (((y*U(pow3[v]))&4095)==1) {
            assert(extraExp[y]==0);
            extraExp[y]=v;
        }
    }
}

// Only necessary conditions for a prime. Pseudoprimes stay in the search.
bool keep(W p) {
    tests++;
    assert(p>1000);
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

bool special_root(W p) {
    // Some k >= 12 has 2^(k+1) | p-1 and 3^(2^k) = -1 mod p.
    Z m=wide(p), a=3;
    for(int k=1;k<bits && !((p-1) & ((W(1)<<(k+1))-1));k++) {
        a=a*a%m;
        if(k>=12 && a==m-1) return true;
    }
    return false;
}

enum Kind { Clean, Ordinary, Reserved };
struct State {
    vector<W> free;
    Z A, L;                 // A = twice the uncancelled denominator. L = numerator.
    W last,lo,hi;
    bool mayReserve;
    int slack;              // one extra ordinary supplier is sometimes allowed

    void extend(W x,W y,U mask,Kind kind) const {
        assert(x>=lo && x<=hi && x%y==0);
        W q=x-1;
        if(!keep(q)) return;
        if(kind==Reserved) {
            if(!special_root(q)) return;
            special++;
        }
        State next;
        next.last=q;
        next.slack=slack-(kind==Ordinary);
        next.mayReserve=mayReserve && kind!=Reserved;
        next.A=(A/wide(y))*wide(q);
        next.L=L*wide(x/y);
        next.free.reserve(free.size()+1);
        for(size_t i=0;i<free.size();i++) if(!((mask>>i)&1)) next.free.push_back(free[i]);
        if(kind!=Reserved) next.free.push_back(q);
        next.visit();
    }
    void subsets(W y,size_t start,U mask) const {
        // q+1 = 2^a y for nonsuppliers. The parity forces q = 1 mod 3.
        int a=max(1,length(lo)-length(y));
        if((a&1)!=(y%3==1)) ++a;
        for(W x=y<<a;x<=hi;x<<=2) if(x>=lo) extend(x,y,mask,Clean);
        // q+1 = 2^b 3^v y for an additional ordinary supplier.
        if(slack) {
            for(W base=3*y;2*base<=hi;base*=3) {
                int b=max(1,length(lo)-length(base));
                for(W x=base<<b;x<=hi;x<<=1) if(x>=lo) extend(x,y,mask,Ordinary);
            }
        }
        // q+1 = 2*3^v y for a possible large prime of order 2^(k+1).
        if(mayReserve && hi>=8194) {
            int v=extraExp[y&4095];
            if(v && pow3[v]<=(hi/2)/y) {
                W x=2*pow3[v]*y;
                if(x>=lo) extend(x,y,mask,Reserved);
            }
        }
        for(size_t j=start;j<free.size();j++) {
            if(free[j]>(hi/2)/y) break;
            subsets(y*free[j],j+1,mask|(U(1)<<j));
        }
    }
    void visit() {
        assert(++nodes < 2000000000ULL && free.size()<63 && slack>=0 && slack<=1);
        Z D=A-L;
        if(D<=0) return;
        peak=max(peak,length(last));
        Z high=(A*(2*free.size()+8+2*slack))/D;
        assert(high<bigcap);
        if(high>highest) highest=high;
        hi=narrow(high);
        lo=max(last+2,narrow(Z(A/D+1)));
        if(hi>=lo) subsets(1,0,0);
    }
};
void solve(int mode,const string& line) {
    istringstream input(line);
    State root;
    set<int> f;
    int spent=mode==1 ? 5 : mode==2 ? 41 : 0;
    root.last=1000;
    root.A=2;root.L=1;
    root.slack=mode==3 ? 4 : 5;
    root.mayReserve=mode==3;
    int p,prev=3;
    while(input>>p) {
        assert(p>prev && p<=1000); prev=p;
        root.slack-=(p%3==2);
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
    assert(input.eof() && prev>3 && root.slack>=0 && root.slack<=1);
    root.free.assign(f.begin(),f.end());
    root.visit();
}
int main(int argc,char**argv){
    assert(argc==2);
    int mode=stoi(argv[1]); assert(mode>=1 && mode<=3);
    initialize();
    string line; int rows=0;
    while(getline(cin,line)) {
        solve(mode,line); rows++;
        if(rows%100==0) cerr<<"prefixes "<<rows<<" visits "<<nodes<<" peak "<<peak<<endl;
    }
    assert(cin.eof());
    assert(rows==(mode==1 ? 174 : mode==2 ? 25 : 2222));
    cout<<"mode "<<mode<<" prefixes "<<rows<<" states "<<nodes
        <<" tests "<<tests<<" special "<<special<<" peak-bits "<<peak<<" max-hi "<<highest<<endl;
}
