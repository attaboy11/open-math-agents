// Exhaust all supplier continuations from the initial conditions. See README.md.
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
bool test(W p) {
    tests++;
    assert(p>=5);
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
    for(int a:{2,3}) {
        mpz_powm(r.get_mpz_t(),Z(a).get_mpz_t(),e.get_mpz_t(),m.get_mpz_t());
        if (r!=1) return false;
    }
    return true;
}


bool keep(W p) {
    if (p>>63 || p<10000000) return test(p);
    // Memoize only on full equality. Top bit records a failure.
    static U memo[1U<<22];
    U& v=memo[(U(p)*11400714819323198485ULL)>>(64-22)];
    if ((v & ((U(1)<<63)-1))==p) return !(v>>63);
    bool b=test(p);
    v=U(p) | (U(!b)<<63);
    return b;
}


int exponent;
U states[64],rejects[64];
struct State {
    vector<W> free;
    Z A, L;
    W last,lo,hi;
    int left;
    void consider(W x,W y,U mask) const {
        assert(x>=lo && x<=hi && x%y==0);
        W q=x-1;
        if(!keep(q)) return;
        if (exponent==11 && (q==7||q==17||q==67||q==83||q==331||q==661))return;
        if (exponent==13 && (q==5||q==7||q==13||q==17||q==19||q==103||q==617||q==398581))return;
        if (exponent==19 && (q==5||q==7||q==11||q==13||q==23||q==31||q==131||q==389||q==2851||q==101917))return;
        State next;
        next.last=q;
        next.left=left-1;
        next.A=(A/wide(y))*wide(q);
        next.L=L*wide(x/y);
        next.free.reserve(free.size()+1);
        for(size_t i=0;i<free.size();i++) if(!((mask>>i)&1)) next.free.push_back(free[i]);
        next.free.push_back(q);
        next.visit();
    }
    void subsets(W y,size_t start,U mask) const {
        for(W base=y;2*base<=hi;base*=3) {
            int b=max(1,length(lo)-length(base));
            for(W x=base<<b;x<=hi;x<<=1)
                if(x>=lo && x%3!=1)consider(x,y,mask);
        }
        for(size_t j=start;j<free.size();j++) {
            if(free[j]>(hi/2)/y) break;
            subsets(y*free[j],j+1,mask|(U(1)<<j));
        }
    }
    void visit() {
        assert(++nodes < 20000000000ULL && free.size()<63 && left>=0);
        states[left]++;
        Z D=A-L;
        assert(D>0);
        peak=max(peak,length(last));
        Z high=(A*(left+1))/D;
        assert(high<bigcap);
        if(high>highest) highest=high;
        // With one prime remaining A must exceed 2^350.
        // After a first extension A' <= A * high. The projection
        // allows j further choices using A'' <= (j+1) (A')^2.
        if (left>=1 && left<=6) {
            static constexpr int cut[7]={0,350,350,174,86,41,19};
            Z bound=left==1 ? A : A*high;
            if (mpz_sizeinbase(bound.get_mpz_t(),2)<=cut[left]) {
                rejects[left]++;return;
            }
        }
        if(!left)return;
        hi=narrow(high);
        lo=max(last+2,narrow(Z(A/D+1)));
        if(hi>=lo) subsets(1,0,0);
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int size=stoi(argv[1]);
    exponent=stoi(argv[2]);
    assert(size>=10 && size<=62);
    State r;
    r.last=3;r.left=size;
    if(exponent==11){r.A=2*6561;r.L=8192;r.left-=6;}
    else if(exponent==13){r.A=2*19683;r.L=32768;r.left-=8;}
    else if(exponent==19){r.A=2*4782969;r.L=8388608;r.left-=10;}
    else{assert(exponent==0);r.A=2;r.L=1;}
    r.visit();
    cout<<"exponent "<<exponent<<" size "<<size<<" states "<<nodes
        <<" peak-bits "<<peak<<" max-hi "<<highest<<endl;
    for(int j=r.left;j>=0;j--)cout<<j<<" "<<states[j]<<" "<<rejects[j]<<endl;
}
