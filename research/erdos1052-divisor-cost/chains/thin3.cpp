// Finite exclusion of infinite prime supports with <=3 leaves.
// Same branch choices as thin.py. See pairs.md for why they are exhaustive.
// g++ -O3 -std=c++17 thin3.cpp -lgmpxx -lgmp -o thin3
#include <gmpxx.h>
#include <string>
#include <cstdint>
#include <iostream>
#include <array>
#include <algorithm>
#include <stdexcept>
#include <cstdlib>
#include <limits>
#include <chrono>
using namespace std;
using W=unsigned long;
using Wide=unsigned __int128;
using Z=mpz_class;
static_assert(numeric_limits<W>::digits==64);
static_assert(numeric_limits<int>::digits>=31);

// Direct mapped memoization of Fermat tests. Only hash formation wraps.
// A collision overwrites the slot after comparing the full original integer.
// Modular products of two words use a double-width unsigned integer.
constexpr W M=1ul<<22;
static W cache[M];
static bool pass[M];
bool fermat(W n){
    for(W p:{3,5,7}){
        if(n==p)return true;
        if(n%p==0)return false;
    }
    for(W a:{2,3,5,7}){
        W y=1;
        for(W b=n-1;b;b>>=1){
            if(b&1)y=Wide(y)*a%n;
            a=Wide(a)*a%n;
        }
        if(y!=1)return false;
    }
    return true;
}
bool possible(W n){
    if(n<5 || !(n&1) || n%3==0)return false;
    W key=(n*11400714819323198485ul)>>(64-22);
    if(cache[key]!=n){
        cache[key]=n;
        pass[key]=fermat(n);
    }
    return pass[key];
}
static Z three[512];
static W calls=0,depth_max=0;
using Front=array<W,3>;

using BigFront=array<Z,3>;
static W bigCalls;
bool possible_big(const Z& n){
    if(mpz_fits_ulong_p(n.get_mpz_t()))return possible(n.get_ui());
    Z y, b=n-1;
    for(int a:{2,3,5,7}){
        Z x=a;
        mpz_powm(y.get_mpz_t(),x.get_mpz_t(),b.get_mpz_t(),n.get_mpz_t());
        if(y!=1)return false;
    }
    return true;
}
// f consists of the pending vertices in increasing order. The number
// of pending vertices plus the unused leaf allowance never exceeds three.
// h is remaining ternary cost. B=2^b already includes the initial dyadic
// normalization. E/A is exactly the outstanding inverse abundance deficit.
//
// For the next prime z, A/E < z+1 < 2*C*A/E with C=size+leaves.
// We store the lower bound lo for z and the upper bound hi for z+1.
// Powers of two in the permitted interval are enumerated for every
// subset of f and each affordable charge s. No threshold is a pruning
// heuristic. Hitting a resource guard aborts the current result.
void search_big(const BigFront& f,int size,int leaves,int h,int b,int depth){
    if(++calls>1000000000ul || depth>256)throw runtime_error("resource guard");
    ++bigCalls;
    Z A=three[h+1];
    for(int i=0;i<size;i++)A*=f[i];
    Z E=A-(Z(1)<<b);
    if(E<=0)return;
    depth_max=max(depth_max,W(depth));
    int C=size+leaves;
    Z hi=(A*(2*C)-1)/E;
    Z lo=A/E;
    if(lo<5)lo=5;
    if(size && lo<=f[size-1])lo=f[size-1]+1;
    if(lo>=hi)return;
    if(mpz_sizeinbase(hi.get_mpz_t(),2)>16384)throw runtime_error("bit guard");
    for(int mask=leaves?0:1;mask<(1<<size);++mask){
        Z factor=1;
        BigFront kept{};
        int count=0;
        for(int i=0;i<size;i++){
            if(mask&(1<<i))factor*=f[i];
            else kept[count++]=f[i];
        }
        int rem=leaves-(mask==0);
        for(int s=0;s<=h && 2*factor<=hi;s++,factor*=3){
            Z base=lo/factor;
            int t=mpz_sizeinbase(base.get_mpz_t(),2);
            for(Z v=factor<<t;v<=hi;v*=2,t++){
                Z q=v-1;
                if(possible_big(q)){
                    kept[count]=q;
                    search_big(kept,count+1,rem,h-s,b+t,depth+1);
                }
            }
        }
    }
}

// Fast path with the same search. A, E, hi and the division A/E
// are always computed exactly with GMP. Once hi exceeds one word,
// use GMP for the entire subtree, including its frontier vertices.
void search(Front f,int size,int leaves,int h,int b,int depth){
    if(++calls>1000000000ul || depth>256)throw runtime_error("resource guard");
    Z A=three[h+1];
    for(int i=0;i<size;i++)A*=f[i];
    Z E=A-(Z(1)<<b);
    if(E<=0)return;
    depth_max=max(depth_max,W(depth));
    int C=size+leaves;
    Z upper=(A*(2*C)-1)/E;
    if(!mpz_fits_ulong_p(upper.get_mpz_t())){
        BigFront large{};
        for(int z=0;z<size;z++)large[z]=f[z];
        --calls;
        return search_big(large,size,leaves,h,b,depth);
    }
    W hi=upper.get_ui(); // maximum z+1
    if(hi<=5 || (size && hi-1<=f[size-1]))return;
    // C >= 1 and E >= 1 imply floor(A/E) <= hi. The preceding
    // test also establishes that the last frontier prime plus 1 fits.
    Z floor=A/E;
    W lo=max(size?f[size-1]+1:5ul,floor.get_ui()); // minimum z
    if(lo>=hi)return;
    for(int mask=leaves?0:1;mask<(1<<size);++mask){
        W factor=1;
        Front kept{};
        int count=0;
        bool too_big=false;
        for(int i=0;i<size;i++){
            if(mask&(1<<i)){
                if(factor>hi/f[i]){too_big=true;break;}
                factor*=f[i];
            }else kept[count++]=f[i];
        }
        if(too_big)continue;
        int rem=leaves-(mask==0);
        for(int s=0;s<=h && factor<=hi/2;s++){
            W base=lo/factor;
            // Bit length gives the first t >= 1 with factor*2^t > lo.
            // Guard the shifts and all later products before evaluating.
            int t=base?64-__builtin_clzl(base):1;
            if(t<64 && factor<=(hi>>t)){
                W v=factor<<t;
                for(;;){
                    W q=v-1;
                    if(possible(q)){
                        kept[count]=q;
                        search(kept,count+1,rem,h-s,b+t,depth+1);
                    }
                    if(v>hi/2)break;
                    v*=2;t++;
                }
            }
            if(factor>hi/3)break;
            factor*=3;
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    int low=stoi(argv[1]),high=stoi(argv[2]);
    if(low<0 || high>510 || high<low)return 1;
    three[0]=1;
    for(int i=1;i<=high+1;i++)three[i]=3*three[i-1];
    auto start=chrono::steady_clock::now();
    for(int j=low;j<=high;j++){
        calls=depth_max=bigCalls=0;
        try{
#ifdef RECHECK
            search_big({},0,3,j,mpz_sizeinbase(three[j+1].get_mpz_t(),2)-1,0);
#else
            search({},0,3,j,mpz_sizeinbase(three[j+1].get_mpz_t(),2)-1,0);
#endif
        }catch(exception const &e){
            cerr<<"unresolved "<<j<<": "<<e.what()<<" after "<<calls<<endl;
            return 2;
        }
        // Output a row only after every branch has been exhausted.
        cout<<3<<" "<<j<<" "<<calls<<" "<<depth_max<<" "<<bigCalls<<endl;
        cerr<<j<<" total elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
