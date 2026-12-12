// Exhaust all binary words, up to complementation, using exact Abelian square types.
// Build g++ -std=c++17 -O3 -mavx2 verify.cpp -o verify
#include <algorithm>
#include <immintrin.h>
#include <iostream>
#include <cstdint>
#include <chrono>
using namespace std;
constexpr int MAX=120;
uint8_t freq[MAX*64];
uint8_t seq[MAX+64], evenodd[2][MAX+64];
long long visits, completions, mixed, forbidden;
int n;
// Each type is a half-length b and a half-one-count y. The suffix length 2*b
// has this type precisely when 2*p[i-b]-p[i-2*b] equals p[i] for prefix length i.
static inline uint32_t compare32(const uint8_t* tail,const uint8_t* parity,uint8_t y) {
  __m256i a = _mm256_loadu_si256((const __m256i*)(tail-32));
  __m256i b = _mm256_loadu_si256((const __m256i*)(parity-32));
  __m256i c = _mm256_sub_epi8(_mm256_add_epi8(a,a),b);
  return _mm256_movemask_epi8(_mm256_cmpeq_epi8(c,_mm256_set1_epi8(y)));
}
void dfs(int before, int budget,bool hasMix,bool hasPair){
  visits++;
  if(before==n){
    completions++;
    if(hasMix)mixed++;
    if(budget || (hasMix&&hasPair)){
      forbidden++;
      for(int i=1;i<=n;i++)cerr<<int(seq[64+i]-seq[63+i]);
      cerr<<" budget="<<budget<<endl;
    }
    return;
  }
  int i=before+1;
  uint8_t *t=seq+64+i,*e=evenodd[i%2]+64+i/2;
  int cap=2-(i==1);
  for(int bit=0;bit<cap;bit++){
    int z=t[-1]+bit;
    uint64_t seen=compare32(t,e,z);
    seen<<=32;
    if(i>=66)seen|=compare32(t-32,e-32,z);
    seen&=(~uint64_t(0) << (64-max(1,i/2)));
    if(i==1)seen=0;
    bool hm=hasMix,hd=hasPair;
    int added[64],count=0;
    while(seen){
      int b=__builtin_clzll(seen)+1;
      seen^=(uint64_t(1)<<(64-b));
      int y=z-t[-b],idx=64*b+y;
      if(!freq[idx]){
        if(count==budget){count++;break;}
        freq[idx]=1;
        added[count++]=idx;
        if(0<y&&y<b)hm=true;
        if(b==1)hd=true;
      }
    }
    if(count<=budget){
      *t=*e=z;
      dfs(i,budget-count,hm,hd);
    }
    else count--;
    while(count)freq[added[--count]]=0;
  }
}
int main(int argc,char**argv){
 for(int k=atoi(argv[1]);k<=atoi(argv[2]);k++){
   visits=completions=forbidden=mixed=0;
   n=4*k+3;
   if(k<0||n>MAX-1)return 1;
   auto start=chrono::steady_clock::now();
   dfs(0,k,false,false);
   double t=chrono::duration<double>(chrono::steady_clock::now()-start).count();
   cout<<"k="<<k<<" n="<<n<<" prefixes="<<visits<<" full="<<completions<<" mixed="<<mixed<<" failures="<<forbidden<<" sec="<<t<<endl;
   if(completions!=1+(k!=0)||mixed!=int(k!=0)||forbidden!=0)return 1;
 }
}
