// Independent AVX2 replay of the partial prefix path. GNU C++17.
// Coefficients in signed bytes. The second difference on present
// positions has absolute value <= 2h <= 122, so byte equality is exact.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include <set>
#include <string>
using namespace std;
constexpr int K=30, M=2*K+1, N=2*M, BASE=64;
constexpr int8_t missing=127;
int8_t points[N+1+BASE], parity[2][M+1+BASE];
bool used[M+1][N+1];
int stackKey[K+4],depth,limit,endPair;
uint64_t visits,pruned,solutions;
set<string> want;
char pat[M+1];

static uint32_t cmp(const int8_t *a,const int8_t *b,int last) {
    // Lane 31 is the nearest candidate. Reject if either endpoint or
    // the midpoint is absent. The new right endpoint is always present.
    auto mid=_mm256_loadu_si256((const __m256i*)(a-32));
    auto early=_mm256_loadu_si256((const __m256i*)(b-32));
    auto hole=_mm256_set1_epi8(missing);
    auto skip=_mm256_or_si256(_mm256_cmpeq_epi8(mid,hole),_mm256_cmpeq_epi8(early,hole));
    auto rhs=_mm256_sub_epi8(_mm256_add_epi8(mid,mid),early);
    auto ok=_mm256_cmpeq_epi8(rhs,_mm256_set1_epi8(last));
    return (uint32_t)_mm256_movemask_epi8(_mm256_andnot_si256(skip,ok));
}
static bool add(int pos,int value){
    auto a=points+BASE+pos;
    auto b=parity[pos%2]+BASE+pos/2;
    *a=*b=(int8_t)value;
    if(value==missing || pos<2)return true;
    uint64_t mask=uint64_t(cmp(a,b,value))<<32;
    if(pos>=66)mask|=cmp(a-32,b-32,value);
    mask&=~uint64_t(0)<<(64-pos/2);
    while(mask){
        int h=__builtin_clzll(mask)+1;
        mask^=uint64_t(1)<<(64-h);
        int d=M+value-a[-h];
        if(!used[h][d]){
            used[h][d]=true;
            stackKey[depth++]=h*(N+1)+d;
            if(depth>limit)return false;
        }
    }
    return true;
}
static void dfs(int p,bool signSeen){
    visits++;
    if(p==endPair){
        solutions++;
        if(depth!=limit || want.erase(string(pat,pat+p))!=1){
            fprintf(stderr,"Unexpected survivor %.*s with %d types.\n",p,pat,depth);
            exit(2);
        }
        return;
    }
    int old=depth,x=points[BASE+2*p];
    for(int v=signSeen?-1:0;v<=1;v++){
        pat[p]="-.+"[v+1];
        if(add(2*p+1,v==0?missing:x+v)&&add(2*p+2,x+2*v))dfs(p+1,signSeen||v!=0);
        else {visits++;pruned++;}
        while(depth>old){
            int z=stackKey[--depth];used[z/(N+1)][z%(N+1)]=false;
        }
    }
}
int main(int argc,char **argv){
    if(argc!=3)return 1;
    int first=atoi(argv[1]),last=atoi(argv[2]);
    if(first<1||last>K||first>last)return 1;
    printf("k,pairs,visited_prefixes,pruned_prefixes,surviving_words\n");
    for(limit=first;limit<=last;limit++){
        endPair=2*limit+1;
        visits=pruned=solutions=0;
        want.insert(string(endPair,'.'));
        for(int a=1;a<=limit;a++){
            string plus(a,'+'),wave=plus+string(limit-a,'-');
            want.insert(wave+"."+wave);want.insert(plus+string(endPair-2*a,'.')+plus);
        }
        dfs(0,false);
        if(!want.empty()||solutions!=2u*limit)return 3;
        printf("%d,%d,%llu,%llu,%llu\n",limit,endPair,(unsigned long long)visits,
            (unsigned long long)pruned,(unsigned long long)solutions);
        fflush(stdout);
    }
}
