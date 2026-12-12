// OEIS A268084. Enumerate pair patterns with at most k certified types.
// Credits and proof of pruning safety in README.md.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <set>
using namespace std;
constexpr int K=32, N=2*K+1, H=2*N+1;
int y[H],seen[N+1][H];
char word[N+1];
int k,n,total;
uint64_t visited,pruned,leaves;
set<string> expected;
int codes[2*H*H],top;
constexpr int hole=100000;
void appendPoint(int i,int value){
    y[i]=value;
    if(value==hole)return;
    for(int h=1;2*h<=i;h++){
        const int a=y[i-2*h],b=y[i-h];
        if(a==hole||b==hole||a+value!=2*b)continue;
        const int z=N+value-b;
        if(!seen[h][z]){
            seen[h][z]=1;
            codes[top++]=h*H+z;
            if(++total>k)return;
        }
    }
}
void visit(int p,bool positive){
    ++visited;
    if(total>k){++pruned;return;}
    if(p==n){
        ++leaves;
        if(total!=k || !expected.erase(string(word,n))){
            fprintf(stderr,"unexpected k=%d count=%d %.*s\n",k,total,n,word);
            exit(2);
        }
        return;
    }
    const int i=2*p,old=top;
    for(int d=positive?-1:0;d<=1;d++){
        word[p]="-.+"[d+1];
        appendPoint(i+1,d==0?hole:y[i]+d);
        if(total<=k)appendPoint(i+2,y[i]+2*d);
        visit(p+1,positive||d!=0);
        while(top>old){
            const int code=codes[--top];
            seen[code/H][code%H]=0;
            --total;
        }
    }
}
int main(int argc,char**argv){
    int last=argc>1?atoi(argv[1]):12;
    if(last<1||last>K)return 1;
    printf("k,pairs,visited_prefixes,pruned_prefixes,surviving_words\n");
    for(k=1;k<=last;k++){
        n=2*k+1;
        expected.clear();
        expected.insert(string(n,'.'));
        for(int a=1;a<=k;a++){
            const string x(a,'+'),p=x+string(k-a,'-');
            expected.insert(x+string(n-2*a,'.')+x);
            expected.insert(p+"."+p);
        }
        assert(int(expected.size())==2*k);
        visited=pruned=leaves=0;
        visit(0,false);
        if(!expected.empty()){fprintf(stderr,"missing pattern at k=%d\n",k);return 3;}
        printf("%d,%d,%llu,%llu,%llu\n",k,n,(unsigned long long)visited,(unsigned long long)pruned,(unsigned long long)leaves);
        fflush(stdout);
    }
}
