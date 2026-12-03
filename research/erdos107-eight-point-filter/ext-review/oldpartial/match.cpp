// Decide whether a complete order type extends a prescribed partial order type under any
// bijection. Both global signs are tested. Necessary pair side counts prune the finite search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
using namespace std;
constexpr int n=32;
using U=uint32_t;
using S=array<U,n>;
signed char src[n][n][n],dst[n][n][n]; int flip=1,assignment[n]; long long nodes=0;
U compat[n][n][n]; // possible target v for old j when old i maps to target u
void fill(signed char mat[n][n][n],int i,int j,int k,int v){
   mat[i][j][k]=mat[j][k][i]=mat[k][i][j]=v;
   mat[j][i][k]=mat[i][k][j]=mat[k][j][i]=-v;
}
void precompute(){
    int right[n][n]={};
    for(int u=0;u<n;u++)for(int v=0;v<n;v++)for(int w=0;w<n;w++)right[u][v]+=(dst[u][v][w]==flip);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        int lo=0,hi=n-2;for(int k=0;k<n;k++){lo+=(src[i][j][k]>0);hi-=(src[i][j][k]<0);}
        for(int u=0;u<n;u++){U vset=0;for(int v=0;v<n;v++)if(v!=u && lo<=right[u][v] && right[u][v]<=hi)vset|=U(1)<<v;
            compat[i][j][u]=vset;}
    }
}
bool augment(int i,const S& E,int m[n],U& visit){
    U xs=E[i]&~visit;
    while(xs){int v=__builtin_ctz(xs);U b=U(1)<<v;xs^=b;if(visit&b)continue;visit|=b;
       if(m[v]<0||augment(m[v],E,m,visit)){m[v]=i;return true;}
    }return false;
}
bool possible(const S& E,U &bad){
    int m[n];fill_n(m,n,-1);int order[n];iota(order,order+n,0);
    sort(order,order+n,[&](int i,int j){return __builtin_popcount(E[i])<__builtin_popcount(E[j]);});
    for(int i:order){
        U visit=0;
        if(!augment(i,E,m,visit)){
            bad=U(1)<<i;
            for(;;){
                U neighbors=0;for(int k=0;k<n;++k)if(bad>>k&1U)neighbors|=E[k];
                U next=bad;
                for(U bits=neighbors;bits;bits&=bits-1){
                    int target=__builtin_ctz(bits);
                    if(m[target]<0)throw logic_error("augmenting path overlooked");
                    next|=U(1)<<m[target];
                }
                if(next==bad){if(__builtin_popcount(neighbors)>=__builtin_popcount(bad))throw logic_error("invalid Hall obstruction");break;}
                bad=next;
            }
            return false;
        }
    }
    return true;
}
bool exclude(S &D){
    bool progress=true;
    while(progress){
        progress=false;
        for(int i=0;i<n;i++)for(U a=D[i];a;){
            int u=__builtin_ctz(a);U bit=U(1)<<u, bad=0;a^=bit;
            S E=D;E[i]=bit;
            for(int j=0;j<n;j++)if(j!=i){E[j]&=compat[i][j][u];if(!E[j]){bad=U(1)<<j;break;}}
            if(bad || !possible(E,bad)){
                cout<<"R "<<i<<" "<<u<<" "<<bad<<"\n";
                D[i]&=~bit;if(!D[i])return true;progress=true;
            }
        }
    }return false;
}
int main(int argc,char** argv){
    if(argc!=3)return 1;ifstream pp(argv[1]);array<long long,33>X,Y;
    for(int i=0;i<33;i++)if(!(pp>>X[i]>>Y[i]))return 2;
    for(int drop:{10,11,12,13,14,15,32}){
        array<int,n> ids;int s=0;for(int j=0;j<33;j++)if(j!=drop)ids[s++]=j;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
            int a=ids[i],b=ids[j],c=ids[k];long long z=(X[b]-X[a])*(Y[c]-Y[a])-(Y[b]-Y[a])*(X[c]-X[a]);if(!z)return 3;
            fill(dst,i,j,k,z>0?1:-1);
        }
        ifstream f(argv[2]);string name;int count;
        while(f>>name>>count){
            for(auto &r:src)for(auto &s:r)fill_n(s,n,0);
            for(int l=0;l<count;l++){int i,j,k,v;f>>i>>j>>k>>v;fill(src,i,j,k,v);}
            for(int sg:{1,-1}){
                flip=sg;precompute();S D;D.fill(~U(0));
                cout<<"B "<<drop<<" "<<name<<" "<<sg<<"\n";
                if(!exclude(D))return 4;
                cout<<"Q\n";
            }
        }
    }
}
