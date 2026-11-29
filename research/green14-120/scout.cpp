#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U = unsigned long long;
constexpr int N=218,K=4;
struct B { std::array<U,K> w{}; void add(int i){w[i/64]|=1ull<<(i%64);} void del(int i){w[i/64]&=~(1ull<<(i%64));} bool has(int i)const{return (w[i/64]>>(i%64))&1;} };
struct AP { B bits; std::array<int,15> idx; };
std::vector<AP> aps;
B incompatible[N][N];
unsigned long long nodes=0,limit=0;
int depthMax=0;
bool sat=false;
void dfs(B red,B avail,int dep){
 if(sat||nodes>=limit)return;
 nodes++;depthMax=std::max(depthMax,dep);
 if(nodes%1000000==0){std::printf("nodes %llu depth max %d\n",nodes,depthMax);std::fflush(stdout);}
 int best=16;const AP* chosen=nullptr;
 for(auto& ap:aps){
  bool hit=false;int c=0;
  for(int i=0;i<K;i++){ if(red.w[i]&ap.bits.w[i]){hit=true;break;} c+=std::popcount(avail.w[i]&ap.bits.w[i]);}
  if(hit)continue;
  if(!c)return;
  if(c<best){best=c;chosen=&ap;}
 }
 if(!chosen){sat=true;return;}
 for(int p:chosen->idx)if(avail.has(p)){
  B next=avail, rr=red;rr.add(p);
  for(int k=0;k<K;k++){U v=red.w[k];while(v){int q=k*64+std::countr_zero(v);v&=v-1;for(int w=0;w<K;w++)next.w[w]&=~incompatible[p][q].w[w];}}
  next.del(p);dfs(rr,next,dep+1);avail.del(p);
 }
}
int main(int argc,char** argv){
 int p=std::atoi(argv[1]);limit=argc>2?std::strtoull(argv[2],nullptr,10):1000000000000ull;
 for(int d=1;14*d<N;d++)for(int a=0;a+14*d<N;a++){AP row;for(int k=0;k<15;k++){row.idx[k]=a+k*d;row.bits.add(a+k*d);}aps.push_back(row);}
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y){for(int z:{2*x-y,2*y-x,(x+y)%2?-1:(x+y)/2})if(z>=0&&z<N)incompatible[x][y].add(z);}
 B red,avail;for(int i=0;i<N;i++)if(!(i>=108&&i<=p)&&i!=217)avail.add(i);red.add(p);
 auto t=std::chrono::steady_clock::now();dfs(red,avail,0);
 std::printf("p=%d nodes=%llu limit=%llu max-depth=%d sat=%d elapsed=%.2fs\n",p,nodes,limit,depthMax,sat,std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count());
}
