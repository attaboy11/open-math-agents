#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using I = std::int64_t;
using W = __int128_t;
constexpr int N = 32;
constexpr int triples = 4960;
struct Point { I x,y; };
using Drawing = std::array<Point,N>;
using Objective = std::pair<int,int>; // numbers of convex sevens and sixes
using Pattern = std::array<std::uint64_t,(triples+63)/64>;
struct Hash {
    size_t operator()(const Pattern &p) const {
        size_t h=1469598103934665603ULL;
        for(auto x:p){ h ^= x; h *= 1099511628211ULL; }
        return h;
    }
};
W det(Point a,Point b,Point c){
    return W(b.x-a.x)*(c.y-a.y)-W(c.x-a.x)*(b.y-a.y);
}
using Signs = signed char[N][N][N];
bool encode(const Drawing &p,Pattern &f,Signs &turn){
    int t=0;
    for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)for(int c=b+1;c<N;++c,++t){
        W v=det(p[a],p[b],p[c]); if(!v)return false;
        int s=v>0?1:-1;
        if(s>0)f[t/64]|=1ULL<<(t%64);
        turn[a][b][c]=turn[b][c][a]=turn[c][a][b]=s;
        turn[a][c][b]=turn[c][b][a]=turn[b][a][c]=-s;
    }
    return true;
}
Objective counts(const Drawing &p,const Signs &turn,std::uint64_t &witness){
    witness=0;
    // A lexicographic (x,y) projection is an infinitesimal shear when x ties.
    std::array<int,N> ord; std::iota(ord.begin(),ord.end(),0);
    std::sort(ord.begin(),ord.end(),[&](int i,int j){
        return std::tie(p[i].x,p[i].y)<std::tie(p[j].x,p[j].y);
    });
    signed char T[N][N][N];
    for(int u=0;u<N;++u)for(int v=u+1;v<N;++v)for(int w=v+1;w<N;++w)
        T[u][v][w]=turn[ord[u]][ord[v]][ord[w]];
    int total[8]={};
    for(int left=0;left+5<N;++left){
        int dp[N][N][2][8], chains[N][2][8]={};
        for(int j=left+1;j<N;++j){
            // Index 2 is the straight segment from left to j.
            chains[j][0][2]=chains[j][1][2]=1;
            for(int k=j+1;k<N;++k){
                int (&a)[2][8]=dp[j][k];
                for(auto &row:a)std::fill(row,row+8,0);
                a[T[left][j][k]>0][3]=1;
                for(int i=left+1;i<j;++i){
                    int side=T[i][j][k]>0;
                    for(int len=4;len<=7;++len)a[side][len]+=dp[i][j][side][len-1];
                }
                for(int side=0;side<2;++side)
                    for(int len=3;len<=7;++len)chains[k][side][len]+=a[side][len];
            }
            // Opposite strict chains with identical endpoints lie on opposite sides
            // of their chord, so every choice gives one polygon and has unique extremes.
            for(int n:{6,7})for(int len=2;len<=n;++len){
                int product=chains[j][0][len]*chains[j][1][n+2-len];
                total[n]+=product;
                if(n!=7 || !product || witness)continue;
                witness=(1ULL<<ord[j]) | (1ULL<<ord[left]);
                for(int side=0;side<2;++side){
                    int length=side ? n+2-len : len;
                    if(length==2)continue;
                    int k=j, mid=left+1;
                    while(!dp[mid][k][side][length])++mid;
                    while(true){
                        witness |= 1ULL<<ord[mid];
                        if(length==3)break;
                        int i=left+1;
                        while(i<mid && ((T[i][mid][k]>0)!=side || !dp[i][mid][side][length-1]))++i;
                        if(i==mid)throw std::logic_error("missing chain");
                        --length;k=mid;mid=i;
                    }
                }
                if(__builtin_popcountll(witness)!=7)throw std::logic_error("incorrect witness");
            }
        }
    }
    return {total[7],total[6]};
}
bool witness_convex(const Signs &turn,std::uint64_t mask){
    std::array<int,7> q{}; int n=0;
    for(int i=0;i<N;++i)if((mask>>i)&1U)q.at(n++)=i;
    if(n!=7)throw std::logic_error("wrong witness size");
    for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)for(int l=k+1;l<7;++l){
        int a=q[i],b=q[j],c=q[k],d=q[l];
        if((turn[b][c][d]>0)+(turn[a][c][d]<0)+(turn[a][b][d]>0)+(turn[a][b][c]<0)!=2)return false;
    }
    return true;
}
using U=std::uint64_t;
struct Core {Drawing p;std::array<int,4> sizes;std::string base;int hex;};
int main(int argc,char**argv){
    if(argc!=4)return 2;std::ifstream f(argv[1]);std::mt19937_64 rng(std::stoull(argv[2]));
    const int n=std::stoi(argv[3]);auto r=[&](int max){return int(rng()%max);};std::vector<Core> base,bank;std::string name;
    std::unordered_set<Pattern,Hash> seen;Signs t;U w;Pattern z;
    while(f>>name){Core a;a.base=name;for(auto &i:a.sizes)f>>i;
        for(int i=0;i<N;i++){I y;f>>y;a.p[i]={I(i)*2048,y*2048};}
        z={};if(!encode(a.p,z,t))return 3;auto score=counts(a.p,t,w);if(score.first)return 4;
        a.hex=score.second;seen.insert(z);base.push_back(a);
    }
    const int seeds=seen.size();auto current=base[0];std::map<std::string,Core> best;
    int accepted=0,blocked=0,duplicates=0,flat=0,loss=0,valid=0,heptfree=0;
    for(int step=0;step<n;step++){
        if(step%180==0){
            if(!bank.empty()&&r(4)==0)current=bank[r(bank.size())];else current=base[r(base.size())];
        }
        bool horiz=r(4)==0;int frozen=r(5);std::array<int,N> v;int lo=0;
        for(int block=0;block<4;block++){
            const int width=current.sizes[block];int shift=(1+r(11))*(r(2)?1:-1),tilt=r(7)-3;
            for(int i=lo;i<lo+width;i++)v[i]=(block==frozen)?0:shift+tilt*(2*(i-lo)-(width-1));
            lo+=width;
        }
        std::vector<I> event;I maxstep=0;for(int i=0;i<N;i++)maxstep=std::max(maxstep,horiz?current.p[i].x:std::abs(current.p[i].y));
        maxstep=std::min<I>(maxstep,1000000);
        for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
            auto A=current.p[a],B=current.p[b],C=current.p[c];W d=det(A,B,C);
            W deriv=horiz?W(v[b]-v[a])*(C.y-A.y)-W(v[c]-v[a])*(B.y-A.y):
                            W(B.x-A.x)*(v[c]-v[a])-W(C.x-A.x)*(v[b]-v[a]);
            if(!deriv||(d>0)==(deriv>0))continue;W next=(-d)/deriv+1;
            if(next<=maxstep)event.push_back(I(next));
        }
        if(event.empty()){blocked++;continue;}
        int order=r(5)?1+r(8):1+r(40);
        std::sort(event.begin(),event.end());event.erase(std::unique(event.begin(),event.end()),event.end());
        I dt=event[std::min<int>(order,event.size())-1]; Core proposal=current;
        for(int i=0;i<N;i++){if(horiz)proposal.p[i].x+=dt*v[i];else proposal.p[i].y+=dt*v[i];}
        bool crossed=false;for(int i=1;i<N;i++)if(proposal.p[i].x<=proposal.p[i-1].x)crossed=true;
        if(crossed){blocked++;continue;}
        z={};if(!encode(proposal.p,z,t)){flat++;continue;}if(!seen.insert(z).second){duplicates++;continue;}
        valid++;auto score=counts(proposal.p,t,w);if(score.first){loss++;continue;}
        heptfree++;proposal.hex=score.second;auto it=best.find(proposal.base);
        if(it==best.end()||proposal.hex<it->second.hex)best[proposal.base]=proposal;
        current=proposal;accepted++;
        if(r(20)==0){if(bank.size()<96)bank.push_back(current);else bank[r(bank.size())]=current;}
    }
    std::ofstream table("selection.tsv");
    for(const auto &it:best){std::ofstream out("core-"+it.first+".points");for(auto p:it.second.p)out<<p.x<<" "<<p.y<<"\n";table<<it.first<<" "<<it.second.hex<<"\n";}
    std::cout<<"{\"generator_seed\":"<<argv[2]<<",\"raw\":"<<n<<",\"distinct_start_patterns\":"<<seeds<<",\"collinear\":"<<flat<<",\"duplicate_patterns\":"<<duplicates<<",\"no_event_or_x_order\":"<<blocked<<",\"new_scored_patterns\":"<<valid<<",\"with_heptagon\":"<<loss<<",\"heptagon_free\":"<<heptfree<<",\"families_with_free_moves\":"<<best.size()<<"}\n";
}
