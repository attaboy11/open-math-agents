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
constexpr int N = 33;
constexpr int triples = 5456;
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
struct State{Drawing p;Objective sc;U witness;bool root_survives;};
int main(int argc,char **argv){
 if(argc!=5)return 2;
 std::ifstream input(argv[1]),mfile(argv[2]);int limit=std::stoi(argv[3]);std::mt19937_64 rng(std::stoull(argv[4]));
 auto draw=[&](int n){return int(rng()%n);};Drawing p0;
 for(auto &p:p0){if(!(input>>p.x>>p.y))return 1;p.x*=256;p.y*=256;}
 Pattern source{};Signs t{};if(!encode(p0,source,t))return 3;
 U orig=0;Objective start=counts(p0,t,orig);
 std::vector<Pattern> masks;int len;
 while(mfile>>len){Pattern x{};for(int i=0;i<len;i++){int k;mfile>>k;x[k/64]|=1ULL<<(k%64);}masks.push_back(x);}
 std::array<U,triples> tri;int idx=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)tri[idx++]=(1ULL<<a)|(1ULL<<b)|(1ULL<<c);
 auto restricted=[&](const Pattern &f,bool flip){
    Pattern diff{};for(size_t j=0;j<f.size();++j)diff[j]=(f[j]^source[j])^(flip?~U(0):0);
    diff.back() &= (1ULL<<(triples%64))-1;
    U first=0;for(size_t j=0;j<diff.size();j++)if(diff[j]){first=tri[64*j+__builtin_ctzll(diff[j])];break;}
    if(!first)return true;
    for(U bits=first;bits;bits&=bits-1){
      U p=bits&-bits,common=(1ULL<<N)-1;
      for(size_t j=0;j<diff.size()&&common;j++)for(U b=diff[j];b&&common;b&=b-1){
          U move=tri[64*j+__builtin_ctzll(b)];if(!(move&p))common&=move;
      }
      if(common)return true;
    }
    for(const auto &mask:masks){
        bool same=true;for(size_t j=0;j<f.size();j++)if(diff[j]&mask[j]){same=false;break;}
        if(same)return true;
    }
    return false;
 };
 std::unordered_set<Pattern,Hash> seen;seen.insert(source);
 std::vector<State> pool{{p0,start,orig,true}};State current=pool[0];
 State elite=current;
 Objective best={99999999,99999999};int outside=0,one=0,inside=0,col=0,dup=0,attempts=0,oldlost=0,objectiveZero=0,step=0;
 for(;attempts<limit;attempts++){
    if(attempts>=40000 && attempts%160==0)current=elite;
    else if(attempts<40000 && attempts%140==0)current=pool[draw(pool.size())];
    Drawing p=current.p;
    std::vector<int> w;for(int i=0;i<N;i++)if(current.witness>>i&1ULL)w.push_back(i);
    std::shuffle(w.begin(),w.end(),rng);
    int k=w.front();int original_h[7]={10,11,12,13,14,15,32};U picked=(1ULL<<k)|(1ULL<<original_h[draw(7)]);
    int number=6+draw(8);while(__builtin_popcountll(picked)<number)picked|=1ULL<<draw(33);
    // All selected labels move along independently sampled coordinate vectors in this proposal.
    int step_x=(1+draw(21))*10,step_y=(1+draw(25))*16;
    if(attempts>=40000){step_x*=1+draw(6);step_y*=1+draw(9);}
    for(U i=picked;i;i&=i-1){
        int id=__builtin_ctzll(i),dx=(1+draw(step_x))*(draw(2)?1:-1),dy=(1+draw(step_y))*(draw(2)?1:-1);
        p[id].x+=dx;p[id].y+=dy;
    }
    if(attempts<40000 ? draw(5)!=0 : draw(12)==0){
        // Drive one currently extreme vertex past the line of its two polygon neighbors.
        std::vector<int> v=w;std::sort(v.begin(),v.end(),[&](int i,int j){return std::tie(p[i].x,p[i].y)<std::tie(p[j].x,p[j].y);});
        std::vector<int> hull;for(int d:{0,1}){size_t h=hull.size();for(int j=0;j<7;++j){int e=v[d?6-j:j];
            while(hull.size()>=h+2&&det(p[hull[hull.size()-2]],p[hull.back()],p[e])<=0)hull.pop_back();
            hull.push_back(e);}hull.pop_back();}
        auto it=std::find(hull.begin(),hull.end(),k);int size=hull.size();
        if(it!=hull.end()&&size>=3){
           int j=it-hull.begin(),a=hull[(j+size-1)%size],b=hull[(j+1)%size];
           int frac=1+draw(15);
           Point q{(p[a].x*frac+p[b].x*(16-frac))/16,(p[a].y*frac+p[b].y*(16-frac))/16};
           int den=4+draw(32);p[k].x=q.x+(q.x-p[k].x)/den+(1+draw(21));p[k].y=q.y+(q.y-p[k].y)/den+(1+draw(21));
        }
    }
    // Require all chosen points, including at least one original heptagon label, to have moved.
    int moved=0;U actual=0;for(int i=0;i<N;++i)if(p[i].x!=current.p[i].x||p[i].y!=current.p[i].y){moved++;actual|=1ULL<<i;}
    if(moved<6||!(actual&orig))return 8;
    Pattern f{};if(!encode(p,f,t)){col++;continue;}if(!seen.insert(f).second){dup++;continue;}
    U witness;Objective score=counts(p,t,witness);
    bool lives=witness_convex(t,orig);if(!lives)oldlost++;
    bool free=!lives&&!restricted(f,false)&&!restricted(f,true);
    if(free){outside++;if(score.first==1)one++;
      if(score<best){best=score;elite={p,score,witness,lives};step=attempts;std::ofstream out("best.points");for(auto a:p)out<<a.x<<" "<<a.y<<"\n";}
    }else inside++;
    if(score.first==0){objectiveZero++;if(!free)throw std::logic_error("contradicts certified core");++attempts;break;}
    if(score.first==1 && free && pool.size()<64 && draw(4)==0)pool.push_back({p,score,witness,lives});
    int energy=score.first-current.sc.first+(lives?3:0)-(current.root_survives?3:0);
    if(attempts>=40000 && !free)continue;
    if(energy<=0 || (energy<12 && draw(10000)<int(10000*std::exp(-energy/2.0))))current={p,score,witness,lives};
 }
 std::cout<<"{\"raw\":"<<attempts<<",\"new_patterns\":"<<seen.size()-1<<",\"collinear\":"<<col<<",\"duplicates\":"<<dup<<",\"original_heptagon_destroyed\":"<<oldlost<<",\"inside_or_original_heptagon\":"<<inside<<",\"outside\":"<<outside<<",\"outside_with_one\":"<<one<<",\"zero\":"<<objectiveZero<<",\"best_outside\":["<<best.first<<","<<best.second<<"],\"first_best_iteration\":"<<step<<"}\n";
}
