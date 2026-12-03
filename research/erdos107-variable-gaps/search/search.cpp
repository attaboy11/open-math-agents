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
struct State {Drawing p;Objective score;std::string origin;std::uint64_t witness;};
int main(int argc,char **argv){
    if(argc!=9){std::cerr<<"search INPUT OUT_STEM RNG-SEED RAW-PROPOSALS RESTART-PERIOD generic|targeted EXCLUDED-PATTERNS|- SAVE-PATTERNS|-\n"; return 2;}
    const std::string modeName=argv[6];
    if(modeName!="generic" && modeName!="targeted")return 2;
    const bool targeted=modeName=="targeted";
    std::ifstream input(argv[1]); const std::string out=argv[2];
    std::mt19937_64 rng(std::stoull(argv[3]));
    auto draw=[&](int n){return int(rng()%n);};
    std::vector<State> seeds; std::string name; Pattern fp{};Signs t{}; std::uint64_t witness=0;
    std::unordered_set<Pattern,Hash> seen;
    while(input>>name){
        Drawing p; for(auto &a:p)input>>a.x>>a.y;
        fp={};if(!encode(p,fp,t))throw std::logic_error("seed collinear");
        auto sc=counts(p,t,witness);if(sc.first!=1)throw std::logic_error("invalid seed objective");
        seeds.push_back({p,sc,name,witness}); seen.insert(fp);
        std::cerr<<name<<" "<<sc.first<<" "<<sc.second<<"\n";
    }
    int bestD=0, previousRow=-1; State best,seedsBest;
    for(auto &s:seeds)if(seedsBest.origin.empty() || s.score<seedsBest.score)seedsBest=s;
    if(std::string(argv[7])!="-"){
        std::ifstream prior(argv[7],std::ios::binary);
        if(!prior)throw std::runtime_error("missing exclusion file");
        while(prior.read(reinterpret_cast<char*>(fp.data()),sizeof(fp)))seen.insert(fp);
    }
    std::unordered_set<Pattern,Hash> original=seen;
    std::vector<State> pool=seeds;State curr=seeds.front();int col=0,dups=0,unchanged=0,accepted=0;
    int amount=std::stoi(argv[4]),cycle=std::stoi(argv[5]);std::map<int,int> hist;
    int destroyed=0,handoff=0,single_moves=0,changed_single=0,min_replacements=99999999;
    for(int it=0;it<amount;it++){
        if(it%cycle==0)curr=(draw(4)?seeds[draw(seeds.size())]:pool[draw(pool.size())]);
        Drawing p=curr.p; int k=draw(N),sgn=draw(2)?1:-1;
        I xmin=p[0].x,xmax=xmin;
        for(auto a:p){xmin=std::min(xmin,a.x);xmax=std::max(xmax,a.x);}
        I gap=std::max<I>(1,(xmax-xmin)/32);
        int mode=draw(targeted?24:12);
        if(mode>=12){
            std::vector<int> w;for(int j=0;j<N;++j)if((curr.witness>>j)&1U)w.push_back(j);
            std::shuffle(w.begin(),w.end(),rng);k=w[0];
            // Choose a direction in the plane scaled to the current coordinate units.
            I ylo=p[0].y,yhi=ylo;
            for(auto a:p){ylo=std::min(ylo,a.y);yhi=std::max(yhi,a.y);}
            I dx=gap/(1+draw(10))+1;
            I dy=mode<18 ? 0 : std::max<I>(1,(yhi-ylo)/1024)/(1+draw(17));
            if(draw(2))dy=-dy;
            int a=w[1],b=w[2];
            W den=W(dx)*(p[b].y-p[a].y)-W(dy)*(p[b].x-p[a].x),num=det(p[a],p[b],p[k]);
            if(!den || !num){++unchanged;continue;}
            // Integer grid point on the other side of the witness edge's line.
            long double ratio=static_cast<long double>(num)/static_cast<long double>(den);
            if(std::fabs(ratio*dx)>9.0L*gap || std::fabs(ratio*dy)>0.2L*(yhi-ylo)){++unchanged;continue;}
            long double extra=1.00001L+0.1L*draw(5);
            I sx=std::llround(ratio*dx*extra),sy=std::llround(ratio*dy*extra);
            p[k].x+=sx;p[k].y+=sy;
            if((det(p[a],p[b],p[k])>0)==(num>0)){++unchanged;continue;}
            // A coupled displacement can restore the position of an adjacent witness point
            // relative to the remaining 26, changing the local geometry of two old points.
            if(mode>=21){
                int q=draw(2)?w[3]:draw(N);
                if(q!=k){int f=1+draw(4);p[q].x+=sx/f;p[q].y+=sy/f;}
            }
        }else if(mode<8){ // Move one point horizontally, across a nearby line of two others.
            std::vector<I> steps;
            for(int a=0;a<N;++a)if(a!=k)for(int b=a+1;b<N;++b)if(b!=k){
                W d=det(p[a],p[b],p[k]), dy=W(sgn)*(p[b].y-p[a].y);
                if(!dy || (dy>0)!=(d>0))continue;
                W z=d/dy+1;
                if(z<=W(4)*gap)steps.push_back((I)z);
            }
            if(steps.empty()){++unchanged;continue;}
            std::sort(steps.begin(),steps.end());steps.erase(std::unique(steps.begin(),steps.end()),steps.end());
            int j=draw(std::min<int>(steps.size(),mode<5?3:15));
            p[k].x+=sgn*steps[j];
        }else if(mode<10){
            // Shift a random prefix or suffix in the original label order, changing an inter-block gap.
            int pivot=1+draw(31);I dx=sgn*(1+rng()%std::max<I>(1,gap/(1+draw(9))));
            for(int j=pivot;j<32;++j)p[j].x+=dx;
            if(sgn==1)p[32].x+=dx;
        }else{
            // Coupled horizontal offsets at two through five labels.
            int m=2+draw(4);for(int j=0;j<m;++j){
                int i=draw(N);I dx=(1+rng()%std::max<I>(1,gap/(1+draw(18))));
                p[i].x+=(draw(2)?1:-1)*dx;
            }
        }
        fp={};if(!encode(p,fp,t)){++col;continue;}
        if(!seen.insert(fp).second){++dups;continue;}
        auto sc=counts(p,t,witness);++hist[sc.first];State proposal{p,sc,curr.origin,witness};
        if(witness && !witness_convex(t,witness))throw std::logic_error("invalid recovered witness");
        if(curr.score.first==1)++single_moves;
        if(!witness_convex(t,curr.witness)){
            ++destroyed;
            if(curr.score.first==1){
                ++changed_single;
                min_replacements=std::min(min_replacements,sc.first);
                if(sc.first==1)++handoff;
            }
        }
        if(best.origin.empty() || sc<best.score){
            best=proposal;bestD=it;std::ofstream pts(out+".points");
            for(auto a:p)pts<<a.x<<" "<<a.y<<"\n";
        }
        if(sc.first==0){previousRow=it;break;}
        int delta=sc.first-curr.score.first;
        // Allow escape from a one-heptagon component, with bounded uphill annealing.
        double temp=3.0*std::pow(0.03,double(it%cycle)/cycle);
        if(delta<=0 || (delta<=25 && double(rng())/double(rng.max())<std::exp(-delta/temp))){
            curr=proposal;++accepted;
            if(sc.first==1 && draw(10)==0){
                if(pool.size()<128)pool.push_back(curr);
                else pool[seeds.size()+draw(pool.size()-seeds.size())]=curr;
            }
        }
    }
    if(std::string(argv[8])!="-"){
        std::ofstream types(argv[8],std::ios::binary);
        for(const auto &item:seen)if(!original.count(item))
            types.write(reinterpret_cast<const char*>(item.data()),sizeof(item));
    }
    std::ofstream report(out+".json");
    int unique=0;for(auto v:hist)unique+=v.second;
    report<<"{\"raw\":"<<(previousRow<0?amount:previousRow+1)<<",\"new_labeled_order_types\":"<<unique
    <<",\"collinear\":"<<col<<",\"repeated_order_types\":"<<dups<<",\"no_event\":"<<unchanged
    <<",\"accepted_steps\":"<<accepted<<",\"seed_best\":["<<seedsBest.score.first<<","<<seedsBest.score.second
    <<"],\"best\":["<<best.score.first<<","<<best.score.second<<"],\"best_iteration\":"<<bestD
    <<",\"destroyed_prior_witness\":"<<destroyed<<",\"from_single\":"<<single_moves
    <<",\"destroyed_prior_unique\":"<<changed_single<<",\"replaced_by_one\":"<<handoff
    <<",\"minimum_after_breaking_unique\":"<<min_replacements<<",\"origin\":\""<<best.origin<<"\",\"histogram\":{";
    bool first=true;for(auto [s,n]:hist){if(!first)report<<",";first=false;report<<"\""<<s<<"\":"<<n;}
    report<<"}}\n";
}
