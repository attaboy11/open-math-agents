// Generate proof trees for the 218-cell Green #14 endpoint case.
// Encoding and the alternating propagation schedule follow minimumnz's PR 150123
// and Michael Siebert's merged checker. Certificate generation is independently implemented.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Word=uint64_t;
constexpr int N=218;
struct Mask {
    Word w[4]{};
    void add(int x) { w[x/64]|=Word(1)<<(x%64); }
    void drop(int x) { w[x/64]&=~(Word(1)<<(x%64)); }
    bool has(int x) const { return (w[x/64]>>(x%64))&1; }
    bool any() const { return (w[0]|w[1]|w[2]|w[3])!=0; }
    int count() const { return std::popcount(w[0])+std::popcount(w[1])+std::popcount(w[2])+std::popcount(w[3]); }
    int first() const { for(int i=0;i<4;i++)if(w[i])return 64*i+std::countr_zero(w[i]);return N; }
    Mask operator|(const Mask&b) const { Mask a;for(int i=0;i<4;i++)a.w[i]=w[i]|b.w[i];return a; }
    Mask operator&(const Mask&b) const { Mask a;for(int i=0;i<4;i++)a.w[i]=w[i]&b.w[i];return a; }
    Mask minus(const Mask&b) const { Mask a;for(int i=0;i<4;i++)a.w[i]=w[i]&~b.w[i];return a; }
    template<class F> void each(F f) const { for(int i=0;i<4;i++){auto v=w[i];while(v){f(64*i+std::countr_zero(v));v&=v-1;}} }
};
constexpr int APWORDS=26; // (1590 + 63)/64 or fewer.
Mask board,triples[N][N];
std::vector<Mask> aps;
Word occurs[N][APWORDS];
struct State {
    Mask red,blue,pending;
    Word open[APWORDS]{};
    void addred(int x){if(!red.has(x)){red.add(x);pending.add(x);for(int i=0;i<APWORDS;i++)open[i]&=~occurs[x][i];}}
    void addblue(int x){blue.add(x);}
    template<class F> bool openEach(F f) const {
        for(int i=0;i<APWORDS;i++) {
            auto v=open[i];while(v){if(!f(64*i+std::countr_zero(v)))return false;v&=v-1;}
        }
        return true;
    }
};
void initialize() {
    for(int i=0;i<N;i++)board.add(i);
    for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y){
        for(int z:{2*x-y,2*y-x,(x+y)%2?-1:(x+y)/2})if(z>=0 && z<N)triples[x][y].add(z);
    }
    for(int d=1;14*d<N;d++)for(int a=0;a+14*d<N;a++){
        int id=aps.size();assert(id<64*APWORDS);
        Mask ap;for(int k=0;k<15;k++){int x=a+k*d;ap.add(x);occurs[x][id/64]|=Word(1)<<(id%64);}
        aps.push_back(ap);
    }
}
bool advance(State &s,int rounds){
    if((s.red&s.blue).any())return false;
    for(int i=0;i<rounds;i++){
        s.pending.each([&](int x){s.red.each([&](int y){s.blue=s.blue|triples[x][y];});});
        if((s.red&s.blue).any())return false;
        s.pending={};
        Mask forced;
        bool ok=s.openEach([&](int id){
            Mask available=aps[id].minus(s.blue);
            int m=available.count();
            if(m==0)return false;
            if(m==1)forced=forced|available;
            return true;
        });
        if(!ok)return false;
        if(!forced.any())return true;
        forced.each([&](int x){s.addred(x);});
    }
    return true;
}
struct Rating {
    int votes[N]{},least=16,first=N;
    int pressure=0,openCount=0;
};
int choiceLookahead=0,autoLimit=2,autoCenter=0;
Rating rate(const State &s){
    Rating r;
    s.openEach([&](int id){
        auto available=aps[id].minus(s.blue);
        int n=available.count();
        if(n<r.least){r.least=n;r.first=available.first();}
        r.openCount++;
        if(n<=10){
            int weight=n<=2?1024:n==3?256:n==4?64:n==5?16:std::max(1,11-n);
            r.pressure+=weight;
            available.each([&](int p){r.votes[p]+=weight;});
        }
        return true;
    });
    return r;
}
int choose(const State&s,bool automatic){
    if(automatic){
        int least=autoLimit+1;
        Mask pool;
        s.openEach([&](int id){
            auto a=aps[id].minus(s.blue);
            int m=a.count();
            if(m<2 || m>autoLimit || m>least)return true;
            if(m<least){least=m;pool=a;}else pool=pool|a;
            return true;
        });
        if(!pool.any())pool=board.minus(s.blue|s.red);
        if(autoCenter){
            int best=N+1,x=N;
            pool.each([&](int i){int d=std::abs(2*i-217);if(d<best){best=d;x=i;}});
            return x;
        }
        return pool.first();
    }
    Rating base=rate(s);
    assert(base.least>1);
    if(base.least==16){std::cerr<<"Satisfying assignment encountered\n";std::exit(2);}
    int best=std::max_element(base.votes,base.votes+N)-base.votes;
    if(!base.votes[best])return base.first;
    if(!choiceLookahead)return best;
    std::array<int,N> order;for(int i=0;i<N;i++)order[i]=i;
    int candidates=std::min(choiceLookahead,N);
    std::partial_sort(order.begin(),order.begin()+candidates,order.end(),[&](int a,int b){return base.votes[a]>base.votes[b] || (base.votes[a]==base.votes[b] && a<b);});
    long long bestScore=-1;int known=(s.red|s.blue).count();
    for(int i=0;i<candidates;i++){
        int x=order[i];if(!base.votes[x])break;
        long long product=1;
        for(bool red:{true,false}){
            State t=s;if(red)t.addred(x);else t.addblue(x);
            if(!advance(t,220)){product*=1000000;continue;}
            int newKnown=(t.red|t.blue).count()-known;
            int pressure=0;t.openEach([&](int id){
                int n=aps[id].minus(t.blue).count();
                pressure+= n<=2?1024:n==3?256:n==4?64:n==5?16:(n<=10?std::max(1,11-n):0);
                return true;
            });
            product*=std::max(1, 256 + 65*newKnown + (pressure-base.pressure)/4 + base.votes[x]/32);
        }
        if(product>bestScore){bestScore=product;best=x;}
    }
    return best;
}
// A closed lane can stop early since all subsequent work preserves a clash.
// With no open 15-AP, a full solution would already exist. Every selected leaf
// tests the official fixed schedule, including the global lowest-index tie break.
static uint64_t explicitNodes,leafNodes,scheduleCalls,limit,depthMax;
static auto startTime=std::chrono::steady_clock::now();
std::vector<int> schedule={3,2,2,5};
bool tail(State s,int i) {
    scheduleCalls++;
    if(!advance(s,schedule[i]))return true;
    if(i+1==int(schedule.size()))return false;
    int p=choose(s,true);
    if(p==N)return false;
    State red=s;red.addred(p);
    if(!tail(red,i+1))return false;
    s.addblue(p);return tail(s,i+1);
}
std::ofstream tree;
void search(State raw,State fixed,int depth){
    explicitNodes++;depthMax=std::max(depthMax,(uint64_t)depth);
    if(explicitNodes%100000==0){std::cerr<<explicitNodes<<" nodes "<<leafNodes<<" leaves "<<scheduleCalls<<" tail calls "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-startTime).count()<<" sec\n";}
    if(explicitNodes>limit){std::cerr<<"node cutoff\n";std::exit(3);}
    if(tail(raw,0)){tree.put(char(255));leafNodes++;return;}
    bool consistent=advance(fixed,220);
    if(!consistent){
        // More than the checker tail's bounded rounds: find an implied literal
        // absent from the partially propagated state to expose a fresh branch.
        State pre=raw; bool ok=advance(pre,schedule.front()); assert(ok);
        int p=choose(pre,true);assert(p<N);
        tree.put(char(p));State lr=raw;lr.addred(p);State rr=raw;rr.addblue(p);
        search(lr,lr,depth+1);search(rr,rr,depth+1);return;
    }
    int p=choose(fixed,false);assert(p<N&&!fixed.red.has(p)&&!fixed.blue.has(p));
    tree.put(char(p));State red=raw;red.addred(p);State redFixed=fixed;redFixed.addred(p);
    search(red,redFixed,depth+1);
    raw.addblue(p);fixed.addblue(p);search(raw,fixed,depth+1);
}
int main(int argc,char**argv){
    if(argc<4){std::cerr<<"usage: search branch output.tree node-limit [signed extra literals, +/- (cell+1)]\n";return 1;}
    if(const char* suffix=std::getenv("GREEN_SCHEDULE")){
        schedule.clear();
        std::string value=suffix;
        while(!value.empty()){
            auto end=value.find(',');
            auto n=std::stoi(value.substr(0,end));assert(n>=1 && n<=218);
            schedule.push_back(n);if(end==std::string::npos)break;value.erase(0,end+1);
        }
        assert(!schedule.empty());
    }
    if(const char* look=std::getenv("GREEN_LOOKAHEAD"))choiceLookahead=std::atoi(look);
    if(const char* n=std::getenv("GREEN_AUTO_MAX"))autoLimit=std::atoi(n);
    if(const char* n=std::getenv("GREEN_AUTO_CENTER"))autoCenter=std::atoi(n);
    int branch=std::atoi(argv[1]);initialize();State raw;
    for(unsigned id=0;id<aps.size();id++)raw.open[id/64]|=Word(1)<<(id%64);
    for(int i=108;i<121;i++)raw.addblue(i);
    raw.addblue(217);raw.addred(121);
    if(branch==1||branch==2)raw.addred(106);else raw.addblue(106);
    if(branch==1)raw.addred(132);
    if(branch==2)raw.addblue(132);
    if(branch==3)raw.addred(102);
    if(branch==4)raw.addblue(102);
    for(int a=4;a<argc;a++){int literal=std::stoi(argv[a]);assert(literal && std::abs(literal)<=N);if(literal>0)raw.addred(literal-1);else raw.addblue(-literal-1);}
    limit=std::stoull(argv[3]);
    tree.open(argv[2],std::ios::binary);search(raw,raw,0);tree.close();
    std::cerr<<"COMPLETE "<<explicitNodes<<" nodes "<<leafNodes<<" leaves depth "<<depthMax<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-startTime).count()<<"\n";
}
