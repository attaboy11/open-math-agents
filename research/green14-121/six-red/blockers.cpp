// Enumerate the 15 endpoint rows of step 1..15. Coordinates are zero-based.
#define main binary_probe_entry
#include "probe.cpp"
#undef main
#include <map>
using Seed=std::array<int,6>;
constexpr unsigned all=(1<<15)-1;
unsigned mask[218];
bool chosen[218];
std::array<std::vector<int>,15> row;
Seed path{121};
std::set<Seed> minimal,with_optional_anchor;
void enumerate(int depth,unsigned filled) {
    if(filled==all){
        if(depth<6)return;
        bool fixed_private=true;
        for(int j=0;j<6;j++){
            unsigned others=0;for(int k=0;k<6;k++)if(k!=j)others|=mask[path[k]];
            if(others==all){
                if(j>0)return;
                fixed_private=false;
            }
        }
        Seed s=path;std::sort(s.begin(),s.end());with_optional_anchor.insert(s);
        if(fixed_private)minimal.insert(s);
        return;
    }
    if(depth==6)return;
    int r=0;while(filled>>r&1)r++;
    for(int v:row[r]){
        if(chosen[v])continue;
        chosen[v]=true;path[depth]=v;enumerate(depth+1,filled|mask[v]);chosen[v]=false;
    }
}
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    Formula base(argv[1]),strong(argv[2]);std::ofstream logs(argv[3]);
    for(int d=1;d<=15;d++)for(int k=1;k<=14;k++){
        int v=217-d*k;mask[v]|=1u<<(d-1);
        if(v<108||v>=121)row[d-1].push_back(v);
    }
    chosen[121]=true;enumerate(1,mask[121]);
    State b0,s0;if(!base.run(b0,{},nullptr,true)||!strong.run(s0,{},nullptr,true))throw std::runtime_error("inconsistent root");
    struct Counts{int input=0,old=0,killed=0,changed=0;std::map<int,int> extra;};
    Counts bins[2];
    for(auto seed:with_optional_anchor){
        const bool strict=minimal.count(seed)!=0;
        auto& g=bins[strict];g.input++;
        Clause units;for(int x:seed)units.push_back(x+1);
        State b=b0;
        if(!base.run(b,units))continue;
        g.old++;
        State s=s0;bool ok=strong.run(s,units);
        if(!ok)g.killed++;
        int added=0;
        if(ok){
            for(int i=1;i<=base.n;i++){
                if(b.val[i]&&b.val[i]!=s.val[i])throw std::runtime_error("new solver lost existing inference");
                if(!b.val[i]&&s.val[i])added++;
            }
            g.changed+=added!=0;g.extra[added]++;
        }
        for(int v:seed)logs<<v<<' ';
        logs<<(strict?"strict":"anchor_only")<<' '<<(ok?"consistent":"conflict");
        if(ok)for(int i=1;i<=base.n;i++)if(!b.val[i]&&s.val[i])logs<<' '<<(s.val[i]>0?i:-i);
        logs<<'\n';
    }
    for(int i=0;i<2;i++){
        auto& g=bins[i];
        std::cout<<(i?"all_six_private":"only_five_extra_private")<<" irredundant seeds "<<g.input<<" original_BCP_survive "<<g.old<<" new_conflicts "<<g.killed<<" surviving_with_extra_literals "<<g.changed<<" histogram";
        for(auto [k,v]:g.extra)std::cout<<' '<<k<<':'<<v;
        std::cout<<'\n';
    }
}
