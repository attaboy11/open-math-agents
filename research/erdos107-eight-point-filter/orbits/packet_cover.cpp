// Independent exact four-packet check of the finite rule cover, no SAT solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

struct Verifier {
    using State=std::array<int,84>; // 0 free, 1 -, 2 +
    std::vector<std::array<int,4>> packets;
    int facts[81][4];
    std::set<std::string> orbit,all,local;
    long long visits=0;
    int max_rule=0;

    Verifier() {
        int id[9][9][9]{},next=0;
        for(int a=0;a<9;++a)for(int b=a+1;b<9;++b)for(int c=b+1;c<9;++c)id[a][b][c]=next++;
        for(int a=0;a<9;++a)for(int b=a+1;b<9;++b)for(int c=b+1;c<9;++c)for(int d=c+1;d<9;++d)
            packets.push_back({id[a][b][c],id[a][b][d],id[a][c][d],id[b][c][d]});
        for(int tag=0;tag<81;++tag) {
            std::array<int,4> partial{};
            int h=tag;
            for(int i=0;i<4;++i){ partial[i]=h%3;h/=3; }
            std::array<int,4> options{};
            for(int q=0;q<16;++q) {
                int changes=0;bool ok=true;
                for(int i=0;i<4;++i) {
                    int v=1+((q>>i)&1);
                    if(partial[i]&&partial[i]!=v)ok=false;
                    if(i&&v!=1+((q>>(i-1))&1))++changes;
                }
                if(ok&&changes<=1)for(int i=0;i<4;++i)options[i]|=1<<((q>>i)&1);
            }
            for(int i=0;i<4;++i)facts[tag][i]=options[i]==3?0:options[i]==0?-1:options[i];
        }
    }
    void enumerate(State a) {
        ++visits;
        bool changed=true;
        while(changed) {
            changed=false;
            for(auto q:packets) {
                int tag=a[q[0]]+3*a[q[1]]+9*a[q[2]]+27*a[q[3]];
                if(facts[tag][0]<0)return;
                for(int i=0;i<4;++i)if(!a[q[i]]&&facts[tag][i]) {
                    a[q[i]]=facts[tag][i];
                    changed=true;
                }
            }
        }
        auto it=std::find(a.begin(),a.end(),0);
        if(it==a.end()){
            std::string s;
            for(int v:a)s+=(v==2)?'+':'-';
            if(!orbit.count(s))throw std::logic_error("rule rejects a table outside the enumerated orbit");
            local.insert(s);all.insert(s);
            return;
        }
        *it=1;enumerate(a);
        *it=2;enumerate(a);
    }
    void check(const std::vector<int>& lits) {
        local.clear();
        State a{};
        for(int v:lits) {
            if(!v||std::abs(v)>84||a[std::abs(v)-1])throw std::runtime_error("invalid clause");
            a[std::abs(v)-1]=(v>0)?2:1;
        }
        enumerate(a);
        if(local.empty())throw std::runtime_error("vacuous rule");
        max_rule=std::max(max_rule,int(local.size()));
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    Verifier v;
    std::ifstream source(argv[1]);std::string s,p;int mask=0,mult=0;
    while(source>>s>>p>>mask>>mult)v.orbit.insert(s);
    if(v.orbit.empty())return 2;
    std::vector<int> r;int x,count=0;
    while(std::cin>>x) {
        if(x){r.push_back(x);continue;}
        v.check(r);r.clear();++count;
    }
    if(!r.empty()||v.all!=v.orbit)throw std::logic_error("incomplete rule list");
    std::cout<<"rules "<<count<<" distinct_packet_completions "<<v.all.size()
             <<" greatest_rule_coverage "<<v.max_rule<<" recursive_nodes "<<v.visits<<'\n';
}
