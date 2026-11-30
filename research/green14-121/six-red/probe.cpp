// Exhaustive failed-literal and two-assumption RUP screen. Every output
// clause is derived from the input alone; none is used in later probes.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Clause=std::vector<int>;
constexpr int MAX=1024;
struct State {std::array<signed char,MAX> val{};};
struct Formula {
    int n=0,original=0;
    std::vector<Clause> c{{}};
    std::vector<int> occ[2*MAX],units;
    int key(int x)const{return 2*std::abs(x)+(x<0);}
    Formula(const char* f) {
        std::ifstream in(f);std::string line;
        while(std::getline(in,line)){
            if(line.empty()||line[0]=='c')continue;
            if(line[0]=='p'){std::istringstream s(line.substr(6));s>>n>>original;continue;}
            std::istringstream s(line);int k;Clause v;
            while(s>>k&&k)v.push_back(k);
            int id=c.size();c.push_back(v);
            if(v.size()==1)units.push_back(id);
            for(auto l:v)occ[key(l)].push_back(id);
        }
        if(n<=0||n>=MAX||int(c.size())!=original+1)throw std::runtime_error("bad CNF");
    }
    // Return false on a unit-propagation conflict. The hints, if requested,
    // include a reason for each propagated assignment and the last conflict.
    bool run(State& q,const Clause& assumptions,Clause* hints=nullptr,bool roots=false) const {
        std::array<int,MAX> trail;int count=0;
        auto put=[&](int l,int id){
            const int v=l<0?-1:1;auto& x=q.val[std::abs(l)];if(x==v)return true;
            if(hints&&id)hints->push_back(id);
            if(x)return false;
            x=v;trail[count++]=l;return true;
        };
        for(int l:assumptions)if(!put(l,0))return false;
        if(roots)for(int id:units)if(!put(c[id][0],id))return false;
        for(int pos=0;pos<count;pos++){
            for(int id:occ[key(-trail[pos])]){
                int left=0,single=0;bool stop=false;
                for(int l:c[id]){
                    auto s=q.val[std::abs(l)];
                    if(s==(l<0?-1:1)){stop=true;break;}
                    if(s==0){if(++left>=2){stop=true;break;}single=l;}
                }
                if(stop)continue;
                if(!left){if(hints)hints->push_back(id);return false;}
                if(!put(single,id))return false;
            }
        }
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    Formula f(argv[1]);std::string stem=argv[2];
    std::ofstream clauses(stem+".clauses"),lrat(stem+".lrat");
    State root;if(!f.run(root,{},nullptr,true))throw std::runtime_error("root conflict");
    std::set<Clause> direct;
    for(size_t id=1;id<f.c.size();id++){
        Clause r;bool sat=false;
        for(int l:f.c[id]){
            int v=root.val[std::abs(l)];
            if(v==(l<0?-1:1)){sat=true;break;}
            if(!v)r.push_back(l);
        }
        if(!sat&&r.size()==2){std::sort(r.begin(),r.end());direct.insert(r);}
    }
    int next=f.original;
    auto emit=[&](Clause c){
        std::sort(c.begin(),c.end());Clause a;
        for(int l:c)a.push_back(-l);
        Clause hints;State fresh;
        if(f.run(fresh,a,&hints,true)||hints.empty())throw std::runtime_error("RUP replay failed");
        lrat<<++next<<' ';
        for(int l:c){clauses<<l<<' ';lrat<<l<<' ';}
        clauses<<"0\n";lrat<<"0 ";for(int h:hints)lrat<<h<<' ';lrat<<"0\n";
    };
    Clause free,failed;for(int i=1;i<=f.n;i++)if(!root.val[i])free.push_back(i);
    std::set<int> impliedUnits;
    for(int i:free)for(int l:{i,-i}){
        State s=root;if(!f.run(s,{l})){failed.push_back(l);impliedUnits.insert(-l);emit({-l});}
    }
    long total=0,conflicts=0,subsumed=0,explicitBin=0,added=0;
    for(size_t i=0;i<free.size();i++)for(size_t j=0;j<i;j++)for(int u:{free[i],-free[i]})for(int v:{free[j],-free[j]}){
        ++total;State s=root;
        if(f.run(s,{u,v}))continue;
        ++conflicts;
        if(impliedUnits.count(-u)||impliedUnits.count(-v)){subsumed++;continue;}
        Clause c{-u,-v};std::sort(c.begin(),c.end());
        if(direct.count(c)){explicitBin++;continue;}
        emit(c);added++;
    }
    std::cout<<"variables "<<f.n<<", root-assigned "<<f.n-free.size()<<", free "<<free.size()
             <<", new failed-literal units "<<failed.size()<<", all pairs "<<total
             <<", conflicts "<<conflicts<<", subsumed by units "<<subsumed
             <<", already root-residual binary "<<explicitBin<<", new binary "<<added<<"\n";
    return 0;
}
