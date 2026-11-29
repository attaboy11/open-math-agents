#include "geometry.hpp"
#include <numeric>
#include <fstream>
#include <map>
struct Line {long long a,b,c;};
struct Crossing {long long num,den; int id;};
struct Hull {std::array<short,6> id{};std::array<unsigned char,6> neg{};};
struct Tester {
    int missing,second; U s; int id[N][N]{};
    std::vector<Line> lines;
    std::vector<Hull> hex;
    std::vector<std::pair<int,int>> outline;
    std::array<std::vector<int>,2> cache;
    long long calls=0,impossible=0,direct=0,rescans=0;
    long long unresolved=0;
    std::vector<unsigned char> sig; std::set<std::string> allowed;
    bool side(int i,int j,int k) const {
        bool neg=det(i,j,k)<0;
        return !(neg^__builtin_parityll(s&((U(1)<<i)|(U(1)<<j)|(U(1)<<k))));
    }
    std::vector<int> polygon(U set){
        int u=__builtin_ctzll(set);std::vector<int> out;
        do{
            out.push_back(u);int v=__builtin_ctzll(set&~(U(1)<<u));
            for(U left=set&~(U(1)<<u);left;left&=left-1){
                int w=__builtin_ctzll(left);
                if(w!=v && !side(u,v,w))v=w;
            }
            u=v;
            if(out.size()>N+1)throw std::logic_error("polygon failed");
        }while(u!=out.front() && std::find(out.begin(),out.end(),u)==out.end());
        // A generic start can be interior. Drop the initial non-hull vertex.
        auto it=std::find(out.begin(),out.end(),u);
        if(it!=out.end())out.erase(out.begin(),it);
        return out;
    }
    std::vector<std::pair<int,int>> edges(const std::vector<int>& poly){
        std::vector<std::pair<int,int>> e;
        for(size_t j=0;j<poly.size();j++){
            int u=poly[j],v=poly[(j+1)%poly.size()];
            int reversed=(u>v)^__builtin_parityll(s&((U(1)<<u)|(U(1)<<v)));
            e.emplace_back(id[u][v],reversed);
        }
        return e;
    }
    void store6(U current,U rest,int size){
        if(size==6){
            auto g=polygon(current);
            if(g.size()!=6)return;
            for(size_t i=0;i<g.size();i++)for(int p:g){
                int a=g[i],b=g[(i+1)%g.size()];
                if(p!=a && p!=b && !side(a,b,p))return;
            }
            Hull h;auto e=edges(g);
            for(int k=0;k<6;k++){h.id[k]=e[k].first;h.neg[k]=e[k].second;}
            hex.push_back(h);return;
        }
        while(__builtin_popcountll(rest)>=6-size){
            int v=__builtin_ctzll(rest);rest&=rest-1;
            store6(current|(U(1)<<v),rest,size+1);
        }
    }
    Tester(int missing,int second,U signs):missing(missing),second(second),s(signs) {
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
            if(i!=missing&&j!=missing&&i!=second&&j!=second){
                id[i][j]=id[j][i]=lines.size();
                long a=Y[i]-Y[j],b=j-i;
                lines.push_back({a,b,-a*i-b*Y[i]});
            }
        U core=full^(U(1)<<missing);
        if(second>=0)core^=U(1)<<second;
        auto hull=polygon(core);outline=edges(hull);
        for(size_t j=0;j<hull.size();j++) for(int p=0;p<N;p++)if(p!=missing && p!=second && p!=hull[j] && p!=hull[(j+1)%hull.size()] && !side(hull[j],hull[(j+1)%hull.size()],p))
            throw std::logic_error("invalid hull");
        store6(0,core,0);
        sig.resize(lines.size());
    }
    bool hits(const Hull&h,int t){
        int out=0;
        for(int j=0;j<6;j++)out+=sig[h.id[j]]^h.neg[j]^t;
        return out==1;
    }
    bool covered(int t) {
        ++calls;
        bool infeasible=true;
        for(auto [l,r]:outline) if((sig[l]^r^t)==0){infeasible=false;break;}
        if(infeasible){++impossible;return true;}
        for(int j:cache[t]) if(hits(hex[j],t)){++direct;return true;}
        ++rescans;
        for(size_t j=0;j<hex.size();j++)if(hits(hex[j],t)){
            cache[t].insert(cache[t].begin(),j);
            if(cache[t].size()>140)cache[t].pop_back();
            return true;
        }
        return false;
    }
    void scan(){
        for(size_t i=0;i<lines.size();i++){
            Line h=lines[i];std::vector<Crossing> events;
            for(size_t j=0;j<lines.size();j++)if(i!=j){
                Line f=lines[j];
                long long a=f.a*h.b-f.b*h.a,b=f.c*h.b-f.b*h.c;
                if(!a) {if(!b)throw std::logic_error("duplicate line");sig[j]=(b<0);}
                else{
                    sig[j]=(a>0);
                    long long num=-b,den=a;
                    if(den<0){den=-den;num=-num;}
                    events.push_back({num,den,int(j)});
                }
            }
            auto lt=[](const Crossing& x,const Crossing& y){return (__int128)x.num*y.den<(__int128)y.num*x.den;};
            std::sort(events.begin(),events.end(),lt);
            size_t st=0;
            for(;;){
                for(int w=0;w<2;w++){sig[i]=w;
                    for(int t=0;t<=(second<0);t++)if(!covered(t)){
                        ++unresolved;
                        if(second<0)continue;
                        std::string key;
                        for(auto z:sig)key.push_back(char('0'+int(z)));
                        if(allowed.emplace(key).second){
                            // Exact representative near a midpoint on h. Put x=num/den and initially y=-(h.a*x+h.c)/h.b.
                            long long xnum,xden;
                            if(st==0){xnum=events.front().num-events.front().den;xden=events.front().den;}
                            else if(st==events.size()){xnum=events.back().num+events.back().den;xden=events.back().den;}
                            else{xnum=events[st-1].num+events[st].num; xden=events[st-1].den+events[st].den;}
                            std::cout<<i<<' '<<xnum<<' '<<xden<<' '<<w<<'\n';
                        }
                    }
                }
                if(st==events.size())break;
                size_t en=st+1;
                while(en<events.size()&&!lt(events[st],events[en]))++en;
                for(size_t a=st;a<en;a++)sig[events[a].id]^=1;
                st=en;
            }
        }
    }
};
int main(int argc,char**argv){
    if(argc==4 && std::string(argv[1])=="--two"){
        Tester z(std::stoi(argv[2]),std::stoi(argv[3]),0);
        z.scan();
        std::cerr<<"admissible cells "<<z.allowed.size()<<'\n';
        return 0;
    }
    if(argc!=3)return 2;
    Tester z(std::stoi(argv[1]),-1,std::stoull(argv[2]));
    z.scan();
    std::cout<<z.missing<<' '<<z.s<<" hull "<<z.outline.size()<<" hex "<<z.hex.size()<<" flagged_sectors "<<z.calls<<" impossible "<<z.impossible<<" cache "<<z.direct<<" exact_hex_scan "<<z.rescans<<" uncovered "<<z.unresolved<<'\n';
}
