#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include "geometry.hpp"
using Bits=uint32_t;
constexpr int K=31;
constexpr Bits every=(Bits(1)<<K)-1;
struct P {long long x,y,z;};
using Wide=__int128;
int sign(P a,P b,P c) {
    Wide d=(Wide(a.x)*b.y-Wide(a.y)*b.x)*c.z+(Wide(a.y)*b.z-Wide(a.z)*b.y)*c.x+(Wide(a.z)*b.x-Wide(a.x)*b.z)*c.y;
    return (d>0)-(d<0);
}
struct Candidate {
    P p;
    bool neg[K][K]{};
    Bits around[K]{},quad[K][K]{};
};
Bits quad3[K][K][K]{},quad2[K]{};
int selected[5];
const Candidate *p,*q;
Bits seek(Bits rest,int chosen){
    if(chosen==5){Bits ids=0;for(int j=0;j<5;j++)ids |= Bits(1)<<selected[j];return ids;}
    while(__builtin_popcount(rest)>=5-chosen){
        int t=__builtin_ctz(rest);rest&=rest-1;
        Bits options=rest & quad2[t];
        for(int j=0;j<chosen;j++){
            int v=selected[j];
            options &= p->quad[v][t] & q->quad[v][t];
            for(int k=0;k<j;k++)options &= quad3[selected[k]][v][t];
        }
        selected[chosen]=t;
        if(auto hit=seek(options,chosen+1))return hit;
    }
    return 0;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);std::vector<P> old;
    for(int i=0;i<N;i++)if(i!=a&&i!=b)old.push_back({i,Y[i],1});
    std::vector<std::pair<int,int>> lines;
    bool orient[K][K][K]{};
    std::set<Bits> directions;
    for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){
        lines.emplace_back(i,j);
        Bits split=0;
        for(int k=0;k<K;k++){
            int d=sign(old[i],old[j],old[k]);
            orient[i][j][k]=d<0;
            if(d<0)split|=Bits(1)<<k;
        }
        for(int si=0;si<2;si++)for(int sj=0;sj<2;sj++){
            Bits h=split|(Bits(si)<<i)|(Bits(sj)<<j);directions.insert(h);directions.insert(every^h);
        }
    }
    for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)for(int k=j+1;k<K;k++)
        for(int t=0;t<K;t++)if(t!=i&&t!=j&&t!=k){
            if(!(orient[i][j][k]^orient[i][j][t]^orient[i][k][t]^orient[j][k][t]))quad3[i][j][k]|=Bits(1)<<t;
        }
    std::vector<Candidate> pts;std::ifstream file(argv[3]);int l,w;
    long long n,d;
    while(file>>l>>n>>d>>w){
        const auto [i,j]=lines[l];long long A=old[i].y-old[j].y,B=old[j].x-old[i].x,C=-A*old[i].x-B*old[i].y;
        Candidate c;c.p={64*B*n,64*(-A*n-C*d)+(w?-1:1),64*B*d};
        for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){
            int v=sign(old[i],old[j],c.p);
            if(!v)throw std::logic_error("collinear representative");
            c.neg[i][j]=(v<0);
            if(v<0)c.around[i]|=Bits(1)<<j;
            if(v>0)c.around[j]|=Bits(1)<<i;
        }
        for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)for(int k=j+1;k<K;k++)
            if(!(orient[i][j][k]^c.neg[i][j]^c.neg[i][k]^c.neg[j][k])){
                c.quad[i][j]|=Bits(1)<<k;c.quad[i][k]|=Bits(1)<<j;c.quad[j][k]|=Bits(1)<<i;
            }
        pts.emplace_back(c);
    }
    long long pairs=0,patterns=0,unresolved=0;
    for(size_t u=0;u<pts.size();u++)for(size_t v=u;v<pts.size();v++){
        ++pairs;p=&pts[u];q=&pts[v];
        Bits fixed=0,negative=0;
        for(int i=0;i<K;i++){
            Bits differ=p->around[i]^q->around[i];
            if(differ && differ!=(every^(Bits(1)<<i))){
                fixed|=Bits(1)<<i;
                int sg=sign(old[i],p->p,q->p);
                if(!sg)throw std::logic_error("unexpected collinear sectors");
                if(sg<0)negative|=Bits(1)<<i;
            }
        }
        for(Bits h:directions)if((h&fixed)==negative){
            ++patterns;
            for(int i=0;i<K;i++){
                quad2[i]=0;
                for(int j=i+1;j<K;j++)
                    if(((((h>>i)^(h>>j))&1)^p->neg[i][j]^q->neg[i][j])==0)quad2[i]|=Bits(1)<<j;
            }
            if(!seek(every,0)){
                ++unresolved;
                if(unresolved<5)std::cerr<<"unresolved cells "<<u<<' '<<v<<" line "<<h<<'\n';
            }
        }
    }
    std::cout<<a<<' '<<b<<" cells "<<pts.size()<<" pairs "<<pairs<<" lines "<<directions.size()<<" eligible_line_patterns "<<patterns<<" unresolved "<<unresolved<<'\n';
}
