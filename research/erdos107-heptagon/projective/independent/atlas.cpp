// Independent chart atlas and longest-convex-polygon detection.
#define main sectors_cli_entry
#include "sectors.cpp"
#undef main
#include <set>
constexpr Mask full=(Mask(1)<<N)-1;

std::map<Mask,Vec> atlas() {
    std::set<std::pair<I,I>> critical;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        I x=y[i]-y[j], z=j-i, g=std::gcd(x,z);
        critical.emplace(x/g,z/g);
    }
    std::vector<std::pair<I,I>> directions(critical.begin(),critical.end());
    std::sort(directions.begin(),directions.end(),[](auto a,auto b){return a.first*b.second < b.first*a.second;});
    directions.insert(directions.begin(),{-1,0});directions.emplace_back(1,0);
    std::map<Mask,Vec> out;
    out[0]={0,0,1};
    for(size_t i=1;i<directions.size();i++){
        auto [x0,z0]=directions[i-1];auto [x1,z1]=directions[i];
        I x=x0+x1, z=z0+z1;
        std::vector<std::pair<I,int>> projections;
        for(int p=0;p<N;p++)projections.emplace_back(x*p+z*y[p],p);
        std::sort(projections.begin(),projections.end());
        Mask prefix=0;
        for(int k=1;k<N;k++){
            auto [v,p]=projections[k-1];I w=projections[k].first;
            if(v==w)throw std::runtime_error("non-generic sweep direction");
            prefix|=Mask(1)<<p;
            Vec g{2*x,2*z,-(v+w)};
            out.emplace(std::min(prefix,full^prefix),g);
        }
    }
    return out;
}

struct Polygons{
    bool left[N][N][N]{};
    std::vector<int> order;
    std::array<I,N> denom;
    Polygons(Vec g) {
        for(int p=0;p<N;p++){
            denom[p]=narrow(dot(g,Vec{p,y[p],1}));
            if(!denom[p])throw std::runtime_error("chart at source point");
            order.push_back(p);
        }
        // A generic linear functional in this affine chart supplies heights.
        for(I r=0;;r++){
            auto num=[r](int p){return I(p)+r*y[p]+r*r;};
            bool ok=true;
            for(int i=0;i<N&&ok;i++)for(int j=0;j<i&&ok;j++)
                ok=W(num(i))*denom[j]!=W(num(j))*denom[i];
            if(!ok)continue;
            std::sort(order.begin(),order.end(),[&](int a,int b){
                return (W(num(a))*denom[b]<W(num(b))*denom[a]) ^ ((denom[a]<0)!=(denom[b]<0));
            });
            break;
        }
        for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)if(a!=b&&b!=c&&c!=a){
            I det=I(b-a)*(y[c]-y[a])-I(c-a)*(y[b]-y[a]);
            if(!det)throw std::runtime_error("nonuniform fixed points");
            left[a][b][c]=(det>0)^(denom[a]<0)^(denom[b]<0)^(denom[c]<0);
        }
    }
    Mask witness(Mask allowed) const {
        for(int pos=0;pos<N;pos++){
            int anchor=order[pos];
            if(!(allowed&(Mask(1)<<anchor)))continue;
            std::vector<int> q;
            for(int z=pos+1;z<N;z++) if(allowed&(Mask(1)<<order[z]))q.push_back(order[z]);
            if(q.size()<6)break;
            std::sort(q.begin(),q.end(),[&](int a,int b){return left[anchor][a][b];});
            Mask path[N][N]{};
            unsigned char len[N][N]{};
            for(int j=0;j<int(q.size());j++)for(int k=j+1;k<int(q.size());k++){
                int b=q[j],c=q[k]; unsigned char best=3;
                Mask chosen=(Mask(1)<<anchor)|(Mask(1)<<b)|(Mask(1)<<c);
                for(int i=0;i<j;i++)if(len[i][j]>=best&&left[q[i]][b][c]){
                    best=len[i][j]+1;chosen=path[i][j]|(Mask(1)<<c);
                    if(best>=7)return chosen;
                }
                path[j][k]=chosen;len[j][k]=best;
            }
        }
        return 0;
    }
};
int main(){
    auto charts=atlas();
    std::set<std::pair<int,Mask>> seen,clean;
    for(auto [canon,g]:charts){
        Polygons p(g);
        Mask first=p.witness(full);
        for(int i=0;i<N;i++){
            Mask bit=Mask(1)<<i,allowed=full^bit;
            Mask key=std::min(canon&allowed,(~canon)&allowed);
            if(!seen.emplace(i,key).second)continue;
            if(first&&!(first&bit))continue;
            if(!p.witness(allowed))clean.emplace(i,key);
        }
    }
    std::cerr<<"full charts "<<charts.size()<<", deletion charts "<<seen.size()<<", clean "<<clean.size()<<'\n';
    for(auto [i,s]:clean)std::cout<<i<<' '<<s<<'\n';
}
