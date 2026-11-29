// Independent exact chamber verifier for the one-point relocation audit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using I = std::int64_t;
using W = __int128_t;
using Mask = std::uint64_t;
using Vec = std::array<I,3>;
constexpr int N=33;
constexpr int y[N]={0,-34269,-31003,-29904,-28804,-27703,-26601,-25498,-24429,-23329,-22228,-21131,-20030,-18930,-17819,-16720,-15620,-14519,-15373,-14267,-13162,-12053,-10948,-9842,-8747,-7640,-6534,-5429,-4406,-3300,-2195,-1091,12};
I narrow(W x) {
    if (x < INT64_MIN || x > INT64_MAX) throw std::overflow_error("vector exceeds int64");
    return static_cast<I>(x);
}
Vec cross(const Vec& a,const Vec& b) {
    Vec c;
    for(int j=0;j<3;j++) c[j]=narrow(W(a[(j+1)%3])*b[(j+2)%3]-W(a[(j+2)%3])*b[(j+1)%3]);
    return c;
}
W dot(const Vec& a,const Vec& b) {
    return W(a[0])*b[0]+W(a[1])*b[1]+W(a[2])*b[2];
}
Vec orient(Vec a) {
    I g=std::gcd(std::gcd(a[0],a[1]),a[2]);
    if(!g) throw std::runtime_error("coincident lines");
    for(auto &x:a) x/=g;
    if(a<Vec{0,0,0}) for(auto &x:a) x=-x;
    return a;
}
struct TripleTest {short a,b,c,v;};
struct Six {std::array<TripleTest,10> checks;};
struct Chart {
    int removed;
    Mask mask;
    std::vector<Vec> lines;
    short edge[N][N];
    bool ori[N][N][N]{};
    bool isfour[N][N][N][N]{};
    std::vector<int> points;
    std::vector<Six> hexes;
    std::vector<std::pair<int,bool>> facets;
    std::vector<int> found;
    std::vector<bool> ever;
    std::vector<int> signs;
    long long cases=0,infeasible=0,uncovered=0,full_scans=0;

    bool neg(int p) const {return (mask>>p)&1;}
    Chart(int drop,Mask reorient):removed(drop),mask(reorient) {
        for(int i=0;i<N;i++)if(i!=drop)points.push_back(i);
        for(int i:points)for(int j:points)if(i<j) {
            edge[i][j]=edge[j][i]=lines.size();
            Vec l=cross(Vec{i,y[i],1},Vec{j,y[j],1});
            lines.push_back(l);
            bool positive=false,negative=false;
            for(int k:points)if(k!=i&&k!=j) {
                W d=dot(l,Vec{k,y[k],1});
                if(d==0)throw std::runtime_error("three source points collinear");
                bool s=(d<0)^neg(i)^neg(j)^neg(k);
                ori[i][j][k]=ori[j][k][i]=ori[k][i][j]=s;
                ori[j][i][k]=ori[k][j][i]=ori[i][k][j]=!s;
                positive |= !s; negative |= s;
            }
            if(!positive||!negative) {
                // Facet normal is an oriented old pair cross product or its negative.
                bool want_negative = neg(i)^neg(j)^negative;
                facets.emplace_back(edge[i][j],want_negative);
            }
        }
        if(facets.size()<3)throw std::runtime_error("chart has no complete hull cone");
        for(auto a:points)for(auto b:points)if(a<b)
          for(auto c:points)if(b<c)for(auto d:points)if(c<d)
           isfour[a][b][c][d]=!(ori[a][b][c]^ori[a][b][d]^ori[a][c][d]^ori[b][c][d]);
        std::array<int,6> q{};
        sixes(q,0,0);
        ever.assign(hexes.size(),false);
        signs.resize(lines.size());
    }
    void sixes(std::array<int,6>& q,int n,int start) {
        if(n==6){
            Six h;
            int z=0;
            for(int j=1;j<6;j++)for(int k=j+1;k<6;k++){
                int a=q[0],b=q[j],c=q[k];
                // Oriented signs of the three old pairs against the mobile vector;
                // old point reorientations occur twice and cancel in the product.
                h.checks[z++]={edge[a][b],edge[a][c],edge[b][c],short(ori[a][b][c])};
            }
            hexes.push_back(h);
            return;
        }
        for(int i=start;i+6-n<=int(points.size());i++) {
            int d=points[i];
            bool ok=true;
            for(int a=0;a<n&&ok;a++)for(int b=a+1;b<n&&ok;b++)for(int c=b+1;c<n&&ok;c++)
                ok=isfour[q[a]][q[b]][q[c]][d];
            if(ok){q[n]=d;sixes(q,n+1,i+1);}
        }
    }
    bool ok(int index, bool flip) const {
        for(auto test:hexes[index].checks)
            if(signs[test.a]^signs[test.b]^signs[test.c]^test.v^flip)return false;
        return true;
    }
    bool cover(bool flip) {
        cases++;
        bool possible=false;
        for(auto [j,s]:facets)if((signs[j]^flip)==s){possible=true;break;}
        if(!possible){infeasible++;return true;}
        for(size_t j=0;j<found.size();j++) {
            int id=found[j];
            if(ok(id,flip)) {
                // Move the most recent witness forward, for nearby probes.
                if(j)std::swap(found[0],found[j]);
                return true;
            }
        }
        full_scans++;
        for(int i=0;i<int(hexes.size());i++)if(!ever[i]&&ok(i,flip)) {
            found.push_back(i);ever[i]=true;
            std::swap(found[0],found.back());
            return true;
        }
        uncovered++;
        return false;
    }

    void test(){
        // Store each projective vertex once, grouping concurrent pair lines.
        std::map<Vec,std::vector<short>> incident;
        for(int a=0;a<int(lines.size());a++)for(int b=0;b<a;b++){
            Vec v=orient(cross(lines[a],lines[b]));
            auto &g=incident[v];g.push_back(a);g.push_back(b);
        }
        for(auto &[v,indices]:incident){
            std::sort(indices.begin(),indices.end());
            indices.erase(std::unique(indices.begin(),indices.end()),indices.end());
            for(size_t k=0;k<lines.size();k++) signs[k]=dot(lines[k],v)<0;
            // At a double intersection each of its four sign choices occurs.
            if(indices.size()==2){
                for(int t=0;t<4;t++){
                    signs[indices[0]]=t&1;signs[indices[1]]=t>>1;
                    cover(false);cover(true);
                }
                continue;
            }
            // One sector on each side of each tangent ray. No floating epsilon.
            for(short i:indices){
                Vec tangent=cross(lines[i],v);
                for(int direction:{-1,1}){
                    for(short j:indices)if(j!=i){
                        W d=dot(lines[j],tangent);
                        if(!d)throw std::runtime_error("repeated tangent");
                        signs[j]=(d<0)^(direction<0);
                    }
                    for(int sign:{0,1}){
                        signs[i]=sign;cover(false);cover(true);
                    }
                }
            }
        }
        std::cout<<removed<<' '<<mask<<" vertices "<<incident.size()<<" hex "<<hexes.size()
                 <<" tested "<<cases<<" infeasible "<<infeasible<<" witness_hex "<<found.size()
                 <<" scans "<<full_scans<<" uncovered "<<uncovered<<'\n';
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    Chart c(std::stoi(argv[1]),std::stoull(argv[2]));c.test();
    return c.uncovered!=0;
}
