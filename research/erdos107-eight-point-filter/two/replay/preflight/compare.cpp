#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = uint64_t;
using Histogram = std::array<int, 32>;
int first(Mask mask) { return __builtin_ctzll(mask); }
int count(Mask mask) { return __builtin_popcountll(mask); }
struct Point { int64_t x, y; };
struct Type {
    std::vector<Point> points;
    Mask left[64][64]{};
    explicit Type(const std::string& file) {
        std::ifstream in(file); Point p;
        while (in >> p.x >> p.y) points.push_back(p);
        if (points.size() < 3 || points.size() > 63 || !in.eof()) throw std::runtime_error("invalid points file");
        for (int i=0;i<size();i++) for (int j=0;j<size();j++) for (int k=0;k<size();k++) {
            if (i==j || i==k || j==k) continue;
            auto a=points[i],b=points[j],c=points[k];
            auto dx=[](int64_t v, int64_t u) {return (__int128)v-u;};
            auto det=dx(b.x,a.x)*dx(c.y,a.y) - dx(b.y,a.y)*dx(c.x,a.x);
            if (!det) throw std::runtime_error("three collinear points");
            if (det>0) left[i][j] |= Mask(1)<<k;
        }
    }
    int size() const {return (int)points.size();}
    Mask all() const {return (Mask(1)<<size())-1;}
    Histogram profile(Mask subset) const {
        Histogram h{}; const int n=count(subset);
        for (Mask r=subset;r;r &=r-1) {
            int i=first(r);
            for (Mask s=r&(r-1);s;s &=s-1) {
                int j=first(s), l=count(left[i][j]&subset);
                ++h[std::min(l,n-2-l)];
            }
        }
        return h;
    }
    std::vector<int> hull(Mask m) const {
        Mask hull=0;
        for (Mask r=m;r;r&=r-1) for (Mask s=r&(r-1);s;s&=s-1) {
            int i=first(r),j=first(s); int l=count(left[i][j]&m);
            if (l==0 || l==count(m)-2) hull|=(Mask(1)<<i)|(Mask(1)<<j);
        }
        std::vector<int> answer; while(hull){answer.push_back(first(hull)); hull&=hull-1;}
        return answer;
    }
    std::vector<int> radial(Mask m, int pivot, bool reflected) const {
        std::vector<int> v; m^=Mask(1)<<pivot;
        while(m){v.push_back(first(m)); m&=m-1;}
        std::sort(v.begin(),v.end(),[&](int a,int b){return a!=b && (bool((left[pivot][a]>>b)&1) != reflected);});
        return v;
    }
};

struct Counter {
    const Type& small; const Type& large; Histogram target; int pivot; std::vector<int> order;
    int subsets=0, hullMatches=0, profileMatches=0, mapsTested=0, embeddings=0;
    Counter(const Type& a,const Type& b): small(a),large(b),target(a.profile(a.all())),
        pivot(a.hull(a.all()).at(0)),order(a.radial(a.all(),pivot,false)) {}
    void test(Mask m) {
        ++subsets;
        auto profile=large.profile(m);
        if(profile[0]!=target[0]) return;
        ++hullMatches;
        if(profile!=target) return;
        ++profileMatches;
        for(int p:large.hull(m)) for(int reflect=0;reflect<2;reflect++) {
            ++mapsTested; auto image=large.radial(m,p,reflect); std::array<int,64> map{}; map[pivot]=p;
            for(size_t i=0;i<order.size();i++) map[order[i]]=image[i];
            bool same=true;
            for(int i=0;i<small.size()&&same;i++) for(int j=i+1;j<small.size()&&same;j++)
                for(int k=j+1;k<small.size()&&same;k++) {
                    int a=(small.left[i][j]>>k)&1, b=(large.left[map[i]][map[j]]>>map[k])&1;
                    same=(a==(b^reflect));
                }
            if(same) {++embeddings; std::cout << "embedding"; for(int i=0;i<small.size();i++) std::cout<<' '<<map[i]; std::cout<<'\n';}
        }
    }
    void omit(int from,int remaining,Mask m) {
        if(!remaining){test(m);return;}
        for(int i=from;i<=large.size()-remaining;i++) omit(i+1,remaining-1,m^(Mask(1)<<i));
    }
};
int main(int argc,char**argv) {
    if(argc<3) return 2;
    Type large(argv[1]);
    for(int n=2;n<argc;n++) {
        Type small(argv[n]); Counter c(small,large); c.omit(0,large.size()-small.size(),large.all());
        std::cout << argv[n] << " n="<<small.size()<<" subsets="<<c.subsets<<" hull="<<c.hullMatches
          <<" profile="<<c.profileMatches<<" tested_bijections="<<c.mapsTested<<" embeddings="<<c.embeddings<<" profile=";
        for(int i=0;i<=(small.size()-2)/2;i++) std::cout<<(i?",":"")<<c.target[i]; std::cout<<'\n';
    }
}
