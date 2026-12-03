// Exact affine pair-line sweep for 32 distinct x-coordinates, in increasing x order.
// Adapted from research/erdos107-final/insertion/sweep.cpp. All geometry uses GMP.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Int = mpz_class;
using Mask = std::uint32_t;
constexpr int n = 32;
struct Line { Int a,b,c; };
struct Cut { Int num,den; int id; };
struct Hex { std::array<int,6> edge; };

struct Sweep {
    std::array<Int,n> x, y;
    std::array<long long,497> visits{};
    bool positive[n][n][n]{};
    Mask convex[n][n][n]{};
    int edge[n][n]{};
    std::vector<Line> lines;
    std::vector<Hex> hex;
    std::vector<int> recent;
    std::vector<bool> used;
    std::vector<unsigned char> side;
    int chosen[7]{};
    long long probes=0, cache_hits=0, full_scans=0;

    Sweep(std::array<Int,n> xs, std::array<Int,n> ys):x(std::move(xs)),y(std::move(ys)){
        for(int i=1;i<n;++i) if(x[i-1]>=x[i])throw std::runtime_error("sort input by strictly increasing x");

        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
            edge[i][j]=int(lines.size())+1;
            edge[j][i]=-edge[i][j];
            lines.push_back({y[i]-y[j],x[j]-x[i],x[i]*y[j]-x[j]*y[i]});
        }
        side.resize(lines.size()+1);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
            Int d=(x[j]-x[i])*(y[k]-y[i])-(x[k]-x[i])*(y[j]-y[i]);
            if(d==0)throw std::runtime_error("three collinear seed points");
            positive[i][j][k]=positive[j][k][i]=positive[k][i][j]=(d>0);
            positive[j][i][k]=positive[k][j][i]=positive[i][k][j]=(d<0);
        }
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
            for(int t=k+1;t<n;t++)
                if(!(positive[i][j][k]^positive[i][j][t]^positive[i][k][t]^positive[j][k][t]))
                    convex[i][j][k] |= Mask(1)<<t;
    }

    // Traverse all convex 6-subsets and separately flag any pre-existing 7.
    Mask collect(Mask candidates,int count){
        if(count==6){
            if(candidates){
                Mask witness=candidates&-candidates;
                for(int i=0;i<6;i++)witness |= Mask(1)<<chosen[i];
                return witness;
            }
            // Every vertex of a convex six has a unique next vertex for
            // which the remaining four points are all strictly to the left.
            Hex h;
            for(int j=0;j<6;j++){
                int a=chosen[j];bool found=false;
                for(int k=0;k<6 && !found;k++)if(k!=j){
                    int b=chosen[k];found=true;
                    for(int t=0;t<6;t++)if(t!=j && t!=k && !positive[a][b][chosen[t]]){found=false;break;}
                    if(found)h.edge[j]=edge[a][b];
                }
                if(!found)throw std::logic_error("invalid convex hexagon");
            }
            hex.push_back(h);
            return 0;
        }
        while(__builtin_popcount(candidates)>=6-count){
            int v=__builtin_ctz(candidates); candidates &= candidates-1;
            Mask remaining=candidates;
            for(int i=0;i<count;i++)for(int j=i+1;j<count;j++)
                remaining &= convex[chosen[i]][chosen[j]][v];
            chosen[count]=v;
            if(Mask witness=collect(remaining,count+1))return witness;
        }
        return 0;
    }

    bool visible_once(const Hex&h) const {
        int outside=0;
        for(int e:h.edge)outside+=side[std::abs(e)]^(e<0);
        return outside==1;
    }

    bool covered(){
        ++probes;
        for(int id:recent)if(visible_once(hex[id])){++cache_hits;return true;}
        ++full_scans;
        for(size_t j=0;j<hex.size();j++)if(visible_once(hex[j])){
            recent.insert(recent.begin(),static_cast<int>(j));
            if(recent.size()>140)recent.pop_back();
            used[j]=true;
            return true;
        }
        return false;
    }

    bool run(){
        used.resize(hex.size());
        for(size_t h=0;h<lines.size();h++){
            auto [a,b,c]=lines[h];
            std::vector<Cut> cuts;
            for(size_t j=0;j<lines.size();j++)if(j!=h){
                const Line &f=lines[j];
                Int slope=f.a*b-f.b*a, intercept=f.c*b-f.b*c;
                if(slope==0){
                    if(intercept==0)throw std::logic_error("repeated carrier");
                    side[j+1]=intercept<0;
                }else{
                    side[j+1]=slope>0;
                    Int u=-intercept,v=slope;
                    if(v<0){u=-u;v=-v;}
                    cuts.push_back({u,v,static_cast<int>(j)+1});
                }
            }
            auto less=[](const Cut &x,const Cut &y){return x.num*y.den<y.num*x.den;};
            std::sort(cuts.begin(),cuts.end(),less);
            size_t t=0;
            for(;;){
                for(int sign=0;sign<2;sign++){
                    side[h+1]=sign;
                    if(!covered()){
                        Int u,v;
                        if(cuts.empty()){u=0;v=1;}
                        else if(!t){u=cuts.front().num-cuts.front().den;v=cuts.front().den;}
                        else if(t==cuts.size()){u=cuts.back().num+cuts.back().den;v=cuts.back().den;}
                        else{u=cuts[t-1].num+cuts[t].num;v=cuts[t-1].den+cuts[t].den;}
                        // A noncarrier line has nonzero integer evaluation
                        // before scaling by one more than the largest y coefficient.
                        Int scale=x.back()-x.front()+1;
                        Int X=scale*b*u,Y=scale*(-a*u-c*v)+(sign?-1:1),Z=scale*b*v;
                        for(size_t j=0;j<lines.size();j++){
                            const auto &f=lines[j];Int val=f.a*X+f.b*Y+f.c*Z;
                            if(val==0 || (val<0)!=bool(side[j+1]))throw std::logic_error("bad representative");
                        }
                        std::cout<<"candidate "<<X<<' '<<Y<<' '<<Z<<'\n';
                        return false;
                    }
                }
                if(t==cuts.size())break;
                size_t end=t+1;
                while(end<cuts.size()&&!less(cuts[t],cuts[end]))++end;
                // k incident lines see this same point, each with k-1 others in this group.
                ++visits[end-t+1];
                for(size_t j=t;j<end;j++)side[cuts[j].id]^=1;
                t=end;
            }
        }
        return true;
    }
};
int main(){
    std::array<Int,n> xs,ys;
    for(int i=0;i<n;i++)if(!(std::cin>>xs[i]>>ys[i]))return 2;
    Sweep s(xs,ys);
    if(Mask w=s.collect(UINT32_MAX,0)){
        std::cout<<"existing "<<w<<'\n';return 0;
    }
    bool all=s.run();
    if(all){
        long long cells=1+s.lines.size(),intervals=s.lines.size();
        for(size_t k=2;k<s.visits.size();k++)if(s.visits[k]){
            if(s.visits[k]%k)throw std::logic_error("asymmetric incidence tally");
            auto points=s.visits[k]/k;cells+=points*(k-1);intervals+=points*k;
            std::cout<<"vertices "<<k<<' '<<points<<'\n';
        }
        if(2*intervals!=s.probes)throw std::logic_error("edge-side tally disagrees");
        std::cout<<"cells "<<cells<<'\n';
    }
    std::cout<<"summary "<<s.hex.size()<<' '<<s.probes<<' '<<s.full_scans<<' '
             <<std::count(s.used.begin(),s.used.end(),true)<<' '<<all<<'\n';
    return 0;
}
