// Reuse the independently checked old convex hexagons and exact pair-lines.
#define main boolean_insertion_main
#include "sweep.cpp"
#undef main
#include <climits>
struct Event{int at,change;};
struct Minimum {
    Sweep& s;
    int minimum=INT_MAX;
    long long probes=0;
    Int X,Y,Z;
    void line(int base){
        const int nlines=s.lines.size();
        const auto [a,b,c]=s.lines[base];
        std::vector<Cut> cuts;
        int at[497]{}, negative[497]{};
        for(int j=0;j<nlines;j++)if(j!=base){
            const auto &q=s.lines[j];
            Int slope=q.a*b-q.b*a, constant=q.c*b-q.b*c;
            if(slope==0){
                if(constant==0)throw std::logic_error("duplicate pair line");
                negative[j+1]=(constant<0);
                continue;
            }
            negative[j+1]=(slope>0);
            Int u=-constant,v=slope;if(v<0){u=-u;v=-v;}
            cuts.push_back({u,v,j+1});
        }
        auto less=[](const Cut&l,const Cut&r){return l.num*r.den<r.num*l.den;};
        std::sort(cuts.begin(),cuts.end(),less);
        std::vector<Cut> boundaries;
        for(const auto &q:cuts){
            if(boundaries.empty()||less(boundaries.back(),q))boundaries.push_back(q);
            at[q.id]=boundaries.size();
        }
        int intervals=boundaries.size()+1;
        // Each ordered hexagon edge changes visibility at most once along
        // the carrier. Add one to each interval with exactly one visible edge.
        for(int side=0;side<2;side++){
            negative[base+1]=side;
            std::vector<int> difference(intervals+1,0);
            for(const Hex& hex:s.hex){
                Event events[6];int used=0,visible=0;
                for(int edge:hex.edge){
                    int id=std::abs(edge),outside=negative[id]^(edge<0);
                    visible+=outside;
                    if(at[id])events[used++]={at[id],outside?-1:1};
                }
                std::sort(events,events+used,[](const Event&l,const Event&r){return l.at<r.at;});
                int start=0,k=0;
                while(k<used){
                    int end=events[k].at;
                    if(visible==1){difference[start]++;difference[end]--;}
                    while(k<used && events[k].at==end)visible+=events[k++].change;
                    start=end;
                }
                if(visible==1){difference[start]++;difference[intervals]--;}
            }
            int score=0;
            for(int i=0;i<intervals;i++){
                score+=difference[i];++probes;
                if(score>=minimum)continue;
                minimum=score;
                Int u,v;
                if(i==0){v=boundaries.front().den;u=boundaries.front().num-v;}
                else if(i==intervals-1){v=boundaries.back().den;u=boundaries.back().num+v;}
                else{v=boundaries[i-1].den+boundaries[i].den;u=boundaries[i-1].num+boundaries[i].num;}
                Int margin=2*(s.x.back()-s.x.front())+2; X=margin*b*u;Y=margin*(-a*u-c*v)+(side?-1:1);Z=margin*b*v;
                // At the carrier sample, the integer numerator evaluates to
                // a nonzero integer on every other line; |b_j| <= 31.
                for(int t=0;t<nlines;t++){
                    const auto &q=s.lines[t];Int val=q.a*X+q.b*Y+q.c*Z;
                    bool expect=negative[t+1]^(at[t+1]>0 && at[t+1]<=i);
                    if(val==0 || (val<0)!=expect)throw std::logic_error("wrong sampled chamber");
                }
            }
            if(score+difference[intervals]!=0)throw std::logic_error("unbalanced interval counts");
        }
    }
};
int main(){
    std::array<Int,n> x,y;for(int i=0;i<n;i++)if(!(std::cin>>x[i]>>y[i]))return 2;
    Sweep seed(x,y);if(seed.collect(UINT32_MAX,0))throw std::logic_error("seed contains convex seven");
    Minimum search{seed};
    for(int i=0;i<(int)seed.lines.size();i++)search.line(i);
    std::cout<<search.minimum<<" "<<search.X<<" "<<search.Y<<" "<<search.Z<<" "<<search.probes<<" "<<seed.hex.size()<<"\n";
}
