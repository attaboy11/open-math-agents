// Reuses only the exact fixed-background preprocessing. A full visibility count
// replaces witness searches, and a complete side vector identifies each affine cell.
#define main lower_bound_sweep_main
#include "sweep.cpp"
#undef main
#include <map>
#include <unordered_map>
using Key = std::array<std::uint64_t,8>;
struct HashKey {
    std::size_t operator()(const Key& key) const {
        std::uint64_t v=0xcbf29ce484222325ULL;
        for(auto w:key) { v ^= w; v *= 0x100000001b3ULL; v ^= v>>23; }
        return v;
    }
};
struct Incident { int hex; bool clockwise; };
struct Distribution : Sweep {
    using Sweep::Sweep;
    std::vector<std::vector<Incident>> incident;
    std::vector<unsigned char> outside_count;
    std::unordered_map<Key,int,HashKey> recorded;
    int total=0;
    long long visits=0;
    Key key{};
    void flip(int j) {
        auto old=side[j]; side[j]^=1;
        key[(j-1)/64]^=std::uint64_t(1)<<((j-1)%64);
        for(const auto& inc:incident[j]){
            auto &count=outside_count[inc.hex];
            total-=count==1;
            count+=(old^inc.clockwise)?-1:1;
            total+=count==1;
        }
    }
    void save() {
        ++visits;
        auto [it,inserted]=recorded.emplace(key,total);
        if(!inserted && it->second!=total)throw std::logic_error("same cell, inconsistent count");
    }
    void sweep() {
        incident.resize(lines.size()+1);
        for(size_t u=0;u<hex.size();++u)
            for(int e:hex[u].edge)incident[std::abs(e)].push_back({int(u),e<0});
        outside_count.resize(hex.size());
        recorded.reserve(120000);
        for(size_t h=0;h<lines.size();++h){
            const auto [a,b,c]=lines[h];
            side[h+1]=0;
            std::vector<Cut> cuts;
            for(size_t j=0;j<lines.size();++j)if(j!=h){
                const auto &line=lines[j];
                Int slope=line.a*b-line.b*a, intercept=line.c*b-line.b*c;
                if(slope==0){if(intercept==0)throw std::logic_error("coincident lines");side[j+1]=intercept<0;}
                else{
                    side[j+1]=slope>0;Int u=-intercept,v=slope;
                    if(v<0){u=-u;v=-v;}
                    cuts.push_back({u,v,int(j)+1});
                }
            }
            key.fill(0);
            for(size_t j=0;j<lines.size();++j)if(side[j+1])key[j/64]|=std::uint64_t(1)<<(j%64);
            total=0;
            for(size_t k=0;k<hex.size();++k){
                int out=0;
                for(int e:hex[k].edge)out+=side[std::abs(e)]^(e<0);
                outside_count[k]=out;total+=out==1;
            }
            auto less=[](const Cut&x,const Cut&y){return x.num*y.den<y.num*x.den;};
            std::sort(cuts.begin(),cuts.end(),less);
            size_t t=0;
            for(;;){
                save();flip(int(h)+1);save();
                if(t==cuts.size())break;
                size_t end=t+1;
                while(end<cuts.size()&&!less(cuts[t],cuts[end]))++end;
                for(size_t j=t;j<end;++j)flip(cuts[j].id);
                t=end;
            }
        }
    }
};
int main() {
    std::array<Int,n> xs,ys;
    for(int i=0;i<n;i++)if(!(std::cin>>xs[i]>>ys[i]))return 2;
    Distribution d(xs,ys);
    if(d.collect(UINT32_MAX,0))throw std::logic_error("background has an existing convex seven");
    d.sweep();
    std::map<int,long long> hist;
    for(const auto &[sig,k]:d.recorded)++hist[k];
    for(auto [k,number]:hist)std::cout<<k<<' '<<number<<'\n';
    // For the first minimum cell in lexicographic key order, export every
    // exact line-side sign. The Python driver reconstructs rational coordinates.
    Key selected{};bool have=false;
    for(const auto &[sig,k]:d.recorded)if(k==hist.begin()->first&&(!have||sig<selected)){
        selected=sig;have=true;
    }
    std::cout<<"minimum_cell ";
    for(size_t j=0;j<d.lines.size();++j)std::cout<<((selected[j/64]>>(j%64))&1U);
    std::cout<<'\n';
    Int X,Y;
    while(std::cin>>X>>Y){
        Key query{};
        for(size_t j=0;j<d.lines.size();++j){
            const auto& line=d.lines[j];
            Int value=line.a*X+line.b*Y+line.c;
            if(value==0)throw std::logic_error("test query lies on a pair-line");
            if(value<0)query[j/64]|=std::uint64_t(1)<<(j%64);
        }
        std::cout<<"query "<<d.recorded.at(query)<<'\n';
    }
    std::cout<<"visits "<<d.visits<<'\n';
}
