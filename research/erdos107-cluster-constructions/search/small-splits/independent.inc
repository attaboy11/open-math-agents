// Audit the witness library, recomputing convex hulls from scratch and testing
// the symbolic direction immediately counterclockwise of each *positive* ray.
// The opposite sector reverses every side sign, preserving equality.
using VMask=std::uint32_t;
using Witness=std::array<int,6>;
std::map<std::string,std::vector<Witness>> library;
int audited=0;
std::uint64_t hulls=0;
void check_state(const Drawing &P,const Signs&,const std::string &base,int){
    if(library.empty()){
        std::ifstream dict("witnesses.txt");std::string name;while(dict>>name){Witness w;for(auto &i:w)if(!(dict>>i))throw std::logic_error("truncated witness");
           std::sort(w.begin(),w.end());if(w.front()<0 || w.back()>=N || std::unique(w.begin(),w.end())!=w.end())throw std::logic_error("bad witness");
           library[name].push_back(w);}
    }
    VMask left[N][N]{}; VMask open[N];int remaining=N;
    for(int p=0;p<N;p++){
        open[p]=~(VMask(1)<<p);
        for(int a=0;a<N;a++)if(a!=p){
            left[p][a]=VMask(1)<<a;
            for(int c=0;c<N;c++)if(c!=p&&c!=a){
                W z=(W(P[a].x)-P[p].x)*(W(P[c].y)-P[p].y)-(W(P[a].y)-P[p].y)*(W(P[c].x)-P[p].x);
                if(!z)throw std::logic_error("nongeneric input");
                if(z>0)left[p][a]|=VMask(1)<<c;
            }
        }
    }
    for(const Witness &w:library.at(base)){
        bool wanted=false;for(int i:w)wanted|=bool(open[i]);if(!wanted)continue;
        // Label order agrees with increasing abscissa in the generator.
        int cycle[12],n=0;for(int dir=0;dir<2;dir++){
            int st=n;for(int j=0;j<6;j++){
                int v=w[dir?5-j:j];
                while(n>st+1 && !(left[cycle[n-2]][cycle[n-1]]&(VMask(1)<<v)))--n;
                cycle[n++]=v;
            }--n;
        }
        ++hulls;if(n!=6)continue;
        for(int j=0;j<n;j++){
            int p=cycle[j],a=cycle[(j+5)%6],b=cycle[(j+1)%6];
            if(open[p]){open[p]&=left[p][a]^left[p][b];if(!open[p])--remaining;}
        }
        if(!remaining)break;
    }
    if(remaining)throw std::logic_error("witness library left an uncovered orbit");
    ++audited;
}
void finish_scan(){
    std::ofstream out("independent.json");
    out<<"{\"regenerated_distinct_backgrounds\":"<<audited<<",\"pivots\":"<<std::uint64_t(audited)*N
       <<",\"unoriented_sector_pairs\":"<<std::uint64_t(audited)*N*(N-1)<<",\"covered_directed_sectors\":"<<std::uint64_t(audited)*2*N*(N-1)
       <<",\"six_point_hulls_examined\":"<<hulls<<",\"uncovered\":0}\n";
}
