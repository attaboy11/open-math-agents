#include <cstring>
using Hex=std::array<unsigned char,6>;
using Bits=std::uint64_t;
constexpr Bits all_sectors=(Bits(1)<<62)-1;
struct Spine{int ray,mult;I x,y;};
std::map<std::string,std::array<std::vector<Hex>,N>> banks;
std::uint64_t backgrounds=0,centers=0,checks=0,kept_witness=0,fallback=0,complete_scans=0;
size_t max_bank=0;
std::map<std::string,std::set<Hex>> dictionary;
void check_state(const Drawing &P,const Signs &t,const std::string &base,int id){
    ++backgrounds;
    auto &book=banks[base];
    for(int p=0;p<N;p++){
        centers++;
        std::array<Spine,62> rays;int ix=0;
        for(int j=0;j<N;j++)if(j!=p){
            auto x=P[j].x-P[p].x,y=P[j].y-P[p].y;
            for(int s:{-1,1})rays[ix++]={j,s,s*x,s*y};
        }
        auto part=[](const Spine &v){return v.y<0 || (v.y==0 && v.x<0);};
        std::sort(rays.begin(),rays.end(),[&](const Spine &a,const Spine &b){
            if(part(a)!=part(b))return part(a)<part(b);
            return W(a.x)*b.y-W(a.y)*b.x>0;
        });
        Bits left[N]={};
        for(int k=0;k<62;k++)if(rays[k].mult==1){
            if(rays[(k+31)%62].ray!=rays[k].ray || rays[(k+31)%62].mult==1)std::abort();
            Bits v=(Bits(1)<<31)-1;
            left[rays[k].ray]= k==0 ? v : ((v<<k)|(v>>(62-k)))&all_sectors;
        }
        Bits todo=all_sectors;
        std::vector<Hex> used;
        auto use=[&](const Hex &h,bool check){
            Bits add=todo&~(left[h[1]]^left[h[5]]);
            if(!add)return false;
            if(check){
                // Cyclic boundary p,h1,...,h5 is strictly convex exactly when each CCW
                // oriented support line leaves the other four points on its left.
                for(int k=0;k<6;k++)for(int l=2;l<6;l++)
                    if(t[h[k]][h[(k+1)%6]][h[(k+l)%6]]<0)return false;
            }
            todo&=~add;used.push_back(h);return true;
        };
        auto &bank=book[p];
        for(const Hex &h:bank){++checks;use(h,true);if(!todo)break;}
        if(todo){
            ++fallback;
            std::array<int,5> q={0,1,2,3,4};int available[N-1];
            for(int i=0,j=0;i<N;i++)if(i!=p)available[j++]=i;
            do{
                int a[6];bool pivot=false;int j=0;
                // The construction maintains increasing original abscissae.
                for(int c=0;c<6;++c){
                    if(!pivot&&(j==5 || p<available[q[j]])){a[c]=p;pivot=true;}
                    else a[c]=available[q[j++]];
                }
                int hull[12],count=0;
                for(int d=0;d<2;d++){
                    int start=count;
                    for(int k=0;k<6;k++){
                        int x=a[d?5-k:k];
                        while(count>=start+2&&t[hull[count-2]][hull[count-1]][x]<0)--count;
                        hull[count++]=x;
                    }
                    --count;
                }
                if(count==6){
                    int k=0;while(hull[k]!=p)++k;Hex h;
                    for(int m=0;m<6;m++)h[m]=hull[(k+m)%6];
                    if(use(h,true)){
                        Hex key;auto at=std::min_element(h.begin(),h.end())-h.begin();
                        for(int m=0;m<6;m++)key[m]=h[(at+m)%6];
                        dictionary[base].insert(key);
                        ++kept_witness;if(!todo)break;}
                }
                int c=4;while(c>=0&&q[c]==N-1-5+c)--c;
                if(c<0){++complete_scans;break;}q[c]++;
                while(++c<5)q[c]=q[c-1]+1;
            }while(true);
        }
        if(todo){
            const int k=__builtin_ctzll(todo);std::ofstream out("miss.txt");
            out<<id<<" "<<base<<" "<<p<<" "<<k<<"\n";
            for(auto a:P)out<<a.x<<" "<<a.y<<"\n";
            out<<rays[k].x+rays[(k+1)%62].x<<" "<<rays[k].y+rays[(k+1)%62].y<<"\n";
            out.close();std::exit(9);
        }
        // Recently useful certificates stay near the front. Older certificates
        // may help again; finite eviction never changes the exhaustive fallback.
        std::vector<Hex> fresh=used;
        for(const auto &h:bank){
            if(fresh.size()==160)break;
            if(std::find(used.begin(),used.end(),h)==used.end())fresh.push_back(h);
        }
        bank.swap(fresh);max_bank=std::max(max_bank,bank.size());
    }
    if(backgrounds%1000==0)std::cerr<<backgrounds<<" covered\n";
}
void finish_scan(){
    std::ofstream dict("witnesses.txt");
    for(const auto &family:dictionary)for(const auto &h:family.second){dict<<family.first;for(int v:h)dict<<" "<<v;dict<<"\n";}
    std::ofstream f("result.json");
    f<<"{\"distinct_new_backgrounds\":"<<backgrounds<<",\"pivots_tested\":"<<centers
     <<",\"sectors_checked\":"<<centers*62<<",\"uncovered\":0,\"cache_candidates_examined\":"<<checks
     <<",\"cache_misses_needing_finite_subsets\":"<<fallback<<",\"new_support_witnesses\":"<<kept_witness
     <<",\"maximum_cache_size\":"<<max_bank<<",\"completed_fallbacks_before_coverage\":"<<complete_scans<<"}\n";
}
