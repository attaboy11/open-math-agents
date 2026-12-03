// Enumerate ordered rank-3 signotopes; group by the size of the largest
// convex polygon with each possible pair of extreme horizontal labels.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Word=std::uint64_t;
struct Quad{int v[4];};
struct Prof{std::uint64_t total=0, real=0; Word example=0;};
struct Run {
    int n, m=0, id[8][8][8]{}, depth[56]{}, lex[56]{};
    std::vector<Quad> packets[56];
    std::vector<Quad> allq;
    std::vector<int> qbits;
    int first[256],last[256],size[256];
    std::map<std::string,Prof> prof;
    std::vector<Word> forbidden;
    std::uint64_t leaves=0;
    Run(int count):n(count){
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)id[i][j][k]=m++;
        int d=0;
        for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){int q=id[i][j][k];depth[q]=d;lex[d++]=q;}
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int e=c+1;e<n;e++){
            Quad q{{id[a][b][c],id[a][b][e],id[a][c][e],id[b][c][e]}};
            int mx=0;for(int x:q.v)mx=std::max(mx,depth[x]);packets[mx].push_back(q);
            allq.push_back(q);qbits.push_back((1<<a)|(1<<b)|(1<<c)|(1<<e));
        }
        for(int s=1;s<(1<<n);s++){
            first[s]=__builtin_ctz(s);last[s]=31-__builtin_clz(s);size[s]=__builtin_popcount(s);
        }
    }
    static bool bit(Word w,int j){return (w>>j)&1;}
    void record(Word word){
        ++leaves;
        bool convex[256];
        std::fill(convex,convex+(1<<n),true);
        // An affine four-circuit with a 2:2 sign split is convex.
        for(std::size_t i=0;i<allq.size();i++){
            const auto&q=allq[i].v;
            const int pc=bit(word,q[3])+!bit(word,q[2])+bit(word,q[1])+!bit(word,q[0]);
            convex[qbits[i]]=pc==2;
        }
        unsigned char profile[8][8]{};
        for(int s=1;s<(1<<n);s++){
            int k=size[s];if(k<2)continue;
            if(k>=5){
                // A >=5 point set is convex iff every one-label deletion is convex.
                for(int t=s;t;t&=t-1){
                    if(!convex[s^(t&-t)]){convex[s]=false;break;}
                }
            }
            if(convex[s])profile[first[s]][last[s]]=std::max<int>(k,profile[first[s]][last[s]]);
        }
        std::string key;
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)key+=char('0'+profile[a][b]);
        auto& r=prof[key];++r.total;
        if(!std::binary_search(forbidden.begin(),forbidden.end(),word)){
            ++r.real;r.example=word;
        }
    }
    void visit(int d,Word w){
        if(d==m){record(w);return;}
        for(int b=0;b<2;b++){
            Word v=w|(Word(b)<<lex[d]);bool good=true;
            for(const auto& q:packets[d]){
                int changes=0;for(int k=1;k<4;k++)changes+=bit(v,q.v[k-1])!=bit(v,q.v[k]);
                if(changes>1){good=false;break;}
            }
            if(good)visit(d+1,v);
        }
    }
};
int main(int argc,char**argv){
    int n=argc==2?std::stoi(argv[1]):0;if(n<2||n>8)return 2;Run r(n);
    if(n==8){std::string s;while(std::cin>>s){if(s.size()!=56)return 2;Word w=0;for(int i=0;i<56;i++)if(s[i]=='+')w|=Word(1)<<i;r.forbidden.push_back(w);}if(r.forbidden.size()!=96)return 2;std::sort(r.forbidden.begin(),r.forbidden.end());}
    r.visit(0,0);
    for(const auto& kv:r.prof)std::cout<<kv.first<<' '<<kv.second.total<<' '<<kv.second.real<<' '<<kv.second.example<<'\n';
    std::cerr<<n<<" labels "<<r.leaves<<" signs "<<r.prof.size()<<" profiles\n";
}
