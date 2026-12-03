// Exhaust the four-point packet prefix tree on eight ordered labels.
// Input: 96 excluded masks (lexicographic triples, bit 0 on the left), then
// the list of short disallowed conjunctions in the same signed 1-based IDs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
struct Pattern {Word pos=0,neg=0;};
using Packet = std::array<int,4>;
std::array<std::vector<Packet>,56> packet_at;
std::array<int,56> lex_id;
std::vector<Pattern> rules;
std::set<Word> excluded, seen;
std::uint64_t leaves=0, hits=0;

bool allowed(const Packet& p,Word w){
    int prior=(w>>p[0])&1;
    int changes=0;
    for(int i=1;i<4;++i){
        int bit=(w>>p[i])&1;
        changes+=bit!=prior;
        prior=bit;
    }
    return changes<=1;
}

void visit(int d,Word w){
    if(d==56){
        ++leaves;
        bool short_hit=false;
        for(const auto& r:rules)
            if((w&r.pos)==r.pos && (w&r.neg)==0){short_hit=true;break;}
        bool full_hit=excluded.count(w)!=0;
        if(short_hit!=full_hit)throw std::runtime_error("short/full rules disagree");
        if(full_hit){++hits;seen.insert(w);}
        return;
    }
    for(int bit=0;bit<=1;++bit){
        Word v=w|(Word(bit)<<lex_id[d]);
        bool ok=true;
        for(const auto& p:packet_at[d])
            if(!allowed(p,v)){ok=false;break;}
        if(ok)visit(d+1,v);
    }
}

int main(){
    int ids[8][8][8]={}, depth[56],count=0;
    for(int a=0;a<8;++a)for(int b=a+1;b<8;++b)for(int c=b+1;c<8;++c)ids[a][b][c]=count++;
    int at=0;
    for(int c=2;c<8;++c)for(int b=1;b<c;++b)for(int a=0;a<b;++a){
        int i=ids[a][b][c];lex_id[at]=i;depth[i]=at;++at;
    }
    for(int a=0;a<8;++a)for(int b=a+1;b<8;++b)for(int c=b+1;c<8;++c)for(int d=c+1;d<8;++d){
        Packet packet={ids[a][b][c],ids[a][b][d],ids[a][c][d],ids[b][c][d]};
        int last=0;for(int q:packet)last=std::max(last,depth[q]);
        packet_at[last].push_back(packet);
    }
    int nw,nr;if(!(std::cin>>nw>>nr))return 2;
    for(int i=0;i<nw;++i){
        std::string s;std::cin>>s;
        if(s.size()!=56||s.find_first_not_of("+-")!=std::string::npos)return 2;
        Word w=0;
        for(int j=0;j<56;++j)if(s[j]=='+')w|=Word(1)<<j;
        excluded.insert(w);
    }
    for(int i=0;i<nr;++i){
        Pattern p;int v;
        while(std::cin>>v && v){
            if(std::abs(v)>56)return 2;
            (v>0?p.pos:p.neg)|=Word(1)<<(std::abs(v)-1);
        }
        rules.push_back(p);
    }
    visit(0,0);
    if(seen!=excluded)return 3;
    std::cout<<"{\"packet_compatible\":"<<leaves<<",\"excluded\":"<<hits<<",\"remaining\":"<<leaves-hits
             <<",\"checked_short_rules\":"<<rules.size()<<",\"short_full_mismatches\":0}\n";
}
