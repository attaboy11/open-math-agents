// Independent, complete replay of preorder trees. Each board cell carries a
// uint64_t truth mask for 64 DIFFERENT branches. Enumerates progressions directly;
// no generator code, source-state propagation, or lookahead is shared.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using W=uint64_t;
using Cells=std::array<W,218>;
struct Board {Cells red{},blue{};};
struct AP15 { std::array<int,15> cells; };
struct AP3 {int a,b,c;};
std::vector<AP15> longAP;
std::vector<AP3> shortAP;
int minLimit=2;
std::vector<int> schedule={3,2,2,5};
uint64_t leaves=0,blocks=0,stages=0;
W live(const Board &s,W lanes){
    W clash=0;for(int j=0;j<218;j++)clash|=s.red[j]&s.blue[j];
    return lanes & ~clash;
}
void step(Board &s){
    auto &b=s.blue;
    auto &r=s.red;
    for(auto [x,y,z]:shortAP){
        b[x]|=r[y]&r[z];b[y]|=r[x]&r[z];b[z]|=r[x]&r[y];
    }
    for(const auto &p:longAP){
        W prefix[16];prefix[0]=~W(0);
        int j=0;for(int x:p.cells)prefix[j+1]=prefix[j]&b[x],j++;
        W suffix=~W(0);
        for(int k=14;k>=0;k--){int x=p.cells[k];r[x]|=prefix[k]&suffix;suffix&=b[x];}
    }
}
Cells pivot(const Board&s,W lanes){
    Cells two{},three{},free;
    for(int i=0;i<218;i++)free[i]=lanes & ~(s.red[i]|s.blue[i]);
    for(const auto &ap:longAP){
        W cnt0=lanes,cnt1=0,cnt2=0,cnt3=0;
        for(int x:ap.cells){
            const W b=s.blue[x],u=free[x];
            if(minLimit==3)cnt3=(cnt3&b)|(cnt2&u);
            cnt2=(cnt2&b)|(cnt1&u);
            cnt1=(cnt1&b)|(cnt0&u);
            cnt0&=b;
        }
        if(cnt2|cnt3)for(int x:ap.cells){two[x]|=cnt2;three[x]|=cnt3;}
    }
    Cells picked{};
    for(const Cells* pool:{&two,&three,&free}){
        for(int x=0;x<218;x++){W pick=lanes&(*pool)[x]&free[x];picked[x]|=pick;lanes&=~pick;}
    }
    return picked;
}
bool replay(Board s,W lanes,unsigned stage){
    stages++;lanes=live(s,lanes);
    for(int i=0;lanes && i<schedule[stage];i++){step(s);lanes=live(s,lanes);}
    if(!lanes)return true;
    if(stage+1==schedule.size())return false;
    Cells chosen=pivot(s,lanes);
    Board red=s;for(int j=0;j<218;j++){red.red[j]|=chosen[j];s.blue[j]|=chosen[j];}
    return replay(red,lanes,stage+1)&&replay(s,lanes,stage+1);
}
struct InputState{
    bool red[218]{}, blue[218]{};
};
Board batch;
int fill=0;
void flush(){
    if(!fill)return;
    if(!replay(batch,fill==64?~W(0):(W(1)<<fill)-1,0)){
        std::cerr<<"FAILED block "<<blocks<<" at leaf "<<leaves-fill<<"\n";std::exit(1);
    }
    blocks++;batch={};fill=0;
}
void read(std::istream&in,InputState &s){
    int tag=in.get();
    if(tag==255){
        for(int j=0;j<218;j++){if(s.red[j])batch.red[j]|=W(1)<<fill;if(s.blue[j])batch.blue[j]|=W(1)<<fill;}
        leaves++;if(++fill==64)flush();return;
    }
    if(tag<0||tag>=218){std::cerr<<"Malformed tree\n";std::exit(1);}
    bool was=s.red[tag];s.red[tag]=true;read(in,s);s.red[tag]=was;
    was=s.blue[tag];s.blue[tag]=true;read(in,s);s.blue[tag]=was;
}
int main(int argc,char **argv){
    if(argc<3){std::cerr<<"replay BRANCH TREE [2|3] [3,2,2,5] [+-literal ...]\n";return 1;}
    if(argc>3)minLimit=std::stoi(argv[3]);
    assert(minLimit==2||minLimit==3);
    if(argc>4){
        std::string text=argv[4];schedule.clear();
        while(!text.empty()){auto comma=text.find(',');schedule.push_back(std::stoi(text.substr(0,comma)));if(comma==std::string::npos)break;text.erase(0,comma+1);}
    }
    for(int a=0;a<218;a++)for(int d=1;a+2*d<218;d++)shortAP.push_back({a,a+d,a+2*d});
    for(int a=0;a<218;a++)for(int d=1;a+14*d<218;d++){
        AP15 p;for(int i=0;i<15;i++)p.cells[i]=a+i*d;longAP.push_back(p);
    }
    InputState s;s.red[121]=true;s.blue[217]=true;for(int j=108;j<121;j++)s.blue[j]=true;
    switch(std::stoi(argv[1])){
        case 1:s.red[106]=s.red[132]=true;break;
        case 2:s.red[106]=s.blue[132]=true;break;
        case 3:s.blue[106]=s.red[102]=true;break;
        case 4:s.blue[106]=s.blue[102]=true;break;
        default:return 1;
    }
    for(int j=5;j<argc;j++){int l=std::stoi(argv[j]);assert(l && std::abs(l)<=218);if(l>0)s.red[l-1]=true;else s.blue[-l-1]=true;}
    std::ifstream in(argv[2],std::ios::binary);if(!in)return 1;
    auto start=std::chrono::steady_clock::now();
    read(in,s);if(in.get()!=EOF)return 1;flush();
    std::cout<<"PASS "<<argv[2]<<": "<<leaves<<" explicit leaves, "<<blocks<<" packed groups, "<<stages<<" stages, "
      <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" sec\n";
}
