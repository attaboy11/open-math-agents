#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using Int=__int128_t;
using Mask=std::uint64_t;
long long y[33];
int q[7], removed;
bool convex[33][33][33][33]{}, neg[33][33][33]{};
long long totals[8]{};
void visit(int used, int next){
    if(used>=4) ++totals[used];
    if(used==7)return;
    for(int i=next;i<33;i++)if(i!=removed){
        bool ok=true;
        for(int a=0;a<used && ok;a++)for(int b=a+1;b<used && ok;b++)
            for(int c=b+1;c<used;c++)if(!convex[q[a]][q[b]][q[c]][i]){ok=false;break;}
        if(ok){q[used]=i;visit(used+1,i+1);}
    }
}
int main(){
    for(long long &h:y)if(!(std::cin>>h))return 2;
    for(int a=0;a<33;a++)for(int b=a+1;b<33;b++)for(int c=b+1;c<33;c++){
        Int d=(b-a)*(Int(y[c])-y[a])-(c-a)*(Int(y[b])-y[a]);
        if(!d)throw std::runtime_error("old collinearity");neg[a][b][c]=(d<0);
    }
    Mask mask;
    while(std::cin>>removed>>mask){
        for(int a=0;a<33;a++)for(int b=a+1;b<33;b++)for(int c=b+1;c<33;c++)for(int d=c+1;d<33;d++){
            bool parity=neg[a][b][c]^neg[a][b][d]^neg[a][c][d]^neg[b][c][d];
            parity ^= ((mask>>a)^(mask>>b)^(mask>>c)^(mask>>d))&1;
            convex[a][b][c][d]=!parity;
        }
        for(auto &count:totals)count=0;
        visit(0,0);
        std::cout<<removed<<' '<<mask;
        for(int k=4;k<=7;k++)std::cout<<' '<<totals[k];
        std::cout<<'\n';
    }
}
