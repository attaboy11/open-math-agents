#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Int=__int128_t;
std::vector<long long> y;
int p[7], n;
std::uint64_t totals[8]{}, contains[33][8]{};
int sign[33][33][33]{};
int chain(int k,bool reverse){
    int v[7], size=0;
    for(int ia=0;ia<k;ia++){
        int i=p[reverse?k-1-ia:ia];
        while(size>=2 && sign[v[size-2]][v[size-1]][i]<=0) --size;
        v[size++]=i;
    }
    return size;
}
void count(int used, int next){
    if(used>=4){
        if(chain(used,false)+chain(used,true)-2!=used)return;
        ++totals[used];
        for(int i=0;i<used;i++) ++contains[p[i]][used];
    }
    if(used==7)return;
    for(int i=next;i<n;i++){p[used]=i;count(used+1,i+1);}
}
int main(){
    long long a;while(std::cin>>a)y.push_back(a);
    n=y.size();if(n!=32 && n!=33)return 2;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)if(i!=j&&j!=k&&i!=k){
        Int d=(j-i)*(Int(y[k])-y[i])-(k-i)*(Int(y[j])-y[i]);
        if(!d)throw std::runtime_error("collinear old triple");
        sign[i][j][k]=d>0?1:-1;
    }
    count(0,0);
    for(int r=-1;r<n;r++){
        if(r>=0&&(n!=33 || totals[7]!=contains[r][7]))continue;
        std::cout<<r;
        for(int k=4;k<=7;k++)std::cout<<" "<<totals[k]-(r==-1?0:contains[r][k]);
        std::cout<<"\n";
    }
}
