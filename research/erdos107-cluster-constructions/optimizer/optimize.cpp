// Exact search over all integer X. For a fixed X the largest legal Y is
// simultaneously optimal at every site because each objective term is monotone.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>

struct Optimize {
    int n, k, cap[16][16]{}, upper[16]{}, x[16]{}, y[16]{};
    int bx[16]{},by[16]{}, best=-1;
    std::uint64_t leaves=0;
    int bin[22][22]{},prefix[22]{};
    Optimize(int n_,int k_,const std::string& profile):n(n_),k(k_){
        for(int a=0;a<=k;a++){bin[a][0]=1;for(int b=1;b<=a;b++)bin[a][b]=bin[a-1][b-1]+bin[a-1][b];}
        for(int a=0;a<=k-2;a++)prefix[a]=bin[k-2][a]+(a?prefix[a-1]:0);
        std::size_t j=0;
        for(int a=0;a<n;a++){
            upper[a]=k-1;
            for(int b=a+1;b<n;b++){cap[a][b]=k-1-(profile.at(j++)-'0');upper[a]=std::min(upper[a],cap[a][b]);}
        }
        if(j!=profile.size())throw std::runtime_error("malformed endpoint profile");
    }
    void dfs(int i,int total){
        int bound=k-1;
        for(int j=0;j<i;j++)bound=std::min(bound,cap[j][i]-x[j]);
        if(bound<0)return;
        if(i==n-1){
            ++leaves;y[i]=bound;int value=total+prefix[bound];
            if(value>best){best=value;std::copy(x,x+n,bx);std::copy(y,y+n,by);}
            return;
        }
        for(x[i]=0;x[i]<=upper[i];++x[i]){
            y[i]=i?std::min(k-1-x[i],bound):0;
            dfs(i+1,total+(i?bin[x[i]+y[i]][x[i]]:prefix[x[i]]));
        }
    }
};
int main(int argc,char**argv){
    int n=argc>=2?std::stoi(argv[1]):0,k=argc>=3?std::stoi(argv[2]):7;
    if(n<2||n>10||k<3||k>15)return 2;
    std::string p;std::uint64_t total,real,ex;
    while(std::cin>>p>>total>>real>>ex){
        Optimize o(n,k,p);o.dfs(0,0);
        std::cout<<p<<' '<<total<<' '<<real<<' '<<o.best<<' '<<o.leaves;
        for(int j=0;j<n;j++)std::cout<<' '<<o.bx[j];
        for(int j=0;j<n;j++)std::cout<<' '<<o.by[j];
        std::cout<<'\n';
    }
}
