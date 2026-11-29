#include "geometry.hpp"
U orig[N][N][N],good[N][N][N];
U find7(U next,int n,int* sel){
    if(n==7){U out=0;for(int i=0;i<n;i++)out|=U(1)<<sel[i];return out;}
    while(__builtin_popcountll(next)>=7-n){
        int k=__builtin_ctzll(next);next&=next-1;U rest=next;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)rest &= good[sel[i]][sel[j]][k];
        sel[n]=k;auto hit=find7(rest,n+1,sel);if(hit)return hit;
    }
    return 0;
}
int main(){
    std::set<U> charts;
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){
        U base=0;for(int k=0;k<N;k++)if(det(i,j,k)>0)base|=U(1)<<k;
        for(int s=0;s<4;s++){U v=base|U(s&1)<<i|U(s>>1)<<j;charts.insert(std::min(v,full^v));}
    }
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)for(int l=0;l<N;l++)if(l!=i&&l!=j&&l!=k){
        int s=int(det(i,j,k)<0)^int(det(i,j,l)<0)^int(det(i,k,l)<0)^int(det(j,k,l)<0);
        if(!s)orig[i][j][k]|=U(1)<<l;
    }
    // Each chart on a 32-point deletion has one or more extensions in the 
    // 33-point arrangement.  The canonical mask on the other 32 identifies it.
    std::set<std::pair<int,U>> clean,seen;
    for(U s:charts){
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)
            good[i][j][k]=orig[i][j][k]^s^(-U(__builtin_parityll(s & ((U(1)<<i)|(U(1)<<j)|(U(1)<<k))))); 
        int sel[7];
        U first=find7(full,0,sel);
        for(int i=0;i<N;i++){
            U allowed=full^(U(1)<<i); U canon=std::min(s&allowed,(full^s)&allowed);
            if(!seen.emplace(i,canon).second)continue;
            if(first && !(first&(U(1)<<i)))continue;
            if(!find7(allowed,0,sel))clean.emplace(i,canon);
        }
    }
    std::cerr<<"charts "<<charts.size()<<" deletion charts "<<seen.size()<<" clean "<<clean.size()<<"\n";
    for(auto [i,s]:clean)std::cout<<i<<' '<<s<<'\n';
    return 0;
}
