// Deterministic integer-coordinate walk through seven-free configurations.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
constexpr int n=32;
using Heights=array<long long,n>;
long long turn(const Heights &y,int a,int b,int c){
    return (b-a)*(y[c]-y[a])-(c-a)*(y[b]-y[a]);
}
// Fix the leftmost vertex. Angularly increasing rays and positive consecutive
// turns characterize a strictly convex chain that closes back to that vertex.
bool seven_free(const Heights &y){
    int s[n][n][n]={};
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
        auto d=turn(y,a,b,c); if(d==0)return false;
        int t=(d>0?1:-1);
        s[a][b][c]=s[b][c][a]=s[c][a][b]=t;
        s[a][c][b]=s[c][b][a]=s[b][a][c]=-t;
    }
    for(int a=0;a<=n-7;a++){
        vector<int> rays;
        for(int j=a+1;j<n;j++)rays.push_back(j);
        sort(rays.begin(),rays.end(),[&](int j,int k){return s[a][j][k]>0;});
        int best[n][n]={};
        for(int j=0;j<(int)rays.size();j++)for(int k=j+1;k<(int)rays.size();k++){
            int length=3;
            for(int i=0;i<j;i++)if(s[rays[i]][rays[j]][rays[k]]>0)
                length=max(length,1+best[i][j]);
            if(length>=7)return false;
            best[j][k]=length;
        }
    }
    return true;
}
int deltas(const Heights &a,const Heights &b){
    int changes=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
        changes+=(turn(a,i,j,k)>0)!=(turn(b,i,j,k)>0);
    return changes;
}
// A search score counting vertical cuts with a single sign among all mixed
// triples in x order. Used only to prioritize samples.
int splits(const Heights& y){
    int total=0;
    for(int cut=1;cut<n;cut++){
        bool neg=false,pos=false;
        for(int i=0;i<cut;i++)for(int k=cut;k<n;k++)for(int j=i+1;j<k;j++){
            if(turn(y,i,j,k)>0)pos=true;else neg=true;
        }
        total+=(!pos||!neg);
    }
    return total;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    unsigned seed=stoul(argv[1]);mt19937 rng(seed);
    Heights original;
    for(auto& v:original){if(!(cin>>v))return 3;v*=32;}
    if(!seven_free(original))return 4;
    Heights cur=original,best=original;
    int accepted=0, attempts=0,score=0,bestsplits=splits(best);
    for(int step=0;step<1800;step++){
        int c=rng()%n;
        map<long double,long long> bounds;
        for(int i=0;i<n;i++)if(i!=c)for(int j=i+1;j<n;j++)if(j!=c){
            long long num=(j-i)*cur[i]+(c-i)*(cur[j]-cur[i]),den=j-i;
            auto val=(long double)num/den;
            bounds[val]=0;
        }
        vector<long double> thresholds;
        for(auto p:bounds)thresholds.push_back(p.first);
        int index=lower_bound(thresholds.begin(),thresholds.end(),cur[c])-thresholds.begin();
        int sign=(rng()%2)?1:-1,dist;
        switch(rng()%6){
          case 0: dist=1+rng()%max(1,(int)thresholds.size());break;
          case 1: dist=1+rng()%22;break;
          case 2: dist=1+rng()%8;break;
          default:dist=1+rng()%2;
        }
        int select=index+sign*dist;
        if(select<0||select>(int)thresholds.size())continue;
        auto lo=select==0?thresholds.front()-1000:thresholds[select-1];
        auto hi=select==(int)thresholds.size()?thresholds.back()+1000:thresholds[select];
        auto ymin=(long long)floor(lo)+1,ymax=(long long)ceil(hi)-1;
        if(ymin>ymax)continue;
        auto trial=cur;trial[c]=ymin+(ymax-ymin)/2;
        if(abs(trial[c])>500000000)continue;
        ++attempts;
        if(!seven_free(trial))continue;
        int distance=deltas(original,trial);
        if(distance<deltas(original,cur) && rng()%3!=0)continue;
        accepted++;cur=trial;
        int split=splits(cur);
        if(split<bestsplits||(split==bestsplits && distance>score)){
            score=distance;best=cur;bestsplits=split;
        }
    }
    cerr<<"tested "<<attempts<<" accepted "<<accepted<<" flipped "<<score<<" separated "<<bestsplits<<'\n';
    for(auto v:best)cout<<v<<' ';cout<<'\n';
}
