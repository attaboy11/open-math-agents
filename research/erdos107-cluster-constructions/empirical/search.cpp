// For a concrete ordered set compute every endpoint convexity by cup/cap DP,
// then maximize the integer Baek–Balko score by branch-and-bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Point = std::array<long long,2>;
using Caps = std::array<int,33>;
using Matrix = std::array<Caps,33>;

int turn(const Point& a,const Point& b,const Point& c) {
    __int128 d=(__int128)(b[0]-a[0])*(c[1]-a[1])-(__int128)(b[1]-a[1])*(c[0]-a[0]);
    if(!d)throw std::runtime_error("collinear triple");
    return d>0;
}
Matrix capacities(const std::vector<Point>& p) {
    const int n=p.size();
    Matrix cap={};
    int sign[33][33][33]={};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
        sign[i][j][k]=turn(p[i],p[j],p[k]);
    for(int a=0;a<n;a++){
        Matrix best[2]={};
        for(int c=a+1;c<n;c++){
            int longest[2]={2,2};
            for(int b=a+1;b<c;b++){
                for(int dir=0;dir<2;dir++){
                    int path=sign[a][b][c]==dir?3:0;
                    for(int t=a+1;t<b;t++)
                        if(best[dir][t][b] && sign[t][b][c]==dir)
                            path=std::max(path,1+best[dir][t][b]);
                    best[dir][b][c]=path;
                    longest[dir]=std::max(longest[dir],path);
                }
            }
            cap[a][c]=8-longest[0]-longest[1];
        }
    }
    return cap;
}
struct Weights {
    int n;
    Matrix cap;
    Caps upper{}, x{}, y{}, bestx{}, besty{};
    int best=-1, choose[7][7]{}, prefix[5]={1,6,16,26,31};
    std::uint64_t explored=0;
    Weights(int size,const Matrix& bounds):n(size),cap(bounds){
        for(int a=0;a<=6;a++){choose[a][0]=1;for(int b=1;b<=a;b++)choose[a][b]=choose[a-1][b]+choose[a-1][b-1];}
        for(int a=0;a<n-1;a++){
            upper[a]=4;
            for(int b=a+1;b<n;b++)upper[a]=std::min(upper[a],cap[a][b]);
        }
    }
    int value(int i,int a,int b)const{
        if(!i)return prefix[a];
        if(i==n-1)return prefix[b];
        return choose[a+b][a];
    }
    void search(int i,int total,const Caps& remaining){
        ++explored;
        int bound=total;
        for(int j=i;j<n;j++){
            int maxTerm=0;
            for(int a=0;a<=upper[j];a++)maxTerm=std::max(maxTerm,value(j,a,std::min(6-a,remaining[j])));
            bound+=maxTerm;
        }
        if(bound<=best)return;
        if(i==n-1){
            x[i]=0;y[i]=remaining[i];best=total+value(i,0,y[i]);bestx=x;besty=y;
            return;
        }
        // At interior sites with Y=0 a positive X gives no benefit and only
        // tightens all future capacities. Explore the undominated choices.
        int maxX=i && !remaining[i]?0:upper[i];
        for(int a=0;a<=maxX;a++){
            x[i]=a;y[i]=i?std::min(6-a,remaining[i]):0;
            Caps next=remaining;
            for(int j=i+1;j<n;j++)next[j]=std::min(next[j],cap[i][j]-a);
            search(i+1,total+value(i,a,y[i]),next);
        }
    }
    void run(){
        Caps initial{};initial.fill(4);
        for(int i=0;i<n-1;i++)if(upper[i]<0)return;
        search(0,0,initial);
    }
};
int main(){
    // Input is a sequence of cases, with points already in projection order.
    // Orientation is taken in the original (positively oriented) plane.
    int n;
    while(std::cin>>n){
        if(n<2||n>32)return 2;
        std::vector<Point> p(n);
        for(auto& q:p)std::cin>>q[0]>>q[1];
        auto cap=capacities(p);
        Weights opt(n,cap);opt.run();
        std::cout<<opt.best<<' '<<opt.explored<<' ';
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)std::cout<<char('0'+6-cap[i][j]);
        for(int i=0;i<n;i++)std::cout<<' '<<opt.bestx[i]<<' '<<opt.besty[i];
        std::cout<<'\n';
    }
}
