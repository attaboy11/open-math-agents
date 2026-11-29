// Read 32 integer heights, then homogeneous coordinates X Y Z of point 32.
// Enumerate every seven-subset and test whether its convex hull has seven vertices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Point { mpz_class x,y,z; };
using Seven = std::array<int,7>;

std::array<Point,33> points;
std::array<int,33> order;
int turn[33][33][33]{};
std::uint64_t triples=0, subsets=0;
std::vector<Seven> witnesses;

int hullChain(const Seven &s, bool reverse) {
    std::array<int,7> stack;
    int size=0;
    for(int t=0;t<7;t++) {
        int label=s[reverse ? 6-t : t];
        while(size>=2 && turn[stack[size-2]][stack[size-1]][label]<=0) --size;
        stack[size++]=label;
    }
    return size;
}
void visit(Seven &s,int used,int next) {
    if(used==7) {
        ++subsets;
        if(hullChain(s,false)+hullChain(s,true)-2==7) {
            Seven labels=s;
            std::sort(labels.begin(),labels.end());
            witnesses.push_back(labels);
        }
        return;
    }
    for(int i=next;i<=33-(7-used);i++) {
        s[used]=order[i];
        visit(s,used+1,i+1);
    }
}
int main() {
    for(int i=0;i<32;i++) {
        points[i].x=i;points[i].z=1;
        if(!(std::cin>>points[i].y))return 2;
    }
    Point &mobile=points[32];
    if(!(std::cin>>mobile.x>>mobile.y>>mobile.z)||mobile.z==0)return 2;
    if(mobile.z<0){mobile.x=-mobile.x;mobile.y=-mobile.y;mobile.z=-mobile.z;}
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[](int i,int j){
        const Point &a=points[i], &b=points[j];
        mpz_class dx=a.x*b.z-b.x*a.z;
        return dx<0 || (dx==0 && a.y*b.z<b.y*a.z);
    });
    for(int i=0;i<33;i++)for(int j=i+1;j<33;j++)for(int k=j+1;k<33;k++) {
        const Point &a=points[i], &b=points[j], &c=points[k];
        mpz_class determinant=a.x*(b.y*c.z-b.z*c.y)-a.y*(b.x*c.z-b.z*c.x)+a.z*(b.x*c.y-b.y*c.x);
        const int sign=sgn(determinant);
        if(!sign){std::cerr<<"collinear "<<i<<" "<<j<<" "<<k<<"\n";return 3;}
        turn[i][j][k]=turn[j][k][i]=turn[k][i][j]=sign;
        turn[j][i][k]=turn[k][j][i]=turn[i][k][j]=-sign;
        triples++;
    }
    Seven selected{};
    visit(selected,0,0);
    if(triples!=5456 || subsets!=4272048)throw std::logic_error("incomplete enumeration");
    std::sort(witnesses.begin(),witnesses.end());
    std::cout<<"{\"general_position\":true,\"triples\":"<<triples<<",\"subsets\":"<<subsets
             <<",\"heptagons\":"<<witnesses.size()<<",\"labels\":[";
    for(std::size_t i=0;i<witnesses.size();i++){
        if(i)std::cout<<",";
        std::cout<<"[";
        for(int j=0;j<7;j++){if(j)std::cout<<","; std::cout<<witnesses[i][j];}
        std::cout<<"]";
    }
    std::cout<<"]}\n";
}
