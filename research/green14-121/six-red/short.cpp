#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using W=uint64_t;
int n,k; W all; W pair_forces[64][64];
std::array<int,12> pts{}; unsigned long long tested=0,hits=0;
void run(int used, W avail, W blue){
    if(used==k){
        ++tested;
        for(int d=1;d*14<n;d++){
            W c2=blue & (blue>>d),c4=c2&(c2>>(2*d));
            W c8=c4&(c4>>(4*d));
            W starts=c8&(c4>>(8*d))&(c2>>(12*d))&(blue>>(14*d));
            while(starts){
                int a=std::countr_zero(starts); starts &= starts-1;
                // Each affine template has its leftmost red or first blue at zero.
                if(std::min(a,pts[0])!=0)continue;
                ++hits;
                std::cout<<a<<' '<<d;
                for(int i=0;i<k;i++)std::cout<<' '<<pts[i];
                std::cout<<'\n';
            }
        }
        return;
    }
    while(std::popcount(avail)>=k-used){
        int p=std::countr_zero(avail);avail&=avail-1;W f=blue;
        for(int i=0;i<used;i++)f|=pair_forces[p][pts[i]];
        pts[used]=p;run(used+1,avail&~f,f);
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 1;n=std::atoi(argv[1]);k=std::atoi(argv[2]);if(n>63 || k>12)return 1;
    all=(W(1)<<n)-1;
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){
        for(int x:{2*a-b,2*b-a,(a+b)%2?-1:(a+b)/2})
            if(x>=0&&x<n)pair_forces[a][b]|=W(1)<<x;
    }
    run(0,all,0);
    std::cerr<<n<<' '<<k<<" admissible_red_sets "<<tested<<" occurrences "<<hits<<'\n';
}
