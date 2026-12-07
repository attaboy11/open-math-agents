#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using Wide = mpz_class;
using Profile = std::array<int,32>;
struct Result { long double ratio=0; int lo=0, hi=0; Wide left=0, right=1; };
class Cofactors {
    int n, full;
    std::vector<int> rev, card;
    std::vector<Wide> f;
    std::vector<std::vector<int>> bySize;
public:
    explicit Cofactors(int n): n(n),full((1<<n)-1),rev(full+1),card(full+1),f(full+1),bySize(n+1) {
        for(int s=0;s<=full;++s) {
            rev[s]=(rev[s>>1]>>1)|((s&1)<<(n-1));card[s]=std::popcount((unsigned)s);
            bySize[card[s]].push_back(s);
        }
    }
    Result evaluate(Profile g,int d) {
        g[d]=g[d+1];
        f[0]=1;
        for(int s=1;s<full;++s) {
            int row=card[s]-1; Wide acc=0;
            for(int c=s;c;c&=c-1) {
                int j=std::countr_zero((unsigned)c);
                acc+=f[s^(1<<j)] * g[std::abs(row-j)];
            }
            f[s]=acc;
        }
        std::array<Wide,19> far{},near{};
        for(int e=d;e<=d+1;++e) {
            const int len=n-e;
            auto &a=e==d?near:far;
            for(int i=0;2*i<len;++i) {
                const int c=1<<(i+e);
                Wide sum=0;
                for(int s:bySize[i])
                    if(!(s&c)) sum+=f[s]*f[rev[full^(s|c)]];
                a[i]=a[len-1-i]=sum;
            }
        }
        Result best;
        for(int l=0;l<n-d-1;++l) {
            Wide lhs=0,rhs=near[l];
            for(int h=l;h<n-d-1;++h) {
                lhs+=far[h]; rhs+=near[h+1];
                long double r=lhs.get_d()/rhs.get_d();
                if(r>best.ratio) best={r,l,h,lhs,rhs};
            }
        }
        return best;
    }
};

int main() {
    int n,d; while(std::cin>>n>>d){
        Profile f{}; for (int i=0; i<n; ++i) std::cin>>f[i];
        auto result=Cofactors(n).evaluate(f,d);
        std::cout<<n<<" "<<d<<" "<<result.lo<<" "<<result.hi<<" "<<std::setprecision(14)
          <<result.ratio<<" "<<result.left<<" "<<result.right<<"\n";
    }
}
