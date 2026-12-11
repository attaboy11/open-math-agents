// Strict contraction for prime-chain words in one residue class modulo four.
// Standard C++17, integer upper bounds throughout.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using I = std::uint64_t;
constexpr I scale = 1000000000ULL;
constexpr I modulus = 7*11*13*17*19*23;
constexpr I a = 841, b = 1000;
static_assert(a*a*a*a*2 > b*b*b*b, "four times the dimension must be less than one");
constexpr I power4 = (a*a*a*a + 999999) / 1000000;
static_assert(power4 < 600000, "geometric tail");
static I upper(I v, I num, I den) {
    if (v > 10'000'000'000'000ULL || num > 1000000 || den>1000000 || den==0)
        throw std::runtime_error("safety guard");
    return (v*num + den-1) / den;
}
struct Row {std::uint32_t p, child;};
static void check(unsigned c) {
    std::vector<unsigned char> done(modulus,0);
    std::vector<Row> rows;
    std::vector<std::size_t> starts;
    for (I p=1; p<modulus; ++p) {
        if(done[p] || std::gcd(p,modulus)!=1) continue;
        starts.push_back(rows.size());
        I r=p;
        do {
            if(done[r]) throw std::runtime_error("cycle");
            done[r]=1;
            rows.push_back({std::uint32_t(r),std::uint32_t(((r<<c)-1)%modulus)});
            r=(16*r)%modulus;
        } while (r!=p);
    }
    starts.push_back(rows.size());
    std::vector<I> v(modulus), next(modulus);
    for (auto r:rows) v[r.p]=scale;
    I mx=scale;
    std::cout << "class " << c << ", units " << rows.size() << ", cycles "
              << starts.size()-1 << std::endl;
    for (int step=1; step<=300; ++step) {
        I top=0;
        for (std::size_t i=1; i<starts.size(); ++i) {
            auto lo=starts[i-1],hi=starts[i];
            // G(p)=v(2^c*p-1)+x^4 G(16p), taking v=0 off the units.
            // Start 48 terms beyond the cycle endpoint with safe tail 3*max(v).
            I z=3*mx;
            for(unsigned m=48;m>0;--m) {
                auto r=rows[lo+(m-1)%(hi-lo)];
                z=v[r.child]+upper(z,power4,1000000);
            }
            for(auto k=hi;k>lo;--k) {
                auto r=rows[k-1];
                z=v[r.child]+upper(z,power4,1000000);
                I w=z;
                for(unsigned s=0;s<c;++s) w=upper(w,a,b);
                next[r.p]=w;
                top=std::max(top,w);
            }
        }
        v.swap(next);
        mx=top;
        if (step%10==0 || mx<scale)
            std::cout << "step " << step << " upper " << mx << "/" << scale << std::endl;
        if(mx<scale) return;
    }
    throw std::runtime_error("no strict contraction verified");
}
int main() {
    std::cout << "modulus " << modulus << ", x=" << a << "/" << b << ", x^4 <= " << power4 << "/1000000\n";
    check(1); check(3);
    std::cout << "verified both transfer operators" << std::endl;
}
