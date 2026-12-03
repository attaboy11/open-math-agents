// Based on the charts.cpp enumeration in the Dec 2 Erdős 107 projective audit.
// Input: 32 general-position integer points. Output: chart and convex-7 masks.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>

using Mask = std::uint32_t;
using Wide = __int128_t;
constexpr int n = 32;
constexpr Mask full = ~Mask(0);
struct Point { long long x, y; };
std::array<Point,n> points;
Mask original[n][n][n]{};
Mask allowed_fourth[n][n][n]{};

int sign(int i, int j, int k) {
    const auto [x,y] = points[i];
    const auto [u,v] = points[j];
    const auto [a,b] = points[k];
    const Wide area = (Wide(u)-x)*(Wide(b)-y)-(Wide(a)-x)*(Wide(v)-y);
    if (!area) throw std::runtime_error("degenerate original triple");
    return area > 0 ? 1 : -1;
}

Mask bit(int i) { return Mask(1) << i; }

Mask heptagon(Mask available, Mask chosen, int size, std::array<int,7>& indices) {
    if (size == 7) return chosen;
    while (__builtin_popcount(available) >= 7-size) {
        const int k = __builtin_ctz(available);
        available &= available-1;
        Mask next = available;
        for (int i=0; i<size; ++i)
            for (int j=i+1; j<size; ++j)
                next &= allowed_fourth[indices[i]][indices[j]][k];
        indices[size] = k;
        if (Mask hit=heptagon(next,chosen | bit(k),size+1,indices)) return hit;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    std::ifstream input(argv[1]);
    for (auto& p : points) if (!(input>>p.x>>p.y)) return 3;
    std::string extra;
    if (input>>extra) return 4;
    std::set<Mask> charts;
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        Mask left=0;
        for (int k=0; k<n; ++k) if (k!=i && k!=j && sign(i,j,k)>0) left |= bit(k);
        for (int si=0; si<2; ++si) for (int sj=0; sj<2; ++sj) {
            Mask s = left | (si ? bit(i) : 0) | (sj ? bit(j) : 0);
            charts.insert(std::min(s,full^s));
        }
    }
    if (charts.size()!=1+n*(n-1)/2) throw std::runtime_error("incomplete chart atlas");
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
        for (int k=j+1; k<n; ++k) for (int l=k+1; l<n; ++l)
            if (sign(i,j,k)*sign(i,j,l)*sign(i,k,l)*sign(j,k,l)>0) original[i][j][k]|=bit(l);
    for (Mask mask : charts) {
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) for (int k=j+1; k<n; ++k) {
            const Mask triple = bit(i)|bit(j)|bit(k);
            const bool negate = __builtin_parity(triple & mask);
            allowed_fourth[i][j][k] = original[i][j][k] ^ mask ^ (negate ? full : 0);
        }
        std::array<int,7> indices{};
        std::cout << mask << ' ' << heptagon(full,0,0,indices) << '\n';
    }
}
