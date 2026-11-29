// Count the two incident edges at each vertex among all convex old hexagons.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

using Heights = std::array<long long, 32>;
int turns[32][32][32];
int counts[32][32][32];
int hexagons;
std::array<int, 6> chosen;

void collect(int last, int depth) {
    if (depth < 6) {
        for (int i = last + 1; i <= 32 - (6 - depth); ++i) {
            chosen[depth] = i;
            collect(i, depth + 1);
        }
        return;
    }
    std::array<int, 12> hull;
    int h = 0;
    for (int p : chosen) {
        while (h >= 2 && turns[hull[h-2]][hull[h-1]][p] < 0) --h;
        hull[h++] = p;
    }
    int lower = h;
    for (int k = 4; k >= 0; --k) {
        int p = chosen[k];
        while (h > lower && turns[hull[h-2]][hull[h-1]][p] < 0) --h;
        hull[h++] = p;
    }
    if (h != 7) return;
    ++hexagons;
    for (int i = 0; i < 6; ++i) {
        ++counts[hull[i]][hull[(i+5)%6]][hull[(i+1)%6]];
    }
}

int main() {
    Heights y;
    for (auto &v : y) if (!(std::cin >> v)) return 1;
    for (int a = 0; a < 32; ++a) for (int b = 0; b < 32; ++b)
        for (int c = 0; c < 32; ++c) if (a!=b && b!=c && a!=c) {
            long long v = (b-a)*(y[c]-y[a]) - (c-a)*(y[b]-y[a]);
            if (!v) return 2;
            turns[a][b][c] = v > 0 ? 1 : -1;
        }
    collect(-1, 0);
    std::cout << hexagons << '\n';
    for (int p = 0; p < 32; ++p) for (int a = 0; a < 32; ++a)
        for (int b = 0; b < 32; ++b) if (counts[p][a][b])
            std::cout << p << ' ' << a << ' ' << b << ' ' << counts[p][a][b] << '\n';
}
