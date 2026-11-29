// Read convexity indicators for the increasing four-subsets of 33 labels.
// A set in general position is convex iff all of its four-subsets are convex.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int n = 33;
static bool convex4[n][n][n][n];
using Seven = std::array<int, 7>;
static std::uint64_t checked = 0;
static std::vector<Seven> convex7;
static void visit(Seven& q, int length, int first, bool convex) {
    for (int d = first; d <= n - (7-length); ++d) {
        q[length] = d;
        bool good = convex;
        for (int a = 0; a < length && good; ++a)
            for (int b = a+1; b < length && good; ++b)
                for (int c = b+1; c < length && good; ++c)
                    good = convex4[q[a]][q[b]][q[c]][d];
        if (length == 6) {
            ++checked;
            if (good) convex7.push_back(q);
        } else {
            visit(q, length+1, d+1, good);
        }
    }
}
int main() {
    for (int a=0; a<n; ++a) for (int b=a+1; b<n; ++b)
        for (int c=b+1; c<n; ++c) for (int d=c+1; d<n; ++d) {
            char v;
            if (!(std::cin>>v) || (v!='0' && v!='1')) return 2;
            convex4[a][b][c][d] = v=='1';
        }
    Seven q{};
    visit(q,0,0,true);
    std::cout << checked << ' ' << convex7.size() << '\n';
    for (const auto& w : convex7) {
        for (int i : w) std::cout << i << ' ';
        std::cout << '\n';
    }
}
