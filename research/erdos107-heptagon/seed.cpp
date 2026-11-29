// Count strictly convex seven-point subsets of the note #43892 coordinates.
// Input consists of the 33 integer heights, with point i at horizontal coordinate i.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

using Seven = std::array<int, 7>;
std::array<long long, 33> heights;
std::uint64_t subsets = 0;
std::uint64_t heptagons = 0;

long long turn(int a, int b, int c) {
    return (b - a) * (heights[c] - heights[a]) - (c - a) * (heights[b] - heights[a]);
}

// Andrew's monotone chain on the selected points, already ordered by x.
int count_chain(const Seven &indices, bool backwards) {
    Seven chain;
    int count = 0;
    for (int step = 0; step < 7; ++step) {
        int point = indices[backwards ? 6 - step : step];
        while (count >= 2 && turn(chain[count-2], chain[count-1], point) <= 0) --count;
        chain[count++] = point;
    }
    return count;
}

void visit(Seven &indices, int used, int next) {
    if (used == 7) {
        ++subsets;
        if (count_chain(indices, false) + count_chain(indices, true) - 2 == 7) {
            ++heptagons;
            std::cout << "heptagon";
            for (int point : indices) std::cout << ' ' << point;
            std::cout << '\n';
        }
        return;
    }
    for (int point = next; point <= 33 - (7 - used); ++point) {
        indices[used] = point;
        visit(indices, used + 1, point + 1);
    }
}

int main() {
    for (auto &y : heights) if (!(std::cin >> y)) return 1;
    for (int a = 0; a < 33; ++a)
        for (int b = a + 1; b < 33; ++b)
            for (int c = b + 1; c < 33; ++c)
                if (turn(a, b, c) == 0) return 2;
    Seven indices{};
    visit(indices, 0, 0);
    std::cout << "subsets " << subsets << " heptagons " << heptagons << '\n';
}
