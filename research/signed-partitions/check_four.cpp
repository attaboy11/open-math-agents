#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

constexpr int parts = 9;
constexpr int last_degree = 103;

struct Search {
    using Coefficients = std::array<int, last_degree + 1>;
    std::array<Coefficients, parts + 1> signs{}, products{};
    std::array<int, parts + 1> ratios{};
    std::uint64_t nodes = 0;
    int longest = 0;

    Search(int free_mask, int geometric_mask) {
        int bit = 0;
        for (int k = 0; k <= parts; ++k) {
            signs[k][0] = products[k][0] = 1;
            if (k && !(free_mask >> (k - 1) & 1)) {
                ratios[k] = geometric_mask >> bit & 1 ? -1 : 1;
                ++bit;
            }
        }
    }

    void visit(int degree) {
        longest = std::max(longest, degree - 1);
        if (degree > last_degree) return;
        ++nodes;
        std::array<int, parts + 1> base{}, free_index{};
        int count = 0;
        for (int k = 1; k <= parts; ++k) {
            base[k] = base[k-1];
            for (int j = 1; k*j < degree; ++j) {
                base[k] += signs[k][j] * products[k-1][degree-k*j];
            }
            if (degree % k) continue;
            if (ratios[k] == 0) {
                free_index[count++] = k;
            } else {
                const int j = degree/k;
                signs[k][j] = j%2 ? ratios[k] : 1;
                base[k] += signs[k][j];
            }
        }
        for (unsigned pattern = 0; pattern < (1u << count); ++pattern) {
            const int result = base[parts]+2*std::popcount(pattern)-count;
            if (std::abs(result) > 1) continue;
            int j = 0;
            int sum = 0;
            for (int k = 1; k <= parts; ++k) {
                if (j < count && free_index[j] == k) {
                    const int sign = pattern >> j & 1 ? 1 : -1;
                    ++j;
                    signs[k][degree/k] = sign;
                    sum += sign;
                }
                products[k][degree] = base[k] + sum;
            }
            visit(degree+1);
        }
    }
};

int main() {
    int cases = 0;
    std::uint64_t nodes = 0;
    int best = 0;
    for (unsigned free_mask = 0; free_mask < (1u << parts); ++free_mask) {
        if (std::popcount(free_mask) != 4) continue;
        for (int geometric = 0; geometric < (1 << (parts - 4)); ++geometric) {
            Search search(free_mask, geometric);
            search.visit(1);
            ++cases;
            nodes += search.nodes;
            best = std::max(best, search.longest);
        }
    }
    std::cout << "families " << cases << "\nvisited " << nodes
              << "\nlongest " << best << "\n";
    return cases == 4032 && best == 102 ? 0 : 1;
}
