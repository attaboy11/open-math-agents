// Scan the candidate pairs permitted by Support.lean and Parity.lean.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr std::uint32_t limit = 29886160;
    constexpr std::uint32_t stop = limit + 4;
    std::vector<std::uint32_t> sigma(stop + 1, 1);
    for (std::uint32_t divisor = 2; divisor <= stop; ++divisor) {
        for (std::uint32_t n = divisor; n <= stop; n += divisor) {
            sigma[n] += divisor;
        }
    }
    std::vector<bool> shape(stop + 1);
    for (std::uint32_t t = 1; t * t <= stop; ++t) {
        shape[t * t] = true;
        if (2 * t * t <= stop) shape[2 * t * t] = true;
    }
    std::array<std::uint32_t, 4> checked{};
    for (std::uint32_t n = 1; n <= limit; ++n) {
        for (std::uint32_t d = 1; d <= 4; ++d) {
            std::uint32_t k = n + d;
            bool has_shape = shape[n] || shape[k];
            bool possible = (d == 1 && (k % 2 == 0 || has_shape))
                         || (d == 2 && k % 2 == 0 && has_shape)
                         || (d == 3 && k % 6 == 0 && has_shape)
                         || (d == 4 && k % 30 == 0);
            if (!possible) continue;
            ++checked[d - 1];
            // T(k)-T(n) has size at most 4*stop+10 here.
            if (sigma[k] == sigma[n] + d * n + d * (d + 1) / 2) {
                std::cout << n << '\t' << k << '\n';
            }
        }
    }
    std::cerr << "Comparisons by gap";
    for (auto c : checked) std::cerr << ' ' << c;
    std::cerr << '\n';
}
