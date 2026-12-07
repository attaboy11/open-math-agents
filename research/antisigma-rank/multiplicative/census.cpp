#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

// Independently enumerate all possible mates using the Lean bound k <= 2*n.
struct Entry {
    std::uint64_t value;
    std::uint32_t n;
    bool operator<(const Entry &rhs) const {
        if (value != rhs.value) return value < rhs.value;
        return n < rhs.n;
    }
};

int main() {
    constexpr std::uint32_t limit = 29886160;
    constexpr std::uint32_t end = 2 * limit;
    std::vector<std::uint32_t> sigma(end + 1);
    std::vector<std::uint32_t> primes;
    sigma[1] = 1;
    for (std::uint32_t i = 2; i <= end; ++i) {
        if (sigma[i] == 0) {
            primes.push_back(i);
            sigma[i] = i + 1;
        }
        for (const auto p : primes) {
            const auto n = std::uint64_t(i) * p;
            if (n > end) break;
            const bool repeat = i % p == 0;
            auto value = std::uint64_t(p + 1) * sigma[i];
            if (repeat) value -= std::uint64_t(p) * sigma[i / p];
            if (sigma[n] || value > std::numeric_limits<std::uint32_t>::max()) {
                throw std::logic_error("invalid multiplicative-sieve entry");
            }
            sigma[n] = static_cast<std::uint32_t>(value);
            if (repeat) break;
        }
    }

    std::vector<Entry> entries;
    entries.reserve(end);
    for (std::uint32_t n = 1; n <= end; ++n) {
        const auto triangle = std::uint64_t(n) * (n + 1) / 2;
        if (sigma[n] == 0 || triangle < sigma[n]) throw std::logic_error("invalid divisor sum");
        entries.push_back({triangle - sigma[n], n});
    }
    std::sort(entries.begin(), entries.end());
    for (std::size_t i = 0; i < entries.size();) {
        std::size_t j = i + 1;
        while (j < entries.size() && entries[i].value == entries[j].value) ++j;
        if (j > i + 1 && entries[i].n <= limit) {
            std::cout << entries[i].value;
            for (auto k = i; k < j; ++k) std::cout << ' ' << entries[k].n;
            std::cout << '\n';
        }
        i = j;
    }
    std::cerr << "Examined all positive indices through " << end
              << " for collisions involving any index through " << limit << ".\n";
}
