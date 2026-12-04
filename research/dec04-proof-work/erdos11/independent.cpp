// Independent check using Euler's totient modulo p*p and monotone intervals.
// Build with c++ -O2 -std=c++17 independent.cpp -o check. The rows on stdout
// can be hashed; the bounds and the number of intervals go to stderr.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

using U = std::uint64_t;

U power_of_two(U exponent, U modulus) {
    U answer = 1, base = 2;
    while (exponent) {
        if (exponent & 1) answer = static_cast<__uint128_t>(answer) * base % modulus;
        base = static_cast<__uint128_t>(base) * base % modulus;
        exponent >>= 1;
    }
    return answer;
}

int main() {
    constexpr unsigned cutoff = 16777216;
    constexpr U scale = 1000000000000000ULL;
    std::vector<bool> prime(cutoff + 1, true);
    prime[0] = prime[1] = false;
    for (unsigned q = 2; U(q)*q <= cutoff; ++q)
        if (prime[q])
            for (unsigned n = q*q; n <= cutoff; n += q) prime[n] = false;
    std::vector<unsigned> primes;
    for (unsigned q = 2; q <= cutoff; ++q) if (prime[q]) primes.push_back(q);
    std::vector<std::pair<U,U>> small;
    U total = 0;
    for (U p : primes) {
        if (p == 2) continue;
        U square = p*p, exponent = p*(p-1), residual = p-1;
        auto divide_order = [&](U q) {
            while (exponent % q == 0 && power_of_two(exponent/q, square) == 1)
                exponent /= q;
        };
        divide_order(p);
        for (U q : primes) {
            if (q*q > residual) break;
            if (residual % q == 0) {
                divide_order(q);
                while (residual % q == 0) residual /= q;
            }
        }
        if (residual > 1) divide_order(residual);
        assert(power_of_two(exponent, square) == 1);
        total += (scale + exponent - 1)/exponent;
        std::printf("%llu %llu\n", (unsigned long long)p, (unsigned long long)exponent);
        if (p < 1500) small.emplace_back(square, exponent);
    }
    assert(3 * total <= (963 * scale - scale)/1000);
    // All summands and the support increase with L. Check B(hi) at the
    // right endpoint against 321*lo/1000 at the left.
    unsigned intervals = 0;
    constexpr U end = 1500*1500 - 1;
    for (U lo = 8; lo <= end;) {
        U hi = std::min(end, lo + lo/1000);
        U budget = 0;
        for (auto [square, r] : small) {
            if (square > hi) break;
            budget += (hi+r-1)/r;
        }
        if (1000*budget <= 321*lo) lo = hi+1;
        else {
            budget = 0;
            for (auto [square, r] : small)
                if (square <= lo) budget += (lo+r-1)/r;
            assert(1000*budget <= 321*lo);
            ++lo;
        }
        ++intervals;
    }
    std::fprintf(stderr, "odd primes %zu, upward-rounded sum %llu / %llu, checked intervals %u\n",
        primes.size()-1, (unsigned long long)total, (unsigned long long)scale, intervals);
}
