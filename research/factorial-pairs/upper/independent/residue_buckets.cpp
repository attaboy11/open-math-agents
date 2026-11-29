#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <unordered_map>
#include <vector>

// Hash all ordered pairs directly. The high byte merely partitions storage.
using Word = std::uint64_t;
constexpr Word modulus = std::numeric_limits<Word>::max() - 58;  // 2^64 - 59

Word multiply(Word left, Word right) {
    return static_cast<Word>((static_cast<__uint128_t>(left) * right) % modulus);
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int bound = std::atoi(argv[1]);
    if (bound < 0 || bound > 10000) return 2;
    std::vector<Word> factorials(bound + 1, 1);
    for (int n = 1; n <= bound; ++n) {
        factorials[n] = multiply(n, factorials[n - 1]);
    }
    std::array<std::vector<Word>, 256> bins;
    const Word expected = static_cast<Word>(bound + 1) * (bound + 1);
    for (auto& bin : bins) {
        bin.reserve(expected / bins.size() + 4 * (bound + 1));
    }
    for (Word a : factorials) {
        for (Word b : factorials) {
            const Word r = multiply(a, b);
            bins[r >> 56].push_back(r);
        }
    }

    std::map<unsigned, Word> histogram;
    for (auto& bin : bins) {
        std::unordered_map<Word, unsigned> occurrences;
        occurrences.reserve(bin.size());
        for (Word r : bin) ++occurrences[r];
        for (const auto& [r, n] : occurrences) ++histogram[n];
        std::vector<Word>().swap(bin);
    }
    Word total = 0;
    for (const auto& [multiplicity, residues] : histogram) {
        total += multiplicity * residues;
        std::cout << "multiplicity " << multiplicity << ": " << residues << " occupied residues\n";
    }
    if (total != expected) return 1;
    std::cout << "modulus " << modulus << "\nordered index pairs " << total
              << "\nmaximum residue multiplicity " << histogram.rbegin()->first << '\n';
}
