#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
constexpr Word modulus = (Word{1} << 61) - 1;

Word multiply_mod(Word a, Word b) {
    return static_cast<Word>((static_cast<__uint128_t>(a) * b) % modulus);
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const auto bound = std::stoll(argv[1]);
    if (bound < 0 || bound > 30000) return 1;
    std::vector<Word> factorial(bound + 1, 1);
    for (int i = 1; i <= bound; ++i) factorial[i] = multiply_mod(factorial[i-1], i);

    std::vector<Word> keys;
    const Word pairs = (bound + 1) * (bound + 2) / 2;
    keys.reserve(pairs);
    for (int i = 0; i <= bound; ++i) {
        for (int j = i; j <= bound; ++j) {
            const Word residue = multiply_mod(factorial[i], factorial[j]);
            keys.push_back(2 * residue + (i != j));
        }
    }
    std::sort(keys.begin(), keys.end());
    std::vector<Word> hist(1, 0);
    Word ordered = 0;
    for (std::size_t start = 0; start < keys.size();) {
        const Word residue = keys[start] / 2;
        Word count = 0;
        do {
            count += 1 + (keys[start] & 1);
            ++start;
        } while (start < keys.size() && keys[start] / 2 == residue);
        if (count >= hist.size()) hist.resize(count + 1, 0);
        ++hist[count];
        ordered += count;
    }
    if (ordered != static_cast<Word>(bound+1) * (bound+1)) return 2;
    std::cout << "{\n  \"bound_inclusive\": " << bound
              << ",\n  \"modulus\": " << modulus
              << ",\n  \"unordered_pairs\": " << pairs
              << ",\n  \"ordered_pairs\": " << ordered
              << ",\n  \"max_residue_multiplicity\": " << hist.size()-1
              << ",\n  \"occupied_residues_by_multiplicity\": {";
    bool first = true;
    for (Word c = 1; c < hist.size(); ++c) {
        if (!hist[c]) continue;
        if (!first) std::cout << ", ";
        first = false;
        std::cout << "\"" << c << "\": " << hist[c];
    }
    std::cout << "}\n}\n";
}
