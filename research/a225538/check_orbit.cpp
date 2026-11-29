#include <algorithm>
#include <charconv>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

// Input and output contain the step index and the current integer on separate lines.
int main(int argc, char** argv) {
    if (argc != 4) return 2;
    unsigned long long first, last{};
    const std::string end_arg = argv[2];
    const auto parse = std::from_chars(end_arg.data(), end_arg.data()+end_arg.size(), last);
    if (parse.ec != std::errc{} || parse.ptr != end_arg.data()+end_arg.size()) return 2;
    std::ifstream in(argv[1]);
    std::string decimal;
    if (!(in >> first >> decimal) || first > last || decimal.empty() ||
        (decimal.size() > 1 && decimal.front() == '0') ||
        decimal.find_first_not_of("0123456789") != std::string::npos) return 2;
    std::vector<unsigned char> digits(decimal.size()), next;
    std::transform(decimal.rbegin(), decimal.rend(), digits.begin(), [](char c){return c-'0';});
    for (auto step = first; ; ++step) {
        bool pal = std::equal(digits.begin(), digits.begin()+digits.size()/2, digits.rbegin());
        if (pal || step == last) {
            std::ofstream out(argv[3]);
            out << step << '\n';
            for (auto i=digits.rbegin(); i!=digits.rend(); ++i) out << char('0'+*i);
            out << '\n';
            if (!out) return 2;
            std::cout << (pal ? "palindrome" : "no palindrome in interval") << " inclusive "
                      << first << " " << step << " digits " << digits.size() << "\n";
            return pal ? 1 : 0;
        }
        size_t i=0;
        while (i<digits.size() && digits[i]==9) digits[i++]=0;
        if (i==digits.size()) digits.push_back(1); else ++digits[i];
        const size_t size=digits.size();
        next.resize(size);
        unsigned carry=0;
        for (size_t j=0; j<size; ++j) {
            unsigned sum=digits[j]+digits[size-1-j]+carry;
            carry=sum>=10;
            next[j]=sum-10*carry;
        }
        if (carry) next.push_back(1);
        digits.swap(next);
    }
}
