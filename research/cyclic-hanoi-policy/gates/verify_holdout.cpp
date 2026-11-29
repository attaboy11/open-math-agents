// Independently replay the two path lengths of every thirteen-disk gate.
// Compile with c++ -O3 -std=c++17 verify_holdout.cpp -o verify-holdout,
// then pass gate-costs.csv to the program. Distances use breadth-first layers.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    constexpr unsigned n = 13;
    constexpr uint32_t count = 1u << (2*n);
    constexpr uint16_t missing = std::numeric_limits<uint16_t>::max();
    std::vector<uint16_t> distance(count, missing);
    std::vector<uint32_t> layer{0}, next;
    distance[0] = 0;
    uint32_t visited = 1;
    for (unsigned depth = 0; !layer.empty(); ++depth) {
        if (depth + 1 >= missing) return 2;
        next.clear();
        for (uint32_t s : layer) {
            unsigned blocked = 0;
            for (unsigned d = 0; d < n && blocked != 15; ++d) {
                unsigned peg = (s >> (2*d)) & 3;
                unsigned adj = (peg+1) % 4;
                // Move disk d exactly if all smaller disks avoid its two pegs.
                if (!(blocked & ((1u << peg) | (1u << adj)))) {
                    uint32_t place = 1u << (2*d);
                    uint32_t end = s - peg * place + adj * place;
                    if (distance[end] == missing) {
                        distance[end] = static_cast<uint16_t>(depth + 1);
                        next.push_back(end);
                        ++visited;
                    }
                }
                blocked |= 1u << peg;
            }
        }
        next.swap(layer);
    }
    if (visited != count) return 3;

    std::ifstream file(argv[1]);
    if (!file) return 4;
    std::string line, size, word, forward, backward;
    uint32_t checked = 0;
    while (std::getline(file, line)) {
        std::istringstream row(line);
        std::getline(row, size, ',');
        if (size != "13") continue;
        std::getline(row, word, ',');
        std::getline(row, forward, ',');
        std::getline(row, backward);
        if (word.size()!=n) return 5;
        uint32_t a = 0, b = 0;
        for (unsigned d = n; d-- > 0;) {
            if (word[d] != '2' && word[d] != '3') return 5;
            unsigned p = word[d]-'0';
            a = 4*a + p;
            b = 4*b + (5-p);
        }
        if (distance[a] != std::stoul(forward) || distance[b] != std::stoul(backward))
            return 6;
        ++checked;
    }
    if (checked != (1u << n)) return 7;
    std::cout << "Replayed " << visited << " states and matched both lengths at "
              << checked << " thirteen-disk gates.\n";
}
