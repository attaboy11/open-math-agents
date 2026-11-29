// Check the first-largest-move formula for the adjacent cyclic Hanoi transfer.
// Base-four encoding follows Paul Zimmermann, OEIS A292764.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <string>
#include <iostream>
#include <limits>
#include <vector>

int main() {
    constexpr uint16_t unseen = std::numeric_limits<uint16_t>::max();
    std::cout << "small_disks,predicted_next_adjacent,minimizers,example_smallest_to_largest,first_half,second_half,direct_current_adjacent\n";
    uint32_t previous = 1;
    for (unsigned n = 1; n <= 12; ++n) {
        const uint32_t size = 1u << (2 * n);
        const uint32_t disk_mask = (size - 1) / 3;
        std::vector<uint16_t> distances(size, unseen);
        std::vector<uint32_t> queue;
        queue.reserve(size);
        queue.push_back(0);
        distances[0] = 0;
        for (size_t head = 0; head < queue.size(); ++head) {
            const uint32_t state = queue[head];
            // Separate the two base-four bits to find the smallest disk on each peg.
            const uint32_t lo = state & disk_mask;
            const uint32_t hi = (state >> 1) & disk_mask;
            const std::array<uint32_t, 4> locations = {
                ~(lo | hi) & disk_mask, lo & ~hi, hi & ~lo, lo & hi};
            std::array<unsigned, 4> tops;
            for (unsigned peg = 0; peg < 4; ++peg)
                tops[peg] = std::countr_zero(locations[peg]);
            for (unsigned from = 0; from < 4; ++from) {
                unsigned to = (from + 1) % 4;
                if (tops[from] >= tops[to]) continue;
                const uint32_t place = 1u << tops[from];
                const uint32_t after = from == 3 ? state - 3 * place : state + place;
                if (distances[after] == unseen) {
                    if (distances[state] == unseen - 1) return 2;
                    distances[after] = distances[state] + 1;
                    queue.push_back(after);
                }
            }
        }
        if (queue.size() != size) return 1;
        const uint32_t current_adjacent = distances[disk_mask];
        if (current_adjacent != previous) return 3;
        unsigned best = std::numeric_limits<unsigned>::max();
        unsigned count = 0, first = 0, second = 0;
        std::string example;
        for (unsigned partition = 0; partition < (1u << n); ++partition) {
            uint32_t state = 0;
            std::string gates;
            for (unsigned disk = 0; disk < n; ++disk) {
                unsigned peg = 2 + ((partition >> disk) & 1);
                state |= peg << (2 * disk);
                gates += static_cast<char>('0' + peg);
            }
            // Reflection p -> 1-p mod 4 interchanges pegs 2 and 3.
            uint32_t reflected = state ^ disk_mask;
            unsigned score = distances[state] + 1 + distances[reflected];
            if (score < best) {
                best = score;
                count = 0;
                first = distances[state];
                second = distances[reflected];
                example = gates;
            }
            if (score == best) ++count;
        }
        std::cout << n << ',' << best << ',' << count << ',' << example << ','
                  << first << ',' << second << ',' << current_adjacent << std::endl;
        previous = best;
    }
}
