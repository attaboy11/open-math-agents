// Independent full directed BFS for all three destination pegs at each disk count.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <vector>

int main() {
    using Clock = std::chrono::steady_clock;
    constexpr uint16_t unseen = std::numeric_limits<uint16_t>::max();
    std::cout << "disks,states,directed_edges,peg1,peg2,peg3,seconds\n";
    for (unsigned n = 1; n <= 13; ++n) {
        const auto started = Clock::now();
        const uint32_t size = 1u << (2 * n);
        const uint32_t disk_mask = (size - 1) / 3;
        std::vector<uint16_t> distances(size, unseen);
        std::vector<uint32_t> queue;
        queue.reserve(size);
        queue.push_back(0);
        distances[0] = 0;
        uint64_t edges = 0;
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
                ++edges;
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
        std::chrono::duration<double> elapsed = Clock::now() - started;
        std::cout << n << ',' << size << ',' << edges;
        for (unsigned peg = 1; peg <= 3; ++peg)
            std::cout << ',' << distances[peg * disk_mask];
        std::cout << ',' << std::fixed << std::setprecision(4) << elapsed.count() << std::endl;
    }
}
