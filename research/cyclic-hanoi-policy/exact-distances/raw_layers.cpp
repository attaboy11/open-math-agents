#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using State = std::uint32_t;

struct LowTransitions {
  std::array<State, 4> delta{};
  unsigned count = 0;
  unsigned clear = 0;
};

State change(unsigned disk, unsigned from) {
  State place = State(1) << (2 * disk);
  return from == 3 ? State(0) - 3 * place : place;
}

State compact_word(State state, unsigned n) {
  State word = 0;
  for (unsigned i = 0; i < n; ++i)
    word |= ((state >> (2 * i)) & 1) << i;
  return word;
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  unsigned n = std::stoul(argv[1]);
  if (n == 0 || n > 16)
    throw std::invalid_argument("supported disk counts are 1 through 16");
  const unsigned low_disks = std::min(n, 8u);
  std::vector<LowTransitions> low(1u << (2 * low_disks));
  for (unsigned state = 0; state < low.size(); ++state) {
    std::array<unsigned, 4> top{n, n, n, n};
    for (unsigned i = 0; i < low_disks; ++i) {
      unsigned peg = (state >> (2 * i)) & 3;
      if (top[peg] == n)
        top[peg] = i;
    }
    for (unsigned p = 0; p < 4; ++p) {
      unsigned q = (p + 1) % 4;
      if (top[p] < top[q])
        low[state].delta[low[state].count++] = change(top[p], p);
      if (top[p] == n && top[q] == n)
        low[state].clear |= 1u << p;
    }
  }
  const std::uint64_t count = std::uint64_t(1) << (2 * n);
  const State low_bits = State((count - 1) / 3), high_bits = 2 * low_bits;
  std::vector<std::uint64_t> seen((count + 63) / 64);
  std::vector<State> now{0}, next;
  seen[0] = 1;
  const unsigned missing = ~0u;
  std::array<unsigned, 4> towers{0, missing, missing, missing};
  std::vector<State> gates(1u << n, missing);
  unsigned remaining = unsigned(gates.size()), distance = 0;
  std::uint64_t reached = 1;
  auto start = std::chrono::steady_clock::now();
  auto insert = [&](State v) {
    auto &word = seen[v >> 6];
    auto bit = std::uint64_t(1) << (v & 63);
    if (word & bit)
      return;
    word |= bit;
    next.push_back(v);
    if ((v & high_bits) == high_bits) {
      gates[compact_word(v, n)] = distance;
      --remaining;
    }
  };
  while (remaining || towers[1] == missing || towers[2] == missing ||
         towers[3] == missing) {
    if (now.empty())
      throw std::logic_error("unreachable configuration");
    ++distance;
    for (State state : now) {
      auto &t = low[state & (low.size() - 1)];
      for (unsigned i = 0; i < t.count; ++i)
        insert(state + t.delta[i]);
      for (unsigned open = t.clear; open; open &= open - 1) {
        unsigned p = __builtin_ctz(open), q = (p + 1) % 4;
        for (unsigned i = low_disks; i < n; ++i) {
          unsigned peg = (state >> (2 * i)) & 3;
          if (peg == p) {
            insert(state + change(i, p));
            break;
          }
          if (peg == q)
            break;
        }
      }
    }
    for (unsigned p = 1; p < 4; ++p) {
      State v = p * low_bits;
      if (towers[p] == missing && ((seen[v >> 6] >> (v & 63)) & 1))
        towers[p] = distance;
    }
    reached += next.size();
    next.swap(now);
    next.clear();
  }
  std::ofstream out(argv[2], std::ios::binary);
  for (State cost : gates) {
    for (unsigned j = 0; j < 4; ++j)
      out.put(static_cast<unsigned char>((cost >> (8 * j)) & 255));
  }
  if (!out)
    throw std::runtime_error("write failed");
  std::uint64_t sum = 0;
  State minval = missing, winners = 0;
  for (State i = 0; i < gates.size(); i++) {
    sum += gates[i];
    State value = 1 + gates[i] + gates[gates.size() - 1 - i];
    if (value < minval) {
      minval = value;
      winners = 0;
    }
    if (value == minval)
      ++winners;
  }
  std::cout << "n=" << n << " states_seen=" << reached << " layers=" << distance
            << " gate_sum=" << sum << " towers=" << towers[1] << ','
            << towers[2] << ',' << towers[3] << " next_adjacent=" << minval
            << " minimizing_gate_words=" << winners << " seconds="
            << std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                             start)
                   .count()
            << "\n";
}
