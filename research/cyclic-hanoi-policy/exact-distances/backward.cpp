#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Cost = std::int64_t;
using Values = std::vector<Cost>;
constexpr Cost infinity = Cost(1) << 50;

struct Port {
  unsigned rows, cols;
  std::vector<int> row_class, row_offset, col_class, col_offset, core;
};

class ReverseSolver {
  unsigned base;
  std::array<Port, 4> ports;
  std::uint64_t applications = 0;

  Values apply_base(unsigned r, const Values &terminal) {
    ++applications;
    const Port &p = ports[r];
    Values column_min(p.cols, infinity), rows(p.rows, infinity),
        result(terminal.size());
    for (unsigned v = 0; v < terminal.size(); ++v) {
      if (terminal[v] == infinity)
        continue;
      auto &x = column_min.at(p.col_class[v]);
      x = std::min(x, terminal[v] + p.col_offset[v]);
    }
    std::vector<unsigned> finite;
    for (unsigned t = 0; t < p.cols; ++t)
      if (column_min[t] != infinity)
        finite.push_back(t);
    for (unsigned z = 0; z < p.rows; ++z) {
      Cost best = infinity;
      const int *values = p.core.data() + std::size_t(z) * p.cols;
      if (finite.size() == p.cols) {
        for (unsigned t = 0; t < p.cols; ++t)
          best = std::min(best, column_min[t] + values[t]);
      } else {
        for (unsigned t : finite)
          best = std::min(best, column_min[t] + values[t]);
      }
      rows[z] = best;
    }
    for (unsigned u = 0; u < terminal.size(); ++u)
      result[u] = p.row_offset[u] + rows.at(p.row_class[u]);
    return result;
  }

public:
  ReverseSolver(unsigned n, const std::string &filename) : base(n) {
    std::ifstream f(filename, std::ios::binary);
    auto read = [&](auto &x) {
      f.read(reinterpret_cast<char *>(&x), sizeof(x));
      if (!f)
        throw std::runtime_error("truncated checkpoint");
    };
    std::array<char, 4> magic;
    read(magic);
    unsigned saved = 0;
    read(saved);
    if (saved != base || std::string(magic.data(), 4) != "CGQ1")
      throw std::runtime_error("checkpoint mismatch");
    auto array = [&](std::vector<int> &target, std::uint64_t expected) {
      std::uint64_t actual;
      read(actual);
      if (actual != expected)
        throw std::runtime_error("checkpoint dimension mismatch");
      target.resize(expected);
      f.read(reinterpret_cast<char *>(target.data()),
             target.size() * sizeof(int));
      if (!f)
        throw std::runtime_error("invalid checkpoint matrix");
    };
    for (unsigned r = 1; r <= 3; ++r) {
      auto &p = ports[r];
      read(p.rows);
      read(p.cols);
      if (p.rows == 0 || p.cols == 0 || p.rows > (1u << base) ||
          p.cols > (1u << base))
        throw std::runtime_error("invalid checkpoint dimensions");
      array(p.row_class, 1u << base);
      array(p.row_offset, 1u << base);
      array(p.col_class, 1u << base);
      array(p.col_offset, 1u << base);
      array(p.core, std::uint64_t(p.rows) * p.cols);
    }
    if (f.peek() != std::char_traits<char>::eof())
      throw std::runtime_error("unexpected trailing data");
  }

  Values backward(unsigned level, unsigned r, const Values &terminal) {
    if (level == base)
      return apply_base(r, terminal);
    unsigned half = 1u << (level - 1);
    Values result(2 * half, infinity);
    // The terminal vector is parted by its largest-disk location, not the
    // source.
    for (unsigned j = 0; j <= 1; ++j) {
      Values tail(terminal.begin() + j * half,
                  terminal.begin() + (j + 1) * half);
      if (std::all_of(tail.begin(), tail.end(),
                      [](Cost x) { return x == infinity; }))
        continue;
      Values walk;
      unsigned max_moves = std::max((r + j) % 4, (r + j + 3) % 4);
      for (unsigned d = 0; d <= max_moves; ++d) {
        if (d == 1)
          walk = backward(level - 1, 3 - j, tail);
        if (d >= 2)
          walk = backward(level - 1, 1, walk);
        // Lower-dimensional transfer starts at gate 2+i, after d=d(r,i,j)
        // crossings.
        unsigned i = (r + j + 4 - d) % 4;
        if (i > 1)
          continue;
        Values candidates = d == 0 ? backward(level - 1, r, tail)
                                   : backward(level - 1, 2 + i, walk);
        for (unsigned u = 0; u < half; ++u)
          result[i * half + u] =
              std::min(result[i * half + u], candidates[u] + d);
      }
    }
    return result;
  }
  std::uint64_t count() const { return applications; }
};

int main(int argc, char **argv) {
  if (argc != 5)
    return 1;
  unsigned base = std::stoul(argv[1]), n = std::stoul(argv[2]),
           which = std::stoul(argv[3]);
  if (base > n || n > 24 || (which > 3))
    throw std::invalid_argument("require base<=n<=24, port=0..3");
  ReverseSolver solver(base, argv[4]);
  Values delta(1u << n, infinity);
  delta[0] = 0;
  for (unsigned r = 1; r <= 3; ++r) {
    if (which && r != which)
      continue;
    auto start = std::chrono::steady_clock::now();
    auto x = solver.backward(n, r, delta);
    std::cout << "n=" << n << " clockwise=" << r << " exact_corner=" << x[0]
              << " base_actions=" << solver.count() << " seconds="
              << std::chrono::duration<double>(
                     std::chrono::steady_clock::now() - start)
                     .count()
              << std::endl;
    if (r == 3) {
      std::ofstream f("backward-gates-" + std::to_string(n) + ".u32le",
                      std::ios::binary);
      for (auto it = x.rbegin(); it != x.rend(); ++it) {
        if (*it < 0 || *it > Cost(4294967295ULL))
          throw std::logic_error("invalid distance");
        for (unsigned j = 0; j < 4; j++)
          f.put(static_cast<unsigned char>((*it >> (8 * j)) & 255));
      }
      if (!f)
        throw std::runtime_error("vector output failed");
    }
  }
}
