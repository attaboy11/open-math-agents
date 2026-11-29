// Lift a single corner vector through higher levels without constructing or
// normalizing their gate matrices. The base is an exact lower-layer quotient.
#define HANOI_QUOTIENT_LIBRARY
#include "compressed.cpp"
#include <filesystem>
#include <fstream>

struct Lift {
  unsigned base;
  const std::array<Matrix, 4> &mat;
  std::uint64_t calls = 0;
  V action(unsigned n, unsigned r, const V &input) {
    if (n == base) {
      ++calls;
      const auto &a = mat[r];
      V start(a.rows, infinity), finish(a.cols, infinity), result(input.size());
      for (unsigned u = 0; u < input.size(); ++u) {
        auto &v = start[a.r.id[u]];
        v = std::min(v, input[u] + a.r.offset[u]);
      }
      for (unsigned i = 0; i < a.rows; ++i) {
        const int *row = &a.data[i * a.cols];
        int s = start[i];
        for (unsigned j = 0; j < a.cols; ++j)
          finish[j] = std::min(finish[j], s + row[j]);
      }
      for (unsigned v = 0; v < result.size(); ++v)
        result[v] = finish[a.c.id[v]] + a.c.offset[v];
      return result;
    }
    unsigned q = 1u << (n - 1);
    V result(2 * q, infinity);
    for (unsigned i = 0; i < 2; ++i) {
      V half(input.begin() + i * q, input.begin() + (i + 1) * q);
      std::array<unsigned, 2> need = {(r + 4 - i) % 4, (r + 5 - i) % 4};
      const unsigned last = std::max(need[0], need[1]);
      V walk;
      for (unsigned d = 0; d <= last; ++d) {
        if (d == 1)
          walk = action(n - 1, 2 + i, half);
        if (d > 1)
          walk = action(n - 1, 1, walk);
        for (unsigned j = 0; j < 2; ++j)
          if (need[j] == d) {
            V block =
                d == 0 ? action(n - 1, r, half) : action(n - 1, 3 - j, walk);
            for (unsigned v = 0; v < q; ++v)
              result[j * q + v] =
                  std::min(result[j * q + v], int(d) + block[v]);
          }
      }
    }
    return result;
  }
};
std::pair<std::uint64_t, int> opt_and_count(const V &x, const V &final) {
  int best = infinity, count = 0;
  for (unsigned w = 0; w < x.size(); ++w) {
    int v = x[w] + final[x.size() - 1 - w];
    if (v < best) {
      best = v;
      count = 0;
    }
    if (v == best)
      ++count;
  }
  return {best, count};
}
void save(const V &x, const std::string &file) {
  std::ofstream out(file, std::ios::binary);
  for (unsigned v : x) {
    const char b[4] = {char(v), char(v >> 8), char(v >> 16), char(v >> 24)};
    out.write(b, 4);
  }
  if (!out)
    throw std::runtime_error("failed to write gate vector");
}

void read_checkpoint(std::array<Matrix, 4> &a, unsigned n,
                     const std::string &file) {
  std::ifstream in(file, std::ios::binary);
  auto take = [&](auto &v) {
    in.read(reinterpret_cast<char *>(&v), sizeof(v));
    if (!in)
      throw std::runtime_error("truncated checkpoint");
  };
  char magic[4];
  in.read(magic, 4);
  unsigned saved;
  take(saved);
  if (std::string(magic, 4) != "CGQ1" || saved != n)
    throw std::runtime_error("checkpoint version or size differs");
  const std::uint64_t words = 1u << n;
  auto vector = [&](V &v, std::uint64_t expected) {
    std::uint64_t len;
    take(len);
    if (len != expected)
      throw std::runtime_error("invalid array length");
    v.resize(len);
    in.read(reinterpret_cast<char *>(v.data()), len * sizeof(int));
    if (!in)
      throw std::runtime_error("truncated checkpoint array");
  };
  for (unsigned r = 1; r < 4; r++) {
    auto &m = a[r];
    take(m.rows);
    take(m.cols);
    if (!m.rows || !m.cols || m.rows > words || m.cols > words)
      throw std::runtime_error("invalid matrix dimensions");
    vector(m.r.id, words);
    vector(m.r.offset, words);
    vector(m.c.id, words);
    vector(m.c.offset, words);
    vector(m.data, std::uint64_t(m.rows) * m.cols);
    for (int id : m.r.id)
      if (id < 0 || unsigned(id) >= m.rows)
        throw std::runtime_error("invalid row class");
    for (int id : m.c.id)
      if (id < 0 || unsigned(id) >= m.cols)
        throw std::runtime_error("invalid column class");
  }
  if (in.peek() != std::char_traits<char>::eof())
    throw std::runtime_error("trailing checkpoint data");
}

int main(int argc, char **argv) {
  if (argc != 4 && argc != 5)
    return 1;
  unsigned base = std::stoul(argv[1]), final = std::stoul(argv[2]);
  if (base < 1 || final < base || final > 24)
    throw std::invalid_argument("require 1<=base<=final<=24");
  std::filesystem::path output(argv[3]);
  std::filesystem::create_directories(output);
  std::array<Matrix, 4> a;
  a.fill(Matrix{{{0}, {0}}, {{0}, {0}}, 1, 1, {0}});
  if (argc == 5)
    read_checkpoint(a, base, argv[4]);
  else
    for (unsigned n = 1; n <= base; ++n) {
      std::array<Blocks, 4> blocks;
      for (unsigned i = 0; i < 2; i++)
        for (unsigned j = 0; j < 2; j++) {
          for (unsigned r = 1; r < 4; ++r) {
            unsigned d = (r + 4 + j - i) % 4;
            Matrix b;
            if (d == 0)
              b = a[r];
            else {
              b = a[2 + i];
              for (unsigned z = 1; z < d; ++z)
                b = product(b, a[1]);
              b = product(b, a[3 - j]);
            }
            for (auto &v : b.r.offset)
              v += d;
            blocks[r][i][j] = std::move(b);
          }
        }
      for (unsigned r = 1; r < 4; ++r)
        a[r] = join_blocks(blocks[r]);
    }
  Lift solver{base, a};
  V x(1u << base);
  for (unsigned u = 0; u < x.size(); ++u)
    x[u] = a[2](0, u);
  for (unsigned n = base;; ++n) {
    auto start = std::chrono::steady_clock::now();
    auto y = solver.action(n, 1, x);
    auto z = solver.action(n, 1, y);
    save(x, (output / ("lift-" + std::to_string(n) + ".u32le")).string());
    auto [adj, ways] = opt_and_count(x, x);
    auto [opp, opways] = opt_and_count(y, x);
    auto [rev, revways] = opt_and_count(z, x);
    std::uint64_t sum = 0;
    for (int v : x)
      sum += v;
    std::cout << "m=" << n << " sum=" << sum << " A1=" << adj + 1
              << " A2=" << opp + 2 << " A3=" << rev + 3
              << " adjacent_minimizers=" << ways
              << " base_actions=" << solver.calls << " seconds="
              << std::chrono::duration<double>(
                     std::chrono::steady_clock::now() - start)
                     .count()
              << std::endl;
    if (n == final)
      break;
    V lower = solver.action(n, 3, y), upper = solver.action(n, 2, z);
    for (auto &v : lower)
      v += 2;
    for (auto &v : upper)
      v += 3;
    lower.insert(lower.end(), upper.begin(), upper.end());
    x.swap(lower);
  }
}
