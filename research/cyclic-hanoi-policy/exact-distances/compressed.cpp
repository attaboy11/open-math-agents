#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

// Exact min-plus arithmetic on row/column classes modulo additive constants.
using V = std::vector<int>;
constexpr int infinity = 1000000000;
struct Index {
  V id, offset;
};
struct Matrix {
  Index r, c;
  unsigned rows = 0, cols = 0;
  V data;
  int operator()(unsigned i, unsigned j) const {
    return r.offset[i] + c.offset[j] + data[r.id[i] * cols + c.id[j]];
  }
};

// This bound leaves enough headroom for every sum of offsets and core costs
// used in a product or a two-by-two join. Stop explicitly beyond the range.
void check_range(const Matrix &m) {
  const int bound = infinity / 16;
  auto within = [&](const V &v) {
    for (int value : v)
      if (value < -bound || value > bound)
        throw std::overflow_error(
            "gate distances exceed supported integer range");
  };
  within(m.r.offset);
  within(m.c.offset);
  within(m.data);
}

std::vector<int> distinct(const V &a, unsigned R, unsigned C, V &reps) {
  std::unordered_map<std::uint64_t, V> buckets;
  V id(R);
  for (unsigned i = 0; i < R; i++) {
    std::uint64_t h = 1469598103934665603ULL;
    const auto *v = &a[std::size_t(i) * C];
    for (unsigned j = 0; j < C; j++)
      h = (h ^ std::uint32_t(v[j])) * 1099511628211ULL;
    auto &candidates = buckets[h];
    bool equal = false;
    for (auto number : candidates) {
      auto *other = &a[std::size_t(reps[number]) * C];
      if (std::equal(v, v + C, other)) {
        id[i] = number;
        equal = true;
        break;
      }
    }
    if (!equal) {
      id[i] = reps.size();
      candidates.push_back(id[i]);
      reps.push_back(i);
    }
  }
  return id;
}
void normalize(Matrix &x) {
  unsigned R = x.rows, C = x.cols;
  V ro(R), co(C);
  for (unsigned i = 0; i < R; i++)
    ro[i] = x.data[i * C];
  for (unsigned j = 0; j < C; j++)
    co[j] = x.data[j] - x.data[0];
  for (unsigned i = 0; i < R; i++)
    for (unsigned j = 0; j < C; j++)
      x.data[i * C + j] -= ro[i] + co[j];
  V rr, cc;
  V rid = distinct(x.data, R, C, rr);
  V trans(C * rr.size());
  for (unsigned j = 0; j < C; j++)
    for (unsigned z = 0; z < rr.size(); z++)
      trans[j * rr.size() + z] = x.data[rr[z] * C + j];
  V cid = distinct(trans, C, rr.size(), cc);
  V result(rr.size() * cc.size());
  for (unsigned i = 0; i < rr.size(); i++)
    for (unsigned j = 0; j < cc.size(); j++)
      result[i * cc.size() + j] = x.data[rr[i] * C + cc[j]];
  for (unsigned i = 0; i < x.r.id.size(); i++) {
    x.r.offset[i] += ro[x.r.id[i]];
    x.r.id[i] = rid[x.r.id[i]];
  }
  for (unsigned j = 0; j < x.c.id.size(); j++) {
    x.c.offset[j] += co[x.c.id[j]];
    x.c.id[j] = cid[x.c.id[j]];
  }
  x.rows = rr.size();
  x.cols = cc.size();
  x.data.swap(result);
  check_range(x);
}

Matrix product(const Matrix &a, const Matrix &b) {
  // At a fixed shared index k its row/column class connector has weight
  // a.column_offset[k]+b.row_offset[k]. Only the least such weight matters.
  const unsigned R = a.rows, C = b.cols, K = a.cols, L = b.rows,
                 N = a.c.id.size();
  V bridge(std::size_t(K) * L, infinity);
  for (unsigned k = 0; k < N; k++) {
    auto &w = bridge[a.c.id[k] * L + b.r.id[k]];
    w = std::min(w, a.c.offset[k] + b.r.offset[k]);
  }
  Matrix out{a.r, b.c, R, C, V(std::size_t(R) * C, infinity)};
  if (K <= L) {
    V middle(std::size_t(K) * C, infinity);
    for (unsigned k = 0; k < K; k++)
      for (unsigned l = 0; l < L; l++) {
        int x = bridge[k * L + l];
        if (x == infinity)
          continue;
        for (unsigned j = 0; j < C; j++)
          middle[k * C + j] =
              std::min(middle[k * C + j], x + b.data[l * C + j]);
      }
    for (unsigned i = 0; i < R; i++)
      for (unsigned k = 0; k < K; k++) {
        int x = a.data[i * K + k];
        for (unsigned j = 0; j < C; j++)
          out.data[i * C + j] =
              std::min(out.data[i * C + j], x + middle[k * C + j]);
      }
  } else {
    V middle(std::size_t(R) * L, infinity);
    for (unsigned i = 0; i < R; i++)
      for (unsigned k = 0; k < K; k++) {
        int x = a.data[i * K + k];
        for (unsigned l = 0; l < L; l++) {
          int edge = bridge[k * L + l];
          if (edge != infinity)
            middle[i * L + l] = std::min(middle[i * L + l], x + edge);
        }
      }
    for (unsigned i = 0; i < R; i++)
      for (unsigned l = 0; l < L; l++) {
        int x = middle[i * L + l];
        for (unsigned j = 0; j < C; j++)
          out.data[i * C + j] =
              std::min(out.data[i * C + j], x + b.data[l * C + j]);
      }
  }
  normalize(out);
  return out;
}

using Blocks = std::array<std::array<Matrix, 2>, 2>;
std::pair<Index, V> joined_index(const Blocks &blocks, bool row) {
  unsigned q = blocks[0][0].r.id.size();
  Index idx{V(2 * q), V(2 * q)};
  V reps;
  for (unsigned bit = 0; bit < 2; bit++) {
    const auto &a = row ? blocks[bit][0].r : blocks[0][bit].c;
    const auto &b = row ? blocks[bit][1].r : blocks[1][bit].c;
    std::map<std::tuple<int, int, int>, int> lookup;
    for (unsigned t = 0; t < q; t++) {
      auto signature =
          std::make_tuple(a.id[t], b.id[t], b.offset[t] - a.offset[t]);
      auto [it, fresh] = lookup.emplace(signature, reps.size());
      if (fresh)
        reps.push_back(bit * q + t);
      idx.id[bit * q + t] = it->second;
      idx.offset[bit * q + t] = a.offset[t];
    }
  }
  return {idx, reps};
}
Matrix join_blocks(const Blocks &blocks) {
  unsigned q = blocks[0][0].r.id.size();
  auto [r, rr] = joined_index(blocks, true);
  auto [c, cc] = joined_index(blocks, false);
  Matrix out{std::move(r), std::move(c), unsigned(rr.size()),
             unsigned(cc.size()), V(rr.size() * cc.size())};
  for (unsigned i = 0; i < rr.size(); i++)
    for (unsigned j = 0; j < cc.size(); j++) {
      unsigned u = rr[i], v = cc[j];
      out.data[i * cc.size() + j] = blocks[u / q][v / q](u % q, v % q) -
                                    out.r.offset[u] - out.c.offset[v];
    }
  normalize(out);
  return out;
}

void save_checkpoint(const std::array<Matrix, 4> &a, unsigned n,
                     const std::string &file) {
  static_assert(std::endian::native == std::endian::little &&
                sizeof(int) == 4 && sizeof(unsigned) == 4);
  std::ofstream out(file, std::ios::binary);
  out.write("CGQ1", 4);
  out.write(reinterpret_cast<const char *>(&n), 4);
  for (unsigned r = 1; r < 4; r++) {
    const auto &m = a[r];
    out.write(reinterpret_cast<const char *>(&m.rows), 4);
    out.write(reinterpret_cast<const char *>(&m.cols), 4);
    for (const auto *v :
         {&m.r.id, &m.r.offset, &m.c.id, &m.c.offset, &m.data}) {
      std::uint64_t size = v->size();
      out.write(reinterpret_cast<const char *>(&size), 8);
      out.write(reinterpret_cast<const char *>(v->data()), 4 * size);
    }
  }
  if (!out)
    throw std::runtime_error("could not write quotient checkpoint");
}

#ifndef HANOI_QUOTIENT_LIBRARY
int main(int argc, char **argv) {
  if (argc < 2 || argc % 2 != 0)
    return 1;
  std::string checkpoint, vectors;
  for (int i = 2; i < argc; i += 2) {
    std::string flag = argv[i];
    if (flag == "--save")
      checkpoint = argv[i + 1];
    else if (flag == "--vectors")
      vectors = argv[i + 1];
    else
      return 1;
  }
  if (!vectors.empty())
    std::filesystem::create_directories(vectors);
  unsigned goal = std::stoul(argv[1]);
  if (goal > 24 || goal == 0)
    return 1;
  // P_0 only appears in the construction of P_0 and is unnecessary here.
  std::array<Matrix, 4> a;
  const Matrix unit{{{0}, {0}}, {{0}, {0}}, 1, 1, {0}};
  a.fill(unit);
  using clock = std::chrono::steady_clock;
  for (unsigned n = 1; n <= goal; n++) {
    auto start = clock::now();
    std::array<Blocks, 4> blocks;
    for (unsigned i = 0; i < 2; i++) {
      Matrix left = a[2 + i];
      for (unsigned d = 0; d < 4; d++) {
        for (unsigned j = 0; j < 2; j++) {
          unsigned r = (d + 4 + i - j) % 4;
          if (r == 0)
            continue;
          Matrix b = d == 0 ? a[r] : product(left, a[3 - j]);
          for (auto &v : b.r.offset)
            v += d;
          blocks[r][i][j] = std::move(b);
        }
        if (d == 1 || d == 2)
          left = product(left, a[1]);
      }
    }
    for (unsigned r = 1; r < 4; r++)
      a[r] = join_blocks(blocks[r]);
    unsigned Q = 1u << n;
    int opt = infinity, winners = 0, example = 0;
    std::uint64_t sum = 0;
    for (unsigned w = 0; w < Q; w++) {
      int d = a[2](0, w);
      sum += d;
      int val = d + 1 + a[2](0, Q - 1 - w);
      if (val < opt) {
        opt = val;
        winners = 0;
        example = w;
      }
      if (val == opt)
        winners++;
    }
    if (!vectors.empty()) {
      auto file = std::filesystem::path(vectors) /
                  ("gate-base-" + std::to_string(n) + ".u32le");
      std::ofstream out(file, std::ios::binary);
      for (unsigned w = 0; w < Q; ++w) {
        unsigned d = a[2](0, w);
        char bytes[4] = {char(d), char(d >> 8), char(d >> 16), char(d >> 24)};
        out.write(bytes, 4);
      }
      if (!out)
        throw std::runtime_error("could not save a base gate vector");
    }
    std::cout << "n=" << n << " sum=" << sum << " adjacent_next=" << opt
              << " minimizers=" << winners << " example=" << example
              << " classes=" << a[1].rows << 'x' << a[1].cols << ','
              << a[2].rows << 'x' << a[2].cols << ',' << a[3].rows << 'x'
              << a[3].cols << " ms="
              << std::chrono::duration<double, std::milli>(clock::now() - start)
                     .count()
              << std::endl;
  }
  if (!checkpoint.empty())
    save_checkpoint(a, goal, checkpoint);
}

#endif
