#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using State = std::uint32_t;
using D = std::uint32_t;
constexpr D inf = ~D(0);
State lanes(unsigned n) { return ((State(1) << (2 * n)) - 1) / 3; }

template <bool reverse, class F> void moves(State s, State mask, F f) {
  State lo = s & mask, hi = (s >> 1) & mask;
  std::array<State, 4> all = {mask & ~(lo | hi), lo & ~hi, hi & ~lo, lo & hi};
  for (auto &p : all)
    p &= -p;
  for (unsigned p = 0; p < 4; ++p) {
    unsigned q = (p + (reverse ? 3 : 1)) % 4;
    if (all[p] && (!all[q] || all[p] < all[q]))
      f(p, s ^ ((p ^ q) * all[p]));
  }
}

template <bool reverse>
std::vector<unsigned short> bfs(unsigned n, State start) {
  State size = State(1) << (2 * n);
  std::vector<unsigned short> d(size, 65535);
  std::vector<State> stack(size);
  stack[0] = start;
  d[start] = 0;
  State tail = 1, mask = lanes(n);
  for (State i = 0; i < tail; ++i) {
    State s = stack[i];
    moves<reverse>(s, mask, [&](unsigned, State u) {
      if (d[u] == 65535) {
        if (d[s] == 65534)
          throw std::overflow_error("BFS exceeds 16-bit storage");
        d[u] = d[s] + 1;
        stack[tail++] = u;
      }
    });
  }
  return d;
}

using Matrix = std::vector<unsigned short>;
Matrix minplus(const Matrix &a, const Matrix &b, unsigned n) {
  Matrix c(std::size_t(n) * n, 65535);
  for (unsigned i = 0; i < n; ++i)
    for (unsigned k = 0; k < n; ++k) {
      const unsigned short left = a[i * n + k];
      auto *row = &c[i * n];
      const unsigned short *right = &b[k * n];
      for (unsigned j = 0; j < n; ++j) {
        unsigned cost = unsigned(left) + right[j];
        if (cost < row[j])
          row[j] = cost;
      }
    }
  return c;
}

// mat[r](u,v) is the distance from G_0(u) to G_r(v), where
// G_p(word) puts each disk on p+2 or p+3 according to its bit.
std::array<Matrix, 4> gate_matrices(unsigned m) {
  std::array<Matrix, 4> mat;
  for (auto &a : mat)
    a = {0};
  for (unsigned disk = 0; disk < m; ++disk) {
    unsigned q = 1u << disk;
    std::array<Matrix, 4> next;
    for (auto &a : next)
      a.resize(4 * std::size_t(q) * q);
    for (unsigned i = 0; i < 2; ++i) {
      Matrix left = mat[2 + i];
      for (unsigned d = 0; d < 4; ++d) {
        for (unsigned j = 0; j < 2; ++j) {
          unsigned r = (d + 4 + i - j) % 4;
          Matrix block = d == 0 ? mat[r] : minplus(left, mat[3 - j], q);
          for (unsigned u = 0; u < q; ++u)
            for (unsigned v = 0; v < q; ++v) {
              unsigned cost = unsigned(block[u * q + v]) + d;
              if (cost >= 65535)
                throw std::overflow_error(
                    "small-disk distance exceeds 16-bit storage");
              next[r][(i * q + u) * (2 * q) + j * q + v] = cost;
            }
        }
        if (d == 1 || d == 2)
          left = minplus(left, mat[1], q);
      }
    }
    mat.swap(next);
  }
  return mat;
}

struct Gates {
  unsigned m, Q;
  std::vector<State> position;
  std::vector<unsigned short> metric;
  explicit Gates(unsigned disks)
      : m(disks), Q(1u << m), position(4 * Q), metric(4 * Q * Q) {
    for (unsigned p = 0; p < 4; ++p)
      for (unsigned w = 0; w < Q; ++w)
        for (unsigned i = 0; i < m; ++i)
          position[p * Q + w] |= ((p + 2 + ((w >> i) & 1)) % 4) << (2 * i);
    auto mat = gate_matrices(m);
    for (unsigned w = 0; w < Q; ++w)
      for (unsigned p = 0; p < 4; ++p)
        for (unsigned v = 0; v < Q; ++v)
          metric[(w * 4 + p) * Q + v] = mat[p][w * Q + v];
  }
  void validate() const {
    for (unsigned w = 0; w < Q; ++w) {
      auto d = bfs<false>(m, position[w]);
      for (unsigned p = 0; p < 4; ++p)
        for (unsigned v = 0; v < Q; ++v)
          if (metric[(w * 4 + p) * Q + v] != d[position[p * Q + v]])
            throw std::logic_error("gate metric differs from BFS");
    }
    std::cout << "BFS verified every one of " << metric.size()
              << " gate distances at m=" << m << std::endl;
  }
};

// An indexed binary heap keeps exactly one copy of each frontier vertex.
// Distances can decrease before extraction; no heap storage depends on E.
struct IndexedHeap {
  std::vector<State> heap;
  std::vector<D> index, key;
  explicit IndexedHeap(std::size_t count)
      : index(count, inf), key(count, inf) {}
  void swap_nodes(unsigned i, unsigned j) {
    std::swap(heap[i], heap[j]);
    index[heap[i]] = i;
    index[heap[j]] = j;
  }
  void put(State v, D k) {
    if (k >= key[v])
      return;
    key[v] = k;
    if (index[v] == inf) {
      index[v] = heap.size();
      heap.push_back(v);
    }
    for (unsigned i = index[v]; i > 0;) {
      unsigned p = (i - 1) / 2;
      if (key[heap[p]] <= key[v])
        break;
      swap_nodes(p, i);
      i = p;
    }
  }
  State pop() {
    State v = heap[0];
    swap_nodes(0, heap.size() - 1);
    heap.pop_back();
    index[v] = inf;
    for (unsigned i = 0; 2 * i + 1 < heap.size();) {
      unsigned j = 2 * i + 1;
      if (j + 1 < heap.size() && key[heap[j + 1]] < key[heap[j]])
        ++j;
      if (key[heap[i]] <= key[heap[j]])
        break;
      swap_nodes(i, j);
      i = j;
    }
    return v;
  }
};

struct Result {
  D distance, expanded;
  std::uint64_t relaxations;
};
Result solve(unsigned n, std::uint64_t target, const Gates &g) {
  const unsigned m = g.m, Q = g.Q, b = n - m;
  State smallMask = (1u << (2 * m)) - 1, goalSmall = target & smallMask,
        goalBig = target >> (2 * m);
  auto dg = bfs<true>(m, goalSmall);
  if (!goalBig)
    return {dg[0], 0, 0};
  auto db = bfs<true>(b, goalBig);
  auto dc = bfs<false>(m, 0);
  State bigCount = 1u << (2 * b);
  std::size_t vertices = std::size_t(bigCount) * 4 * Q;
  if (vertices >= inf)
    throw std::invalid_argument("too many gate states for a 32-bit index");
  IndexedHeap frontier(vertices);
  std::vector<D> distance(vertices, inf);
  auto add = [&](State big, unsigned port, unsigned word, D d) {
    State key = (big * 4 + port) * Q + word;
    if (d >= distance[key])
      return;
    distance[key] = d;
    frontier.put(key, d + db[big] + dg[g.position[port * Q + word]]);
  };
  // At the first large move all larger disks start on peg 0; only its top disk
  // can move.
  for (unsigned w = 0; w < Q; ++w)
    add(1, 0, w, 1 + dc[g.position[w]]);
  D pops = 0;
  std::uint64_t edges = 0;
  while (!frontier.heap.empty()) {
    State key = frontier.pop(), big = key / (4 * Q);
    if (big == goalBig)
      return {frontier.key[key], pops, edges};
    unsigned port = (key / Q) % 4, word = key % Q;
    // Disks larger than the largest disagreement with the target may stay put.
    unsigned active = (std::bit_width(big ^ goalBig) + 1) / 2;
    moves<false>(big, lanes(active), [&](unsigned p, State next) {
      auto costs = &g.metric[(word * 4 + (p + 4 - port) % 4) * Q];
      for (unsigned w = 0; w < Q; ++w)
        add(next, p, w, distance[key] + 1 + costs[w]);
      edges += Q;
    });
    ++pops;
  }
  throw std::logic_error("unreachable corner query");
}

void all_gates(unsigned n, const Gates &g, bool print_rows) {
  const unsigned m = g.m, Q = g.Q, b = n - m;
  if (b == 0 || b > 13 || n > 20)
    throw std::invalid_argument("batch requires 1..13 large disks and n<=20");
  State bigCount = 1u << (2 * b);
  std::size_t vertices = std::size_t(bigCount) * 4 * Q;
  if (vertices >= inf)
    throw std::invalid_argument("too many gate states for a 32-bit index");
  IndexedHeap frontier(vertices);
  auto dc = bfs<false>(m, 0);
  for (unsigned w = 0; w < Q; ++w)
    frontier.put(4 * Q + w, 1 + dc[g.position[w]]);
  std::uint64_t pops = 0, edges = 0;
  while (!frontier.heap.empty()) {
    State key = frontier.pop(), big = key / (4 * Q);
    unsigned previousPort = (key / Q) % 4, word = key % Q;
    auto initial = frontier.key[key] + 1;
    moves<false>(big, lanes(b), [&](unsigned p, State next) {
      unsigned dest = (next * 4 + p) * Q;
      auto costs = &g.metric[(word * 4 + (p + 4 - previousPort) % 4) * Q];
      for (unsigned w = 0; w < Q; ++w)
        frontier.put(dest + w, initial + costs[w]);
      edges += Q;
    });
    ++pops;
  }
  const unsigned bigWords = 1u << b;
  std::vector<D> finals(bigWords * Q, inf);
  for (unsigned u = 0; u < bigWords; ++u) {
    State big = 0;
    for (unsigned i = 0; i < b; ++i)
      big |= (2 + ((u >> i) & 1)) << (2 * i);
    for (unsigned p = 0; p < 4; ++p)
      for (unsigned w = 0; w < Q; ++w) {
        auto d = frontier.key[(big * 4 + p) * Q + w];
        if (d == inf)
          continue;
        auto costs = &g.metric[(w * 4 + (4 - p) % 4) * Q];
        for (unsigned v = 0; v < Q; ++v)
          finals[u * Q + v] = std::min(finals[u * Q + v], d + costs[v]);
      }
  }
  std::uint64_t sum = 0;
  D best = inf;
  unsigned winners = 0, example = 0;
  for (unsigned i = 0; i < finals.size(); ++i) {
    if (finals[i] == inf)
      throw std::logic_error("missing two-peg word");
    if (print_rows)
      std::cout << "gate " << i << " " << finals[i] << "\n";
    sum += finals[i];
    D value = 1 + finals[i] + finals[i ^ (finals.size() - 1)];
    if (value < best) {
      best = value;
      winners = 0;
      example = i;
    }
    if (value == best)
      ++winners;
  }
  std::cout << "n=" << n << " m=" << m << " words=" << finals.size()
            << " distance_sum=" << sum << " adjacent_next=" << best
            << " minimizing_words=" << winners << " example=";
  for (unsigned i = 0; i < n; ++i)
    std::cout << (2 + ((example >> i) & 1));
  std::cout << " first_half=" << finals[example]
            << " second_half=" << finals[example ^ (finals.size() - 1)]
            << " popped=" << pops << " relaxations=" << edges << std::endl;
}

int main(int argc, char **argv) {
  if (argc < 2 || argc > 5)
    return 1;
  unsigned m = std::stoul(argv[1]);
  if (m > 10 || !m)
    return 1;
  using clock = std::chrono::steady_clock;
  auto start = clock::now();
  Gates g(m);
  std::cout
      << "gate table m=" << m << " entries=" << g.metric.size() << " ms="
      << std::chrono::duration<double, std::milli>(clock::now() - start).count()
      << std::endl;
  if (argc == 3) {
    if (std::string(argv[2]) != "--validate-matrix")
      return 1;
    g.validate();
    return 0;
  }
  if (argc >= 4) {
    if (std::string(argv[2]) != "--all-gates")
      return 1;
    bool rows = argc == 5 && std::string(argv[4]) == "--rows";
    if (argc == 5 && !rows)
      return 1;
    start = clock::now();
    all_gates(std::stoul(argv[3]), g, rows);
    std::cout << "batch ms="
              << std::chrono::duration<double, std::milli>(clock::now() - start)
                     .count()
              << std::endl;
    return 0;
  }
  std::string goal;
  while (std::cin >> goal) {
    unsigned n = goal.size();
    if (n < m || n - m > 13)
      throw std::invalid_argument("require m<=n and n-m<=13");
    std::uint64_t s = 0;
    for (unsigned i = 0; i < n; ++i) {
      if (goal[i] < '0' || goal[i] > '3')
        return 1;
      s |= std::uint64_t(goal[i] - '0') << (2 * i);
    }
    start = clock::now();
    auto d = solve(n, s, g);
    std::cout << goal << " distance=" << d.distance
              << " expanded=" << d.expanded << " relaxations=" << d.relaxations
              << " ms="
              << std::chrono::duration<double, std::milli>(clock::now() - start)
                     .count()
              << std::endl;
  }
}
