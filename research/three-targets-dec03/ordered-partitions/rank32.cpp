// Solve and bound the residual of the (32,23) capped incidence network.
// Lower mask = the nine absent cuts in a composition of 32 into 23 positive
// parts. Fine mask = eight absent cuts. Indices are colexicographic.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <string>
#include <unordered_map>
#include <vector>

using I = __int128_t;
using U = uint32_t;
using std::vector;
static constexpr U BITS = 31, F = 8, K = 23, LOW = 20160075, HIGH = 7888725,
                   SCALE = 7257600;
static constexpr int64_t MU_N = 110523711088219292, MU_D = 110339065093984667;
static constexpr int64_t H = 1LL << 58, D = 1LL << 53;
U chooseN[33][12]{}, fact[12]{};
std::string dec(I x) {
  if (x < 0)
    return "-" + dec(-x);
  if (x < 10)
    return std::string(1, char('0' + x));
  return dec(x / 10) + char('0' + x % 10);
}
U nextmask(U m) {
  U u = m & -m;
  U v = m + u;
  return v + ((v ^ m) / u >> 2);
}
U getweight(U x) {
  U denom = 1;
  while (x) {
    x >>= __builtin_ctz(x);
    U l = __builtin_ctz(~x);
    denom *= fact[l + 1];
    x >>= l;
  }
  assert(SCALE % denom == 0);
  return SCALE / denom;
}

struct Net {
  vector<U> target, source, lo, hi, z;
  vector<double> b, ratio;
  // In each list a fine mask is paired with all supersets obtained by adding
  // one absent cut.
  Net()
      : target(HIGH * K), source(LOW * 9), lo(LOW), hi(HIGH), z(HIGH), b(LOW),
        ratio(HIGH) {
    fact[0] = 1;
    for (U i = 1; i < 12; ++i)
      fact[i] = fact[i - 1] * i;
    chooseN[0][0] = 1;
    for (U n = 1; n <= 32; ++n) {
      chooseN[n][0] = 1;
      for (U k = 1; k <= 11; ++k)
        chooseN[n][k] = chooseN[n - 1][k] + chooseN[n - 1][k - 1];
    }
    assert(chooseN[31][9] == LOW && chooseN[31][8] == HIGH);
    U m = (1 << 9) - 1;
    for (U t = 0; t < LOW; ++t, m = nextmask(m))
      lo[t] = getweight(m);
    vector<uint8_t> fill(LOW);
    m = (1 << 8) - 1;
    for (U s = 0; s < HIGH; ++s, m = nextmask(m)) {
      hi[s] = getweight(m);
      U p[F], zz = 0, ptr = 0, rank = 0;
      for (U j = 0; j < BITS; ++j)
        if (m >> j & 1)
          p[ptr++] = j;
      for (U u = 0; u < F; ++u)
        rank += chooseN[p[u]][u + 2];
      U f = 0, off = 0;
      for (U j = 0; j < BITS; ++j) {
        if (m >> j & 1) {
          rank += chooseN[j][f + 1] - chooseN[j][f + 2];
          ++f;
          continue;
        }
        U t = rank + chooseN[j][f + 1];
        assert(t < LOW && fill[t] < 9);
        target[s * K + off++] = t;
        source[t * 9 + fill[t]++] = s;
        zz += lo[t];
      }
      z[s] = zz;
      ratio[s] = double(hi[s]) / zz;
    }
#pragma omp parallel for
    for (U t = 0; t < LOW; ++t) {
      assert(fill[t] == 9);
      double B = 0;
      for (U j = 0; j < 9; ++j)
        B += ratio[source[t * 9 + j]];
      b[t] = B;
    }
    std::cerr << "Graph built " << HIGH << " " << LOW << " " << target.size()
              << " incidences\n";
  }

  // Multiply by the coarse Schur complement; use its row and column incidence
  // lists.
  void apply(const vector<double> &p, vector<double> &out,
             vector<double> &temp) {
#pragma omp parallel for
    for (U t = 0; t < LOW; ++t)
      out[t] = lo[t] * p[t];
#pragma omp parallel for
    for (U s = 0; s < HIGH; ++s) {
      double sum = 0;
      for (U j = 0; j < K; ++j)
        sum += out[target[s * K + j]];
      temp[s] = sum * ratio[s] / z[s];
    }
#pragma omp parallel for
    for (U t = 0; t < LOW; ++t) {
      double sum = 0;
      for (U j = 0; j < 9; ++j)
        sum += temp[source[t * 9 + j]];
      out[t] = lo[t] * (b[t] * p[t] - sum);
    }
  }

  // Floating point only proposes voltages. Every accepted candidate is checked
  // below.
  vector<double> solve() {
    vector<double> x(LOW), r(LOW), p(LOW), Ap(LOW), temp(HIGH);
    double mu = double(MU_N) / MU_D;
    long double balance = 0, mass = 0;
#pragma omp parallel for reduction(+ : balance, mass)
    for (U t = 0; t < LOW; ++t) {
      r[t] = lo[t] * (b[t] - std::min(1., mu * b[t]));
      balance += r[t];
      mass += lo[t] * b[t];
    }
    long double old = 0;
#pragma omp parallel for reduction(+ : old)
    for (U t = 0; t < LOW; ++t) {
      double diag = lo[t] * b[t];
      r[t] -= double(balance / mass) * diag;
      p[t] = r[t] / diag;
      old += r[t] * p[t];
    }
    for (int it = 0; it < 70; ++it) {
      apply(p, Ap, temp);
      long double den = 0;
#pragma omp parallel for reduction(+ : den)
      for (U t = 0; t < LOW; ++t)
        den += p[t] * Ap[t];
      if (den <= 0)
        break;
      double step = double(old / den);
      long double now = 0;
#pragma omp parallel for reduction(+ : now)
      for (U t = 0; t < LOW; ++t) {
        x[t] += step * p[t];
        r[t] -= step * Ap[t];
        now += r[t] * r[t] / (lo[t] * b[t]);
      }
      if (it % 4 == 0)
        std::cerr << "it " << it << " energy " << std::setprecision(9)
                  << double(now) << "\n";
      if (now < 1e-22L)
        break;
      double beta = double(now / old);
#pragma omp parallel for
      for (U t = 0; t < LOW; ++t)
        p[t] = r[t] / (lo[t] * b[t]) + beta * p[t];
      old = now;
    }
    return x;
  }
};

struct KeyHash {
  size_t operator()(const std::array<U, 10> &a) const {
    size_t v = 1469598103934665603ULL;
    for (U t : a)
      v = (v ^ t) * 1099511628211ULL;
    return v;
  }
};

// Exact outward integer bounds use H for conductance ratios, D for coarse
// potentials.
void verify(const Net &g, const vector<int64_t> &q, const std::string &stem) {
  for (int64_t v : q)
    assert(-4 * D <= v && v <= 4 * D);
  vector<int64_t> means(HIGH), a(HIGH);
  vector<U> code(HIGH);
  std::unordered_map<uint64_t, U> decode;
  for (U s = 0; s < HIGH; ++s) {
    U v = g.hi[s], z = g.z[s], u = std::gcd(v, z);
    uint64_t key = (uint64_t(v / u) << 32) | (z / u);
    auto hit = decode.emplace(key, decode.size());
    code[s] = hit.first->second;
    I sum = 0;
    for (U j = 0; j < K; ++j) {
      U t = g.target[s * K + j];
      sum += I(g.lo[t]) * q[t];
    }
    means[s] = sum / g.z[s];
    if (sum < 0 && sum % g.z[s] != 0)
      --means[s];
    a[s] = I(H) * v / z;
  }
  I pos = 0, edge_min = I(1) << 100;
  int64_t min_factor = std::numeric_limits<int64_t>::max();
  std::unordered_map<std::array<U, 10>, U, KeyHash> groups;
  for (U t = 0; t < LOW; ++t) {
    I upper_load = 0, B = 0;
    std::array<U, 10> key{};
    key[9] = g.lo[t];
    for (U j = 0; j < 9; ++j) {
      U s = g.source[t * 9 + j];
      key[j] = code[s];
      int64_t fac = D + means[s] - q[t];
      assert(fac > 0);
      min_factor = std::min(min_factor, fac);
      edge_min = std::min(edge_min, I(g.lo[t]) * a[s]);
      B += a[s];
      upper_load += I(a[s] + 1) * (fac + 1);
    }
    std::sort(key.begin(), key.begin() + 9);
    ++groups[key];
    // Every term in upper_load bounds its exact corrected contribution from
    // above. This separate floor bounds the required clipped demand from below.
    I demand_floor = std::min(I(H), I(MU_N) * B / MU_D) * D;
    I contribution;
    const bool overflow_product = __builtin_mul_overflow(
        I(g.lo[t]), std::max(I(0), upper_load - demand_floor), &contribution);
    const bool overflow_total = __builtin_add_overflow(pos, contribution, &pos);
    if (overflow_product || overflow_total)
      throw std::overflow_error("residual exceeds 128 bits");
  }
  std::ofstream dict(stem + ".ratios.tsv");
  vector<uint64_t> ratio_keys(decode.size());
  for (const auto &[key, index] : decode)
    ratio_keys[index] = key;
  for (U i = 0; i < ratio_keys.size(); i++)
    dict << i << " " << (ratio_keys[i] >> 32) << " " << U(ratio_keys[i])
         << "\n";
  std::ofstream tab(stem + ".groups.tsv");
  vector<std::array<U, 10>> group_keys;
  for (const auto &row : groups)
    group_keys.push_back(row.first);
  std::sort(group_keys.begin(), group_keys.end());
  for (const auto &key : group_keys) {
    tab << groups.at(key) << " " << key[9];
    for (U j = 0; j < 9; ++j)
      tab << " " << key[j];
    tab << "\n";
  }
  std::ofstream receipt(stem + ".residual.json");
  receipt << "{\"lower_vertices\":" << LOW << ",\"upper_vertices\":" << HIGH
          << ",\"incidences\":" << g.target.size() << ",\"H\":" << H
          << ",\"D\":" << D << ",\"ratios\":" << decode.size()
          << ",\"mass_classes\":" << groups.size()
          << ",\"coarse_scaled_positive_residual_upper\":\"" << dec(pos)
          << "\",\"scaled_min_conductance_lower\":\"" << dec(edge_min)
          << "\",\"scaled_min_factor_lower\":\"" << min_factor << "\"}\n";
  std::cerr << "exact edge estimate " << (long double)min_factor / D << " - "
            << (long double)pos / (long double)(D * edge_min) << "\n";
  assert(I(min_factor) * edge_min > pos);
}

int main(int argc, char **argv) {
  omp_set_num_threads(argc > 1 ? std::stoi(argv[1]) : 2);
  Net g;
  vector<int64_t> q(LOW);
  if (argc > 2 && std::string(argv[2]) == "load") {
    std::ifstream in(argv[3], std::ios::binary);
    in.read(reinterpret_cast<char *>(q.data()), LOW * 8);
    assert(in.gcount() == LOW * 8);
  } else {
    auto x = g.solve();
    for (U i = 0; i < LOW; ++i) {
      assert(std::abs(x[i]) < 4);
      q[i] = llround(x[i] * D);
    }
  }
  verify(g, q, "rank32");
}
