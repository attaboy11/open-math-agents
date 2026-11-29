#include <gmpxx.h>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = unsigned long;
// Each division consumes at most 64 KiB of new bits, independently of the row.
constexpr Word chunk_bits = 524288;

class QuotientParity {
  const mpz_class divisor;
  mpz_class remainder, numerator, quotient;
  unsigned parity = 0;

  void divide() {
    mpz_tdiv_qr(quotient.get_mpz_t(), remainder.get_mpz_t(),
                numerator.get_mpz_t(), divisor.get_mpz_t());
    parity ^= mpz_popcount(quotient.get_mpz_t()) & 1;
  }

public:
  explicit QuotientParity(const mpz_class& odd_factorial) : divisor(odd_factorial) {}

  void append_constant_bits(bool one, Word bits) {
    while (bits > 0) {
      Word count = std::min(bits, chunk_bits);
      // rem*2^count plus the count-bit all-ones word is
      // (rem+1)*2^count-1. No large bit string is stored.
      numerator = remainder;
      if (one) ++numerator;
      numerator <<= count;
      if (one) --numerator;
      divide();
      bits -= count;
    }
  }

  void append_word(const mpz_class& value, Word bits) {
    numerator = (remainder << bits) + value;
    divide();
  }

  unsigned finish() const {
    if (remainder != 0) throw std::logic_error("inexact factorial division");
    return parity;
  }
};

std::vector<mpz_class> falling_factorial(unsigned k) {
  std::vector<mpz_class> coefficients{1};
  for (unsigned root = 0; root < k; ++root) {
    std::vector<mpz_class> next(coefficients.size() + 1);
    for (std::size_t i = 0; i < coefficients.size(); ++i) {
      next[i] -= root * coefficients[i];
      next[i + 1] += coefficients[i];
    }
    coefficients.swap(next);
  }
  return coefficients;
}

unsigned binomial_parity(Word a, unsigned k) {
  auto digits = falling_factorial(k);
  Word low_bits = 1;
  for (const auto& v : digits)
    low_bits = std::max(low_bits, 2 + mpz_sizeinbase(v.get_mpz_t(), 2));
  if (low_bits > a) throw std::invalid_argument("row exponent too small for this method");

  // Normalize the coefficients to base 2^a digits. A negative coefficient
  // borrows one from its successor and has only ones above its low bits.
  std::vector<bool> high_ones(digits.size());
  for (std::size_t i = 0; i < digits.size(); ++i) {
    if (digits[i] < 0) {
      --digits.at(i + 1);
      high_ones[i] = true;
      digits[i] += mpz_class(1) << low_bits;
    }
  }

  mpz_class odd_factorial;
  mpz_fac_ui(odd_factorial.get_mpz_t(), k);
  odd_factorial >>= mpz_scan1(odd_factorial.get_mpz_t(), 0);
  QuotientParity stream(odd_factorial);
  for (std::size_t i = digits.size(); i-- > 0;) {
    stream.append_constant_bits(high_ones[i], a - low_bits);
    stream.append_word(digits[i], low_bits);
  }
  return stream.finish();
}

void validate_small() {
  // The independent GMP entry point computes the actual binomial coefficient.
  // Sizes on both sides of a chunk boundary exercise the streaming loop too.
  unsigned checked = 0;
  for (Word a : {128ul, 511ul, 1021ul, chunk_bits + 9}) {
    for (unsigned k = 2; k <= 32; ++k) {
      mpz_class n = mpz_class(1) << a;
      mpz_class choose;
      mpz_bin_ui(choose.get_mpz_t(), n.get_mpz_t(), k);
      if (binomial_parity(a,k) != (mpz_popcount(choose.get_mpz_t()) & 1))
        throw std::logic_error("disagreement with mpz_bin_ui");
      ++checked;
    }
  }
  std::cout << checked << " comparisons with GMP mpz_bin_ui passed\n";
}
} // namespace

int main(int argc, char** argv) {
  if (argc == 3) {
    std::cout << binomial_parity(std::stoul(argv[1]), std::stoul(argv[2])) << std::endl;
    return 0;
  }
  validate_small();
  constexpr Word t = 7118, a = 340200*t + 295385;
  static_assert(t % 90 == 8 && a == 2421838985ul);
  for (unsigned k = 2; k <= 28; ++k) {
    unsigned parity = binomial_parity(a,k);
    std::cout << "t=" << t << " a=" << a << " k=" << k << " parity=" << parity << std::endl;
    if (parity != (k == 28 ? 0u : 1u)) throw std::logic_error("unexpected digit-sum parity");
  }
  return 0;
}
