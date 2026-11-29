#include <gmpxx.h>

#include <algorithm>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

// Independent low-to-high check of the first successful column. Work out each
// quotient word from its low bits using the inverse of the odd denominator.
class LowWordDivision {
  mpz_class divisor, carry;
  std::map<unsigned long, mpz_class> inverses;
  unsigned parity = 0;

public:
  explicit LowWordDivision(const mpz_class& d) : divisor(d) {}

  // signed_word=-1 encodes a full word of ones, and zero a word of zeros.
  void consume(const mpz_class& signed_word, unsigned long bits) {
    if (!bits) return;
    auto entry = inverses.find(bits);
    if (entry == inverses.end()) {
      mpz_class modulus = mpz_class(1) << bits;
      mpz_class inverse;
      if (!mpz_invert(inverse.get_mpz_t(), divisor.get_mpz_t(), modulus.get_mpz_t()))
        throw std::logic_error("denominator must be odd");
      entry = inverses.emplace(bits,inverse).first;
    }
    mpz_class quotient = (signed_word - carry) * entry->second;
    mpz_fdiv_r_2exp(quotient.get_mpz_t(), quotient.get_mpz_t(), bits);
    parity ^= mpz_popcount(quotient.get_mpz_t()) & 1;
    carry += divisor * quotient - signed_word;
    mpz_fdiv_q_2exp(carry.get_mpz_t(), carry.get_mpz_t(), bits);
    if (signed_word < 0) --carry;
  }

  unsigned finish() const {
    if (carry != 0) throw std::logic_error("nonzero final multiplication carry");
    return parity;
  }
};

unsigned reverse_parity(unsigned k, unsigned long a) {
  // Unsigned Stirling numbers of the first kind give the absolute values of
  // the coefficients of x*(x-1)*...*(x-k+1).
  std::vector<mpz_class> stirling(k+1);
  stirling[0]=1;
  mpz_class odd_factorial=1;
  for (unsigned j=1; j<=k; ++j) {
    for (unsigned i=j; i>0; --i) stirling[i] = stirling[i-1]+(j-1)*stirling[i];
    stirling[0]=0;
    unsigned odd=j;
    while (odd%2==0) odd/=2;
    odd_factorial*=odd;
  }

  LowWordDivision division(odd_factorial);
  int borrow=0;
  constexpr unsigned long low=128;
  if (a<low) throw std::invalid_argument("row exponent too small");
  for (unsigned i=0; i<=k; ++i) {
    mpz_class c=stirling[i];
    if ((k-i)%2) c=-c;
    c+=borrow;
    if (mpz_sizeinbase(c.get_mpz_t(),2)>=low) throw std::invalid_argument("column too large");
    borrow=c<0?-1:0;
    mpz_class low_word;
    mpz_fdiv_r_2exp(low_word.get_mpz_t(),c.get_mpz_t(),low);
    division.consume(low_word,low);
    mpz_class fill=borrow;
    for (unsigned long left=a-low; left>0;) {
      unsigned long count=std::min(left,131072ul);
      division.consume(fill,count);
      left-=count;
    }
  }
  if (borrow) throw std::logic_error("unfinished base conversion");
  return division.finish();
}

int main() {
  for (unsigned k=2; k<=28; ++k) {
    mpz_class n=mpz_class(1)<<2048;
    mpz_class exact;
    mpz_bin_ui(exact.get_mpz_t(),n.get_mpz_t(),k);
    if (reverse_parity(k,2048)!=(mpz_popcount(exact.get_mpz_t())&1)) return 1;
  }
  constexpr unsigned long exponent=2421838985ul;
  for (unsigned k=26; k<=28; ++k) {
    unsigned p=reverse_parity(k,exponent);
    std::cout << "low-to-high verification, k=" << k << " parity=" << p << std::endl;
    if (p!=(k==28?0u:1u)) return 1;
  }
}
