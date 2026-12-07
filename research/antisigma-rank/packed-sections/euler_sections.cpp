#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
static Z low(const Z &value, mp_bitcnt_t bits) {
    Z result;
    mpz_fdiv_r_2exp(result.get_mpz_t(), value.get_mpz_t(), bits);
    return result;
}

// Signed Euler coefficients at x = sign * 2^16, normalized to base 2^16.
static Z sparse_value(size_t top_degree, int sign, bool derivative, mp_bitcnt_t bits) {
    std::vector<int32_t> coeff(top_degree + 1);
    coeff[0] = derivative ? 0 : 1;
    for (size_t k = 1; ; ++k) {
        const size_t pm = k * (3*k-1) / 2, pp = pm+k;
        if (pm > top_degree) break;
        for (size_t p : {pm, pp}) {
            if (p > top_degree) break;
            int32_t a = k % 2 ? -1 : 1;
            if (sign < 0 && p % 2) a = -a;
            coeff[p] = derivative ? -static_cast<int32_t>(p)*a : a;
        }
    }
    std::vector<uint16_t> limbs(coeff.size());
    int64_t carry = 0;
    for (size_t i = 0; i < coeff.size(); ++i) {
        const int64_t v = coeff[i] + carry;
        limbs[i] = static_cast<uint16_t>(v);
        carry = (v - limbs[i]) / 65536;
    }
    Z r;
    mpz_import(r.get_mpz_t(), limbs.size(), -1, sizeof(limbs[0]), 0, 0, limbs.data());
    return low(r, bits);
}
static Z series(int sign, mp_bitcnt_t bits) {
    const size_t max_degree = (bits-1)/16;
    const Z D = sparse_value(max_degree, sign, false, bits);
    Z inverse = 1;
    for (mp_bitcnt_t b = 1; b < bits; ) {
        b = std::min(2*b, bits);
        const Z err = low(2-low(D,b)*inverse,b);
        inverse = low(inverse*err,b);
    }
    return low(inverse*sparse_value(max_degree, sign, true, bits),bits);
}
int main(int argc, char **argv) {
    const size_t m = argc > 1 ? std::stoul(argv[1]) : 16120;
    const size_t lanes = (m+4)/2+1;
    const mp_bitcnt_t lane_bits = 32*lanes, bits = lane_bits+17;
    const Z pos = series(1,bits), neg = series(-1,bits);
    if (mpz_divisible_2exp_p(Z(pos+neg).get_mpz_t(),1)==0 ||
        mpz_divisible_2exp_p(Z(pos-neg).get_mpz_t(),17)==0)
        throw std::runtime_error("parity extraction failed");
    const Z sectors[] = {low((pos+neg)>>1,lane_bits), low((pos-neg)>>17,lane_bits)};
    for (unsigned p = 0; p < 2; ++p) {
        if (p > m) continue;
        const size_t count = (m-p)/2+1;
        const mp_bitcnt_t nbits = 32*count;
        const Z radix = Z(1)<<32, q = Z(1)<<nbits;
        const Z ones = (q-1)/(radix-1);
        const Z ramp = ((count-1)*q+1-ones)/(radix-1);
        const Z high = ones<<31;
        for (size_t d=1; d<=4; ++d) {
            const size_t next = p+d;
            const Z U = low(sectors[next%2] >> (32*(next/2)),nbits);
            const Z V = low(sectors[p],nbits) + 2*d*ramp + (p*d+d*(d+1)/2)*ones;
            const Z zero = high ^ (((U^V)+(high-ones)) & high);
            for (mp_bitcnt_t bit = mpz_scan1(zero.get_mpz_t(),0); bit<nbits;
                 bit = mpz_scan1(zero.get_mpz_t(),bit+1)) {
                if (bit%32!=31) throw std::runtime_error("unexpected set bit");
                size_t n = 2*(bit/32)+p;
                std::cout << n << " " << n+d << "\n";
            }
        }
    }
}
