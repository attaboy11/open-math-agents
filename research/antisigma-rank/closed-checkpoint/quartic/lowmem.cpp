#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
using Bits = mp_bitcnt_t;

static Z low(const Z &value, Bits bits) {
    Z result;
    mpz_fdiv_r_2exp(result.get_mpz_t(), value.get_mpz_t(), bits);
    return result;
}

// Units at the four roots. The conjugate of F(i x) is obtained for free.
enum class Axis {positive, negative, real_i, imag_i};

static int phase(Axis axis, size_t power) {
    switch (axis) {
    case Axis::positive: return 1;
    case Axis::negative: return power % 2 ? -1 : 1;
    case Axis::real_i: return power % 2 ? 0 : (power % 4 == 0 ? 1 : -1);
    case Axis::imag_i: return power % 2 ? (power % 4 == 1 ? 1 : -1) : 0;
    }
    throw std::logic_error("bad axis");
}

static Z sparse(Axis axis, bool numerator, Bits bits) {
    const size_t nbytes = (bits+7)/8;
    // Generalized pentagonal degrees occur in ascending pairs. Stream through
    // the signed coefficients and their base-256 carries in ascending order.
    std::vector<uint8_t> bytes(nbytes);
    size_t k=1, degree=1;
    bool first=true;
    int64_t carry=0;
    for (size_t j=0; j<nbytes; ++j) {
        int64_t value=carry;
        if (j==0 && !numerator)
            value += phase(axis,0);
        if (j==degree) {
            const int64_t factor = numerator ? -static_cast<int64_t>(degree) : 1;
            value += (k%2 ? -1 : 1) * phase(axis,degree) * factor;
            if (first) {
                degree += k;
            } else {
                ++k;
                degree = k*(3*k-1)/2;
            }
            first = !first;
        }
        bytes[j]=static_cast<uint8_t>(value);
        carry=(value-bytes[j])/256;
    }
    Z value;
    mpz_import(value.get_mpz_t(),bytes.size(),-1,1,0,0,bytes.data());
    return low(value,bits);
}

static Z inverse(const Z &den, Bits bits) {
    if (mpz_even_p(den.get_mpz_t())) throw std::runtime_error("denominator even");
    Z inv=1;
    for (Bits b=1; b<bits;) {
        b=std::min(b*2,bits);
        const Z err=low(2-low(den,b)*inv,b);
        inv=low(inv*err,b);
    }
    return inv;
}

static Z real_series(Axis axis, Bits bits) {
    return low(inverse(sparse(axis,false,bits),bits)*sparse(axis,true,bits),bits);
}

struct Complex {
    Z re,im;
};

static Complex complex_series(Bits bits) {
    // Materialize only the operands of the current multiplication. The sparse
    // Euler series has O(sqrt(N)) nonzero coefficients and is cheap to rebuild.
    auto normPart = [=](Axis axis) -> Z {
        Z value=sparse(axis,false,bits);
        return low(value*value,bits);
    };
    Z norm=normPart(Axis::real_i);
    norm=low(norm+normPart(Axis::imag_i),bits);
    Z inv=inverse(norm,bits);
    Z().swap(norm);
    auto product = [=](Axis denAxis,Axis numAxis) -> Z {
        return low(sparse(denAxis,false,bits)*sparse(numAxis,true,bits),bits);
    };
    Complex result;
    Z num=product(Axis::real_i,Axis::real_i);
    num=low(num+product(Axis::imag_i,Axis::imag_i),bits);
    result.re=low(inv*num,bits);
    num=product(Axis::real_i,Axis::imag_i);
    num=low(num-product(Axis::imag_i,Axis::real_i),bits);
    result.im=low(inv*num,bits);
    return result;
}

static Z exact_shift(const Z &v,Bits shift,Bits bits) {
    if (!mpz_divisible_2exp_p(v.get_mpz_t(),shift))
        throw std::runtime_error("inexact DFT division by 4*256^r");
    return low(v>>shift,bits);
}

static unsigned long digit(const Z &packed, size_t index) {
    return low(packed >> (32*index),32).get_ui();
}

int main(int argc,char **argv) {
    const size_t m=argc>1 ? std::stoul(argv[1]) : 16120;
    const bool verify=argc>2;
    const size_t lanes=(m+4)/4+1;
    const Bits laneBits=32*lanes;
    // For r=3 the DFT extraction divides by 4*256^3. Retain these 26 bits.
    const Bits bits=laneBits+26;
    Z sector[4];
    {
        Complex gauss=complex_series(bits);
        Z pos=real_series(Axis::positive,bits);
        Z neg=real_series(Axis::negative,bits);
        Z even=low(pos+neg,bits);
        Z odd=low(pos-neg,bits);
        Z().swap(pos); Z().swap(neg);
        sector[0]=exact_shift(even+2*gauss.re,2,laneBits);
        sector[2]=exact_shift(even-2*gauss.re,18,laneBits);
        Z().swap(even); Z().swap(gauss.re);
        sector[1]=exact_shift(odd+2*gauss.im,10,laneBits);
        sector[3]=exact_shift(odd-2*gauss.im,26,laneBits);
    }
    if (verify) {
        std::vector<uint64_t> sigma(m+5);
        for (size_t k=1;k<=m+4;++k)
            for(size_t n=k;n<=m+4;n+=k) sigma[n]+=k;
        for (size_t n=0;n<=m+4;++n)
            if (digit(sector[n%4],n/4)!=sigma[n])
                throw std::runtime_error("mismatch against independent sieve at n="+std::to_string(n));
        std::cerr<<"verified every divisor sum 0.."<<(m+4)<<"\n";
    }
    for (size_t p=0;p<4 && p<=m;++p) {
        const size_t count=(m-p)/4+1;
        const Bits nb=32*count;
        const Z radix=Z(1)<<32, q=Z(1)<<nb;
        const Z ones=(q-1)/(radix-1);
        const Z ramp=((count-1)*q+1-ones)/(radix-1);
        const Z high=ones<<31;
        for (size_t d=1;d<=4;++d) {
            const size_t tgt=p+d;
            const Z u=low(sector[tgt%4]>>(32*(tgt/4)),nb);
            const Z v=low(sector[p],nb)+4*d*ramp+(p*d+d*(d+1)/2)*ones;
            const Z zero=high ^ (((u^v)+(high-ones)) & high);
            for (Bits b=mpz_scan1(zero.get_mpz_t(),0); b<nb; b=mpz_scan1(zero.get_mpz_t(),b+1)) {
                if (b%32!=31) throw std::runtime_error("unexpected bit index");
                const size_t n=4*(b/32)+p;
                std::cout<<n<<" "<<(n+d)<<"\n";
            }
        }
    }
}
