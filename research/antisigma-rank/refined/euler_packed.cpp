#include <gmpxx.h>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z=mpz_class;
static Z pack(const std::vector<uint32_t>& limbs) {
  Z result;
  mpz_import(result.get_mpz_t(),limbs.size(),-1,sizeof(limbs[0]),0,0,limbs.data());
  return result;
}
static Z low(const Z& a, mp_bitcnt_t bits) {
  Z result;
  mpz_fdiv_r_2exp(result.get_mpz_t(),a.get_mpz_t(),bits);
  return result;
}
static Z encode(const std::vector<int32_t>& signed_digits) {
  std::vector<uint32_t> limbs(signed_digits.size());
  int64_t carry=0;
  for(size_t i=0;i<limbs.size();++i){
    int64_t v=int64_t(signed_digits[i])+carry;
    limbs[i]=static_cast<uint32_t>(v);
    carry=v<0 ? -1:0;
  }
  return pack(limbs);
}
int main(int argc,char**argv) {
  const size_t max=argc<2?100000:std::stoul(argv[1]);
  const size_t N=max+4, lanes=N+1;
  const mp_bitcnt_t bits=32*lanes;
  Z D, minusDerivative;
  {
    std::vector<int32_t> e(lanes); e[0]=1;
    for(size_t k=1;;++k){
      size_t low=k*(3*k-1)/2, high=k*(3*k+1)/2;
      if(low>N)break;
      int sign=k%2?-1:1; e[low]=sign;
      if(high<=N)e[high]=sign;
    }
    D=encode(e);
    for(size_t i=0;i<lanes;++i)e[i]=-e[i]*static_cast<int32_t>(i);
    minusDerivative=encode(e);
  }
  Z inv=1;
  for(mp_bitcnt_t b=1;b<bits;){
    b=std::min(2*b,bits);
    Z err=low(2-low(D,b)*inv,b);
    inv=low(inv*err,b);
  }
  Z sigma=low(inv*minusDerivative,bits);
  Z ones, ramp;
  {
    std::vector<uint32_t> limbs(max+1,1);ones=pack(limbs);
    for(size_t i=0;i<=max;++i)limbs[i]=i;
    ramp=pack(limbs);
  }
  Z top=ones<<31, lower=top-ones;
  for(unsigned d=1;d<=4;d++){
    Z shifted=low(sigma>>(32*d),32*(max+1));
    Z target=low(sigma,32*(max+1)) + ramp*d + ones*(d*(d+1)/2);
    Z discrepancy=shifted ^ target;
    Z zero=top ^ ((discrepancy + lower) & top);
    mp_bitcnt_t bit=mpz_scan1(zero.get_mpz_t(),0);
    while(bit<32*(max+1)){
      if(bit%32!=31)throw std::runtime_error("unexpected set bit");
      size_t n=bit/32;
      if(n)std::cout<<n<<" "<<n+d<<"\n";
      bit=mpz_scan1(zero.get_mpz_t(),bit+1);
    }
  }
}
