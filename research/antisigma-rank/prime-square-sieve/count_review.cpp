#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
  constexpr uint32_t upper = 29'886'160;
  std::vector<uint8_t> shaped(upper+5,0);
  for(uint64_t q=1;q*q<=upper+4;++q) {
    shaped[q*q]=1;
    if(2*q*q<=upper+4) shaped[2*q*q]=1;
  }
  std::array<uint32_t,4> counts{};
  for(uint32_t n=1;n<=upper;++n) for(uint32_t d=1;d<=4;++d) {
    uint32_t k=n+d;
    bool squareEdge=shaped[n]||shaped[k];
    bool ok=(d==1&&(k%2==0||squareEdge))
       || (d==2&&k%2==0&&squareEdge)
       || (d==3&&k%6==0&&squareEdge)
       || (d==4&&k%30==0);
    if(ok) ++counts[d-1];
  }
  for(auto n:counts)std::cout<<n<<" ";
  std::cout<<"\n";
}
