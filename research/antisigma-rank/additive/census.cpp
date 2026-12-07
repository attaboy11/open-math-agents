#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>

int main() {
  constexpr uint32_t limit=29886160;
  constexpr uint32_t window=60;
  constexpr uint32_t end=limit+window;
  std::vector<uint32_t> sigma(end+1,1);
  for(uint32_t d=2;d<=end;++d)
    for(uint32_t m=d;m<=end;m+=d)
      sigma[m]+=d;
  uint64_t ring[window+1]{};
  std::unordered_multimap<uint64_t,uint32_t> recent;
  recent.reserve(256);
  for(uint32_t n=1;n<=end;++n){
    size_t pos=n%(window+1);
    if(n>window+1){
      auto [first,last]=recent.equal_range(ring[pos]);
      auto it=std::find_if(first,last,[=](auto const &item){return item.second==n-window-1;});
      if(it==last)return 1;
      recent.erase(it);
    }
    uint64_t a=uint64_t(n)*(n+1)/2-sigma[n];
    auto [first,last]=recent.equal_range(a);
    for(auto it=first;it!=last;++it)
      if (it->second<=limit)
        std::printf("%u %u %llu %u %u\n",it->second,n,(unsigned long long)a,sigma[it->second],sigma[n]);
    recent.emplace(a,n);
    ring[pos]=a;
  }
}
