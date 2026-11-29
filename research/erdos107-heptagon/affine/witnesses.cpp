#include <cstdint>
#include <vector>
#include <algorithm>
struct Search {
    const uint64_t *left;
    int *output, cap, count = 0;
    int prefix[7] = {};
    void extend(int size, uint64_t allowed) {
        if (size == 7) {
            std::copy(prefix, prefix + size, output + 7 * count++);
            return;
        }
        if (__builtin_popcountll(allowed) < 7-size) return;
        for (auto candidates = allowed; candidates && count < cap; candidates &= candidates-1) {
            int v = __builtin_ctzll(candidates);
            prefix[size] = v;
            uint64_t next = allowed & ~(1ULL<<v);
            for (int j=0;j<size;j++) next &= left[33*prefix[j]+v];
            extend(size+1, next);
        }
    }
};
extern "C" int find_witnesses(const uint64_t *left, int cap, int *out) {
    Search s{left,out,cap};
    for (int i=0; i<27 && s.count<cap; i++) {
        s.prefix[0]=i;
        s.extend(1, ((1ULL<<33)-1) & ~((1ULL<<(i+1))-1));
    }
    return s.count;
}
