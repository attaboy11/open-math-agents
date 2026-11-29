// Lexicographically minimize the number of smallest-disk moves, then all other moves.
// The smallest disk is base-four digit zero, as in Paul Zimmermann's A292764 code.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <queue>
#include <string>
#include <vector>
#include <algorithm>

using Code = uint32_t;
using Cost = uint64_t;
constexpr Cost priority_unit = Cost{1} << 32;

struct Entry {
    Cost cost;
    Code state;
    bool operator>(const Entry& other) const {
        return cost > other.cost || (cost == other.cost && state > other.state);
    }
};

void solve(unsigned n, std::ostream& paths) {
    Code states = Code{1} << (2*n);
    Code mask = (states-1)/3;
    auto infinity = std::numeric_limits<Cost>::max();
    std::vector<Cost> best(states,infinity);
    std::vector<uint8_t> last_disk(states,255);
    std::priority_queue<Entry,std::vector<Entry>,std::greater<Entry>> queue;
    best[0]=0;
    queue.push({0,0});
    unsigned destinations=0;
    while (!queue.empty() && destinations < 3) {
        auto [cost,s]=queue.top();
        queue.pop();
        if (cost!=best[s]) continue;
        if (s && s%mask==0) ++destinations;
        Code lo=s&mask, hi=(s>>1)&mask;
        std::array<Code,4> pegs={~(lo|hi)&mask,lo&~hi,hi&~lo,lo&hi};
        for (unsigned p=0;p<4;++p) {
            unsigned at=std::countr_zero(pegs[p]);
            if (at>=static_cast<unsigned>(std::countr_zero(pegs[(p+1)%4]))) continue;
            Code weight=Code{1}<<at;
            Code next=p==3 ? s-3*weight : s+weight;
            Cost candidate=cost+(at==0 ? priority_unit : 1);
            if (candidate<best[next]) {
                best[next]=candidate; last_disk[next]=at/2;
                queue.push({candidate,next});
            }
        }
    }
    for (unsigned p=1;p<4;++p) {
        Code s=mask*p;
        std::vector<unsigned> moves;
        while (s) {
            unsigned d=last_disk[s];
            if (d>=n) std::abort();
            moves.push_back(d);
            Code w=Code{1}<<(2*d);
            s=((s>>(2*d))&3) ? s-w : s+3*w;
        }
        std::reverse(moves.begin(),moves.end());
        unsigned c=std::count(moves.begin(),moves.end(),0u);
        if (best[mask*p]!=c*priority_unit+moves.size()-c) std::abort();
        std::cout<<n<<','<<p<<','<<c<<','<<moves.size()-c<<','<<moves.size()<<'\n';
        paths<<n<<','<<p<<',';
        for (auto disk:moves) paths<<"0123456789ABCDEF"[disk];
        paths<<'\n';
    }
}

int main(int argc,char** argv) {
    if (argc!=3) return 1;
    int upto=std::stoi(argv[1]);
    if (upto<1 || upto>14) return 2;
    std::ofstream paths(argv[2]);
    if (!paths) return 3;
    std::cout<<"disks,destination,smallest_moves,other_moves,total\n";
    paths<<"disks,destination,disks_moved_zero_based\n";
    for (int n=1;n<=upto;++n) solve(n,paths);
}
