// Enumerate the signed relabelings of one nine-label table in left-to-right order.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <fstream>
#include <set>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Triple = std::array<int,3>;
struct Packet {
    std::array<int,4> faces;
    std::array<std::bitset<512>,16> allowed;
};
struct Witness {
    std::array<int,9> labels;
    int flips;
    int multiplicity;
};

int main(int argc, char **argv) {
    if(argc>2)return 2;
    std::string source;
    if (!(std::cin >> source) || source.size()!=84 || source.find_first_not_of("+-")!=std::string::npos) {
        std::cerr << "expected an 84-character +/- sign table\n";
        return 2;
    }
    int order[9][9][9]={},id[9][9][9]={};
    std::vector<Triple> triples;
    for (int a=0; a<9; ++a) for (int b=a+1; b<9; ++b) for (int c=b+1; c<9; ++c) {
        Triple t{a,b,c};
        int index=triples.size();
        triples.push_back(t);
        id[a][b][c]=index;
        do {
            int inversions=(t[0]>t[1])+(t[0]>t[2])+(t[1]>t[2]);
            order[t[0]][t[1]][t[2]]=(source[index]=='+')^(inversions%2);
        } while (std::next_permutation(t.begin(),t.end()));
    }

    std::vector<Packet> packets;
    for (int a=0; a<9; ++a) for (int b=a+1; b<9; ++b)
    for (int c=b+1; c<9; ++c) for (int d=c+1; d<9; ++d) {
        Packet packet{{id[a][b][c],id[a][b][d],id[a][c][d],id[b][c][d]},{}};
        std::array<int,4> omitted{d,c,b,a};
        for (int pattern=0; pattern<16; ++pattern) for (int flips=0; flips<512; ++flips) {
            int changes=0,previous=0;
            for (int i=0; i<4; ++i) {
                // Multiplying all four signs by the same sign preserves their change count.
                int sign=((pattern>>i)&1)^((flips>>omitted[i])&1);
                if(i && sign!=previous) ++changes;
                previous=sign;
            }
            if(changes<=1) packet.allowed[pattern].set(flips);
        }
        packets.push_back(packet);
    }

    int permutations=0,admissible_permutations=0,signed_candidates=0;
    std::map<std::string,Witness> results;
    std::set<std::string> relabel_only, relabel_or_global;
    std::array<int,9> labels;
    std::iota(labels.begin(),labels.end(),0);
    do {
        ++permutations;
        std::array<int,84> base{};
        for (std::size_t i=0; i<triples.size(); ++i) {
            auto [a,b,c]=triples[i];
            base[i]=order[labels[a]][labels[b]][labels[c]];
        }
        std::bitset<512> candidates;
        candidates.set();
        for(const Packet &packet : packets) {
            int pattern=0;
            for(int i=0; i<4; ++i) pattern|=base[packet.faces[i]]<<i;
            candidates&=packet.allowed[pattern];
            if(candidates.none()) break;
        }
        if(candidates.none()) continue;
        ++admissible_permutations;
        for(int mask=0; mask<512; ++mask) if(candidates.test(mask)) {
            ++signed_candidates;
            std::string out;
            for(std::size_t i=0; i<triples.size(); ++i) {
                auto [a,b,c]=triples[i];
                int flip=((mask>>a)^(mask>>b)^(mask>>c))&1;
                out.push_back((base[i]^flip)?'+':'-');
            }
            if(mask==0)relabel_only.insert(out);
            if(mask==0||mask==511)relabel_or_global.insert(out);
            auto [it,inserted]=results.try_emplace(out,Witness{labels,mask,0});
            ++it->second.multiplicity;
        }
    } while(std::next_permutation(labels.begin(),labels.end()));
    if(argc==2){
        std::ofstream stats(argv[1]);
        stats<<"pure_relabelings "<<relabel_only.size()<<" with_global_reversal "<<relabel_or_global.size()<<" require_nonconstant_reorientation "<<results.size()-relabel_or_global.size()<<"\n";
        if(!stats)return 2;
    }
    for(const auto &[signs,w] : results) {
        std::cout<<signs<<' ';
        for(int i : w.labels) std::cout<<i;
        std::cout<<' '<<w.flips<<' '<<w.multiplicity<<'\n';
    }
    std::cerr<<"permutations "<<permutations<<" signed_tests "<<(512LL*permutations)
             <<" admissible_permutations "<<admissible_permutations
             <<" admissible_transforms "<<signed_candidates<<" distinct_tables "<<results.size()<<'\n';
}
