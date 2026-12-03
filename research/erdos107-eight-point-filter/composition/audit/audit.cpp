#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

constexpr int N = 32;
using I = int64_t;
int chi[N][N][N];
bool interior[N][N][N][N];

template <size_t K, typename Callback> void subsets(int n, Callback callback) {
    array<int,K> a;
    for (size_t i=0; i<K; ++i) a[i]=i;
    while(true) {
        callback(a);
        int j=K-1;
        while(j>=0 && a[j]==n-int(K)+j) --j;
        if(j<0) break;
        ++a[j];
        for(size_t h=j+1;h<K;++h) a[h]=a[h-1]+1;
    }
}

template <int K> pair<I,I> convex_counts() {
    vector<array<int,4>> local;
    subsets<4>(K,[&](const auto&q){local.push_back(q);});
    I total=0,convex=0;
    subsets<K>(N,[&](const auto& w){
        ++total;
        for(const auto& q:local)
            if(interior[w[q[0]]][w[q[1]]][w[q[2]]][w[q[3]]]) return;
        ++convex;
    });
    return {total,convex};
}

struct Test {array<int,3> ids; int value;};
int main(){
    string data; cin>>data;
    int i=0; subsets<3>(N,[&](auto t){
        char b=data.at(i++); assert(b=='+'||b=='-');
        int sign=b=='+'?1:-1;
        do {
            int odd=(t[0]>t[1])+(t[0]>t[2])+(t[1]>t[2]);
            chi[t[0]][t[1]][t[2]]=odd%2?-sign:sign;
        } while(next_permutation(t.begin(),t.end()));
    });
    assert(i==(int)data.size());
    I quad=0, packet_fails=0, nonconvex_quad=0;
    subsets<4>(N,[&](auto q){
        auto [a,b,c,d]=q;
        int abc=chi[a][b][c], abd=chi[a][b][d], acd=chi[a][c][d], bcd=chi[b][c][d];
        packet_fails+=((abc!=abd)+(abd!=acd)+(acd!=bcd)>1);
        int sum=bcd-acd+abd-abc;
        assert(abs(sum)!=4); // Affine four-circuits have both signs.
        bool ins=abs(sum)==2; // A 1+3 Radon partition has one point in the other three's hull.
        nonconvex_quad+=ins;
        interior[a][b][c][d]=ins;
        ++quad;
    });
    I grass=0,grass_fails=0;
    subsets<5>(N,[&](auto five){
        for(int e:five){
            array<int,4> a{};int j=0;
            for(int v:five) if(v!=e)a[j++]=v;
            auto [b,c,d,f]=a;
            int p=chi[e][b][c]*chi[e][d][f];
            int q=-chi[e][b][d]*chi[e][c][f];
            int r=chi[e][b][f]*chi[e][c][d];
            ++grass;grass_fails+=p==q&&q==r;
        }
    });
    auto [six,six_convex]=convex_counts<6>();
    auto [seven,seven_convex]=convex_counts<7>();
    vector<array<int,3>> local;
    subsets<3>(9,[&](auto t){local.push_back(t);});
    int nr;cin>>nr;assert(nr==4);
    array<vector<Test>,4> rules;
    for(auto& checks:rules){
        int n;cin>>n;
        for(int j=0;j<n;j++){int lit;cin>>lit;checks.push_back({local.at(abs(lit)-1),lit>0?1:-1});}
    }
    array<I,16> hits{},ap_hits{};
    array<array<int,9>,4> first{};
    vector<bool> seen(4,false);
    subsets<9>(N,[&](const auto& w){
        int outcome=0;
        for(int r=0;r<nr;++r){
            bool equal=true;
            for(const auto& test:rules[r]){
                auto [a,b,c]=test.ids;
                if(chi[w[a]][w[b]][w[c]]!=test.value){equal=false;break;}
            }
            if(equal){
                outcome|=(1<<r);
                if(!seen[r]){seen[r]=true;first[r]=w;}
            }
        }
        bool ap=true;
        for(int k=2;k<9;++k)if(w[k]-w[k-1]!=w[1]-w[0]){ap=false;break;}
        if(ap)++ap_hits[outcome];
        ++hits[outcome];
    });
    cout<<"four_subsets "<<quad<<" packet_violations "<<packet_fails<<" nonconvex_four "<<nonconvex_quad<<"\n";
    cout<<"grassmann_plucker_tests "<<grass<<" failures "<<grass_fails<<"\n";
    cout<<"six_subsets "<<six<<" convex_six "<<six_convex<<"\n";
    cout<<"seven_subsets "<<seven<<" convex_seven "<<seven_convex<<"\n";
    for(int k=0;k<16;k++)cout<<"nine_rule_mask "<<k<<" occurrences "<<hits[k]<<" equal_step "<<ap_hits[k]<<"\n";
    for(int k=0;k<4;k++)if(seen[k]){
        cout<<"first_hit_rule "<<k; for(int v:first[k])cout<<" "<<v;cout<<"\n";
    }
}
