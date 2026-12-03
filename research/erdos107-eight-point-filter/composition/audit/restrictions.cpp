#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

constexpr int N=32;
using Tri=array<int,3>;
using U=uint64_t;
bool positive[N][N][N];

template <size_t K, typename F> void subsets(int n,F callback){
    array<int,K> t;
    for(size_t j=0;j<K;j++)t[j]=j;
    while(true){
        callback(t);
        int j=K-1;
        while(j>=0 && t[j]==n-int(K)+j)--j;
        if(j<0)return;
        ++t[j];
        for(size_t h=j+1;h<K;h++)t[h]=t[h-1]+1;
    }
}
struct Node{array<int,2> next{-1,-1};int table=-1;};
template<int K> struct Tables {
    vector<Node> trie{Node{}};
    vector<Tri> positions;
    vector<U> frequency;
    array<int,K> first{};
    int first_table=-1;
    Tables(int n){
        vector<string> rows(n);
        for(auto &s:rows)cin>>s;
        vector<Tri> triples;
        subsets<3>(K,[&](auto t){triples.push_back(t);});
        vector<int> order;
        for(int i=0;i<(int)triples.size();i++)order.push_back(i);
        // Most mixed positions first so absent rows tend to leave the trie early.
        vector<int> imbalances(order.size());
        for(int i:order){
            int t=0;
            for(const auto &r:rows)t+=r.at(i)=='+'?1:-1;
            imbalances[i]=abs(t);
        }
        stable_sort(order.begin(),order.end(),[&](int a,int b){return imbalances[a]<imbalances[b];});
        for(int i:order)positions.push_back(triples[i]);
        for(int j=0;j<n;j++){
            auto &s=rows[j];assert(s.size()==triples.size());
            int node=0;
            for(int i:order){
                assert(s[i]=='+'||s[i]=='-');
                int bit=s[i]=='+',dest=trie[node].next[bit];
                if(dest<0){dest=trie.size();trie[node].next[bit]=dest;trie.emplace_back();}
                node=dest;
            }
            assert(trie[node].table == -1);trie[node].table=j;
        }
        frequency.resize(n);
    }
    int match(const array<int,K>& w){
        int node=0;
        for(const auto& t:positions){
            node=trie[node].next[positive[w[t[0]]][w[t[1]]][w[t[2]]]];
            if(node==-1)return -1;
        }
        int hit=trie[node].table;
        if(first_table==-1){first=w;first_table=hit;}
        ++frequency[hit];return hit;
    }
    void print()const{
        cout<<"first_match_"<<K<<" table_id "<<first_table;
        if(first_table>=0)for(int v:first)cout<<" "<<v;
        cout<<"\n";
        for(int j=0;j<int(frequency.size());j++)if(frequency[j])
            cout<<"signature_"<<K<<" "<<j<<" "<<frequency[j]<<"\n";
    }
};
int main(){
    string signs;cin>>signs;
    int i=0;
    subsets<3>(N,[&](auto a){auto s=signs.at(i++);assert(s=='+'||s=='-');positive[a[0]][a[1]][a[2]]=s=='+';});
    assert(i==int(signs.size()));
    int n8,n9;cin>>n8;Tables<8> eight(n8);cin>>n9;Tables<9> nine(n9);
    assert(n8==96&&n9==7464);
    int rule_count;cin>>rule_count;assert(rule_count==64);
    vector<Tri> triples8;
    subsets<3>(8,[&](auto t){triples8.push_back(t);});
    array<array<U,2>,56> allow{};
    for(auto& v:allow)v.fill(~U(0));
    for(int id=0;id<rule_count;id++){
        int width;cin>>width;
        for(int j=0;j<width;j++){int v;cin>>v;allow[abs(v)-1][v<0]&=~(U(1)<<id);}
    }
    array<int,56> order{};
    for(int j=0;j<56;j++)order[j]=j;
    sort(order.begin(),order.end(),[&](int a,int b){
        return __builtin_popcountll(allow[a][0]&allow[a][1])<__builtin_popcountll(allow[b][0]&allow[b][1]);
    });
    // colex(t)=sum C(t[j],j+1) indexes K-subsets from 0 to C(32,K)-1.
    unsigned C[33][10]={};
    for(int n=0;n<=N;n++)for(int k=0;k<=min(n,9);k++)
        C[n][k]=k==0||k==n ? 1 : C[n-1][k]+C[n-1][k-1];
    vector<uint8_t> marked(C[N][8],0);
    U num8=0,hits8=0,rule8=0,ruled_but_unlisted=0;
    subsets<8>(N,[&](auto w){
        num8++;
        int match=eight.match(w);
        U rules=~U(0);
        for(int i:order){
            auto t=triples8[i];rules&=allow[i][positive[w[t[0]]][w[t[1]]][w[t[2]]]];
            if(!rules)break;
        }
        rule8+=rules!=0;ruled_but_unlisted+=(rules!=0 && match<0);
        if(match>=0){assert(rules);hits8++;}
        if(rules){
            unsigned rank=0;
            for(int j=0;j<8;j++)rank+=C[w[j]][j+1];
            marked[rank]=(match>=0?3:2);
        }
    });
    U num9=0;
    U category[2][10][10]={};
    subsets<9>(N,[&](auto w){
        num9++;
        const bool hit=nine.match(w)>=0;
        unsigned rank=0;
        for(int j=1;j<9;j++)rank+=C[w[j]][j];
        int small=0,rule=0;
        for(int omit=0;omit<9;omit++){
            auto flag=marked[rank];
            small+=flag&1;rule+=(flag>>1);
            if(omit<8)rank=rank-C[w[omit+1]][omit+1]+C[w[omit]][omit+1];
        }
        ++category[hit][small][rule];
    });
    assert(num8==C[N][8]&&num9==C[N][9]);
    cout<<"8_subsets "<<num8<<" full_signatures_hit "<<hits8<<" short_clause_hit "<<rule8<<" short_only "<<ruled_but_unlisted<<"\n";
    cout<<"9_subsets "<<num9<<"\n";
    for(int hit=0;hit<=1;hit++)for(int s=0;s<=9;s++)for(int r=0;r<=9;r++)if(category[hit][s][r])
        cout<<"9_category orbit "<<hit<<" contained_eight_exact "<<s<<" contained_eight_short "<<r<<" count "<<category[hit][s][r]<<"\n";
    eight.print();nine.print();
}
