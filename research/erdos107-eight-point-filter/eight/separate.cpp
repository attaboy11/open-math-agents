// Read one ordered sign table and a list of forbidden eight-label tables.
// Output label indices and the matched word number for every occurrence.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

struct Scan {
    int n;
    std::vector<unsigned char> sign;
    std::unordered_map<std::uint64_t,int> forbidden;
    std::array<int,8> path;
    std::uint64_t tested=0,hits=0;
    int key(int a,int b,int c) const {return (a*n+b)*n+c;}
    void descend(int count,int begin,std::uint64_t prefix) {
        if(count==8){
            ++tested;
            auto it=forbidden.find(prefix);
            if(it!=forbidden.end()){
                ++hits;
                for(int i:path)std::cout<<i<<' ';
                std::cout<<it->second<<'\n';
            }
            return;
        }
        for(int z=begin;z<=n-(8-count);++z){
            std::uint64_t bits=prefix;
            for(int b=1;b<count;++b)for(int a=0;a<b;++a)
                bits=(bits<<1)|sign[key(path[a],path[b],z)];
            path[count]=z;
            descend(count+1,z+1,bits);
        }
    }
};
int main() {
    int n,m;std::string orientation;
    if(!(std::cin>>n>>orientation>>m) || n<8 || n>64 || m<1)return 2;
    if(orientation.size()!=static_cast<unsigned>(n*(n-1)*(n-2)/6) ||
       orientation.find_first_not_of("+-")!=std::string::npos)return 2;
    Scan s{n,std::vector<unsigned char>(n*n*n)};
    unsigned pos=0;
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c)s.sign[s.key(a,b,c)]=orientation[pos++] == '+';
    for(int i=0;i<m;++i){
        std::string word;if(!(std::cin>>word)||word.size()!=56||word.find_first_not_of("+-")!=std::string::npos)return 2;
        unsigned k=0;bool sig[8][8][8]={};
        for(int a=0;a<8;++a)for(int b=a+1;b<8;++b)for(int c=b+1;c<8;++c)sig[a][b][c]=word[k++] == '+';
        std::uint64_t code=0;
        for(int c=2;c<8;++c)for(int b=1;b<c;++b)for(int a=0;a<b;++a)code=(code<<1)|sig[a][b][c];
        if(!s.forbidden.emplace(code,i).second)return 2;
    }
    s.descend(0,0,0);
    std::cerr<<s.tested<<' '<<s.hits<<'\n';
}
