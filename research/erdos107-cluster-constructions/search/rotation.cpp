#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
struct Vec {long long x,y;};
using Wide=__int128;
Wide det(Vec a,Vec b){return (Wide)a.x*b.y-(Wide)a.y*b.x;}
Vec sub(Vec a,Vec b){return {a.x-b.x,a.y-b.y};}
uint64_t visit(const vector<uint64_t>& graph){
 uint64_t reached=1, frontier=1;
 while(frontier){uint64_t found=0;while(frontier){int i=__builtin_ctzll(frontier);frontier&=frontier-1;found|=graph[i];}
  frontier=found & ~reached;reached|=found;}
 return reached;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream in(argv[1]);vector<Vec> p;Vec v;while(in>>v.x>>v.y)p.push_back(v);
 int n=p.size();if(n<3||n>=64)return 2;
 set<pair<long long,long long>> normals;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){auto w=sub(p[i],p[j]);auto g=gcd(w.x,w.y);if(!g)return 3;
  normals.insert({w.y/g,-w.x/g});normals.insert({-w.y/g,w.x/g});}
 vector<Vec> walls;for(auto w:normals)walls.push_back({w.first,w.second});
 auto h=[](Vec z){return z.y<0||(z.y==0&&z.x<0);};
 sort(walls.begin(),walls.end(),[&](Vec a,Vec b){return h(a)!=h(b)?h(a)<h(b):det(a,b)>0;});
 int splittable=0;const auto all=(uint64_t(1)<<n)-1;
 for(size_t ch=0;ch<walls.size();ch++){
  auto u=walls[ch],w=walls[(ch+1)%walls.size()];Vec d{u.x+w.x,u.y+w.y};
  auto proj=[&](int i){return (Wide)d.x*p[i].x+(Wide)d.y*p[i].y;};
  vector<int> ord(n);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int i,int j){return proj(i)<proj(j);});
  for(int i=1;i<n;i++)if(proj(ord[i])==proj(ord[i-1]))return 3;
  vector<uint64_t> g(n),rev(n);
  auto arc=[&](int a,int b){g[a]|=uint64_t(1)<<b;rev[b]|=uint64_t(1)<<a;};
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
   int i=ord[a],j=ord[b],k=ord[c];auto s=det(sub(p[j],p[i]),sub(p[k],p[i]));if(!s)return 3;
   if(s>0){arc(j,i);arc(j,k);}else{arc(i,j);arc(k,j);}
  }
  if(visit(g)!=all||visit(rev)!=all)splittable++;
 }
 cout<<walls.size()<<" "<<splittable<<"\n";
}
