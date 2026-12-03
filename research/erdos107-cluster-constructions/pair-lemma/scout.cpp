#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using Mask=uint64_t;
struct Point {long long x,y;};
struct Hex { Mask subset; std::array<int,6> ids; std::array<Mask,6> support; };
int main(int argc,char**argv){
 if(argc<4 || argc>5)return 2;
 std::mt19937_64 rng(std::stoull(argv[3]));std::ifstream f(argv[1]);std::vector<Point>P;Point p;
 while(f>>p.x>>p.y)P.push_back(p);
 int n=P.size();if(n!=32)return 3; int T[32][32][32];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
  auto a=P[i],b=P[j],c=P[k];auto det=(__int128)(b.x-a.x)*(c.y-a.y)-(__int128)(b.y-a.y)*(c.x-a.x);
  if(i!=j&&i!=k&&j!=k&&!det)return 4;T[i][j][k]=(det>0)-(det<0);}
 std::vector<Hex> hex;int A[6]={0,1,2,3,4,5};
 do{
  int next[32]{};int count=0;
  for(int i:A)for(int j:A)if(i!=j){
   bool good=true;for(int k:A)if(i!=k&&j!=k&&T[i][j][k]<0){good=false;break;}
   if(good){next[i]=j;count++;}}
  if(count==6){
   Hex h{};int cur=A[0];
   for(auto&x:h.ids){x=cur;h.subset|=Mask(1)<<cur;cur=next[cur];}
   for(int t=0;t<6;t++){int i=h.ids[t],l=h.ids[(t+5)%6],r=h.ids[(t+1)%6];
    for(int j=0;j<n;j++)if(T[i][j][l]*T[i][j][r]>0)h.support[t]|=Mask(1)<<j;}
   hex.push_back(h);}
  int k=5;while(k>=0&&A[k]==n-6+k)k--;
  if(k<0)break;A[k]++;while(++k<6)A[k]=A[k-1]+1;
 }while(true);
 std::array<int,32> labels;std::iota(labels.begin(),labels.end(),0);
 int best=-1; unsigned long long current=0; long long currentScore=-1; int span=std::stoi(argv[2]);
 for(int run=0;run<std::stoi(argv[2]);run++){
  std::shuffle(labels.begin(),labels.end(),rng);Mask s=0;
  for(int i=0;i<17;i++)s|=Mask(1)<<labels[i];
  if(argc==5 && run%1600 && current){
   s=current; int a=0,b=0;while(!((s>>labels[a])&1))a++;while((s>>labels[b])&1)b++;
   s^=(Mask(1)<<labels[a])|(Mask(1)<<labels[b]);}else currentScore=-1;
  std::array<Mask,32> cover{};int cnt=0;
  for(const auto&h:hex)if((h.subset&s)==h.subset){cnt++;for(int t=0;t<6;t++)cover[h.ids[t]]|=h.support[t];}
  int bad=0; long long quality=0;
  for(int i:labels)if((s>>i)&1){int z=std::popcount(cover[i]&s);bad+=z==16; quality+=z*z;}
  long long score=1000*bad+quality;
  if(score>=currentScore || (rng()%100<10 && score+400>currentScore)){current=s;currentScore=score;}
  if(bad>best){best=bad;std::cout<<"run "<<run<<" bad "<<bad<<" hex "<<cnt<<" labels";
   for(int i=0;i<32;i++)if((s>>i)&1)std::cout<<" "<<i;std::cout<<std::endl;}
  if(bad>=(argc==5?std::stoi(argv[4]):3))return 0;
 }
}
