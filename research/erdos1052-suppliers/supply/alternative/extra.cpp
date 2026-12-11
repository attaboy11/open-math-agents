#include <gmpxx.h>
#include <algorithm>
#include <vector>
#include <iostream>
#include <ctime>
using namespace std;
using Z=mpz_class;
using U=unsigned long long;
long calls=0,candidates=0,alive=0,rare=0;
int maxbits=0,Max=80;
Z CAP;
vector<long>hist(3000);
int bits(const Z&x){return mpz_sizeinbase(x.get_mpz_t(),2);}
bool prime(const Z&x){candidates++;for(int p:{5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(x!=p && x%p==0)return false;
 Z u,r=x-1;
 for(int b:{2,3,5,7}){
  mpz_powm(u.get_mpz_t(),Z(b).get_mpz_t(),r.get_mpz_t(),x.get_mpz_t());
  if(u!=1)return false;
 }
 return true;}
struct Node {
 vector<Z> f;
 int t,s;
 Z F,z;
 bool used;int slack;
 void run();
 void expand(Z x, U mask,int cost=0,int v=0) {
  x-=1;
  if(cost==1){
    int k=mpz_scan1(Z(x-1).get_mpz_t(),0)-1;
    if(k<12)return;
    
    if(x%3!=2)return;
    if(!prime(x))return;
    Z a=3; for(int h=1;h<=k;h++){a=a*a%x;if(h>=12 && a==x-1)break;}
    if(a!=x-1)return;
    rare++;
    if(rare<=3)cerr<<"EXTRA "<<x<<endl;
    Node g; g.used=true;g.slack=slack;
    g.z=x;g.t=t+1;g.s=s+v;g.F=F;
    for(int i=0;i<(int)f.size();i++)if(mask>>i&1)g.F/=f[i];else g.f.push_back(f[i]);
    g.F*=x;
    g.run();return;
  }
  if(!prime(x))return;
  Node g;g.used=used;g.slack=slack-(cost==2);g.z=x;g.t=t+mpz_scan1(Z(x+1).get_mpz_t(),0);g.s=s+v;
  g.F=F;
  for(int i=0;i<(int)f.size();i++)if(mask>>i&1)g.F/=f[i];else g.f.push_back(f[i]);
  g.f.push_back(x);g.F*=x;
  g.run();
 }
 void gen(const Z&lo,const Z&hi,const Z&y,int i,U mask){
   int a=max(1,bits(lo)-bits(y));
   if((a&1)!=(y%3==1))a++;
   for(Z x=y<<a;x<=hi;x<<=2)if(x>=lo)expand(x,mask);
   if(slack){
     Z low=y*3;
     for(int v=1;2*low<=hi;v++,low*=3){
       int b=max(1,bits(lo)-bits(low));
       for(Z x=low<<b;x<=hi;x<<=1)if(x>=lo)expand(x,mask,2,v);
     }
   }
   if(!used && bits(hi)>=14){
    Z x=y*6;
    while(x<=hi){
     if(x>=lo&&bits(x)>=14)break;
     x*=3;
    }
    for(;x<=hi;x*=3)if(mpz_divisible_2exp_p(Z(x-2).get_mpz_t(),13)) {
     Z l=x/y,u;
     int v=mpz_remove(u.get_mpz_t(),l.get_mpz_t(),Z(3).get_mpz_t());
     expand(x,mask,true,v);
    }
   }
   for(int j=i;j<(int)f.size();j++){
    Z w=y*f[j];
    if(2*w>hi)break;
    gen(lo,hi,w,j+1,mask|(1ULL<<j));
   }
 }
};
void Node::run(){
 calls++;
 Z L;mpz_ui_pow_ui(L.get_mpz_t(),3,s);L<<=t;
 Z A=2*F,D=A-L;
 if(D<=0)return;
 int b=bits(z);
 maxbits=max(b,maxbits);hist[b]++;
 if(f.size()>=63||b>2200)abort();
 if(calls%1000000==0)cerr<<"calls "<<calls<<" maxbits "<<maxbits<<" alive "<<alive<<" CPU "<<(float)clock()/CLOCKS_PER_SEC<<endl;
 Z lo=A/D+1;
 if(z+2>lo)lo=z+2;
 Z hi=A*(2*f.size()+8+2*slack)/D;
 if(hi>=CAP){
  alive++;
  if(alive<3)cerr<<"POSSIBLE "<<lo<<" "<<hi<<" "<<z<<endl;
  return;
 }
 gen(lo,hi,1,0,0);
}
#include <sstream>
#include <set>
int main(int argc,char**argv){
 Max=atoi(argv[1]);CAP=Z(1)<<Max;
 int mode=atoi(argv[2]);
 string line;int row=0;
 while(getline(cin,line)){
  istringstream ss(line);set<int>f;
  Node root;root.F=1;root.t=root.s=0;root.slack=(mode==3?4:5);
  int p;
  while(ss>>p){
   if(p%3==2)root.slack--;int q=p+1;
   while(q%2==0){q/=2;root.t++;}
   while(q%3==0){q/=3;root.s++;}
   for(int i=5;i<=q;i++)if(q%i==0){if(!f.erase(i))abort();q/=i;}
   root.F*=q;
   if(p!=(mode==1?5:mode==2?41:0))f.insert(p);
   else root.F*=p;
  }
  for(int q:f) {root.f.push_back(q);root.F*=q;}
  root.z=1000;root.used=mode!=3;
  root.run();
  row++;
  if(row%1==0)cerr<<row<<" rows "<<calls<<" "<<maxbits<<" "<<alive<<endl;
 }
 cout<<"status "<<Max<<" "<<mode<<" rows "<<row<<" calls "<<calls<<" primes "<<candidates<<" maxbits "<<maxbits<<" alive "<<alive<<" rare "<<rare<<" seconds "<<(float)clock()/CLOCKS_PER_SEC<<endl;
 for(int i=0;i<=maxbits;i++)if(hist[i])cout<<i<<" "<<hist[i]<<endl;
}
