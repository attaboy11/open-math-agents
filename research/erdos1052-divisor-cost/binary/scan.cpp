/* Search factors q=1+2dk of 2^d+1 for odd d and small q. The
   Euler criterion mod 8 leaves k=0 or k=d mod 4. Selected outputs are
   independently checked later, including primality. */
#include <iostream>
#include <vector>
#include <string>
using U=unsigned long long;
int main(int argc,char ** argv){
 if(argc!=3)return 2;
 U b=std::stoull(argv[1]), cap=std::stoull(argv[2]);
 if(b>1000000||cap>4294967295ULL)return 2;
 std::vector<unsigned char> prime(b+1,1);
 for(U p=2;p*p<=b;p++)if(prime[p])for(U j=p*p;j<=b;j+=p)prime[j]=0;
 for(U p=1259;p<=b;p++)if(prime[p]&&(p>=1500||p==1433)){
  std::cout<<p;
  for(U t=1;t<=23;t+=2){
   U d=t*p;
   for(U k:{4ULL,d%4})for(U n=2*d*k+1;n<=cap;n+=8*d){
    if(n%3==0||n%5==0||n%7==0||n%11==0||n%13==0||n%17==0||n%19==0||n%23==0||n%29==0||n%31==0||n%37==0||n%41==0||n%43==0||n%47==0||n%53==0||n%59==0||n%61==0||n%67==0||n%71==0||n%73==0||n%79==0||n%83==0||n%89==0||n%97==0)continue;
    U z=1,a=2;
    for(U e=d;e;e>>=1){
      if(e&1)z=z*a%n;
      a=a*a%n;
    }
    if(z==n-1)std::cout<<' '<<t<<' '<<n;
   }
  }
  std::cout<<'\n';
 }
}
