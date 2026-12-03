#include <tuple>
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
struct Point { mpq_class x,y; };
int main(int argc,char** argv){
 if(argc!=3) return 2;
 ifstream in(argv[1]); ofstream out(argv[2]);
 vector<Point> points;Point p;
 while(in>>p.x>>p.y)points.push_back(p);
 const int n=points.size();
 if(n<6||!out)return 2;
 int next=0; vector<vector<int>> var(n,vector<int>(n));
 for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){var[i][j]=++next;var[j][i]=-next;}
 const int pairs=next;
 if(n!=32||!in.eof())throw runtime_error("expected exactly 32 rational points");
 int signed_area[32][32][32]{};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    const auto &a=points[i], &b=points[j], &c=points[k];
    mpq_class d=(b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
    int s=sgn(d);
    if(!s)throw runtime_error("collinear original triple");
    signed_area[i][j][k]=signed_area[j][k][i]=signed_area[k][i][j]=s;
    signed_area[i][k][j]=signed_area[j][i][k]=signed_area[k][j][i]=-s;
 }
 auto turn=[&](int i,int j,int k){return signed_area[i][j][k];};
 int rank[32]{};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(tie(points[j].x,points[j].y)<tie(points[i].x,points[i].y))++rank[i];
 vector<array<int,3>> foundation;
 for(int pivot=0;pivot<n;pivot++){
    int anchor=pivot==0?1:0;vector<int> rays,eps(n);
    for(int j=0;j<n;j++)if(j!=pivot){rays.push_back(j);eps[j]=j==anchor?1:turn(pivot,anchor,j);}
    sort(rays.begin(),rays.end(),[&](int a,int b){return a!=b&&eps[a]*eps[b]*turn(pivot,a,b)>0;});
    int direction=++next;
    for(int k=1;k<(int)rays.size();k++){
       int a=rays[k-1],b=rays[k],v=eps[a]*var[pivot][a],w=eps[b]*var[pivot][b];
       foundation.push_back({-direction,-v,w});foundation.push_back({direction,v,-w});
    }
 }
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    int s=turn(i,j,k);foundation.push_back({s*var[i][j],s*var[j][k],s*var[k][i]});
 }
 vector<array<int,6>> hexes;
 array<int,6> indices{0,1,2,3,4,5};
 do{
   auto sorted=indices;
   sort(sorted.begin(),sorted.end(),[&](int a,int b){return rank[a]<rank[b];});
   vector<int> hull;
   for(int dir: {1,-1}){
     size_t start=hull.size();
     for(int k=0;k<6;k++){
       int v=sorted[dir==1?k:5-k];
       while(hull.size()>=start+2&&turn(hull[hull.size()-2],hull.back(),v)<0)hull.pop_back();
       hull.push_back(v);
     }
     hull.pop_back();
   }
   if(hull.size()==6){
       array<int,6> edges;
       for(int k=0;k<6;k++)edges[k]=var[hull[k]][hull[(k+1)%6]];
       hexes.push_back(edges);
   }
   int j=5;while(j>=0&&indices[j]==n-6+j)--j;if(j<0)break;
   indices[j]++;while(++j<6)indices[j]=indices[j-1]+1;
 }while(true);
 out<<"p cnf "<<next<<" "<<foundation.size()+hexes.size()*6<<"\n";
 for(auto c:foundation)out<<c[0]<<" "<<c[1]<<" "<<c[2]<<" 0\n";
 for(auto edges:hexes)for(int e=0;e<6;e++){
    for(int k=0;k<6;k++)out<<(k==e?edges[k]:-edges[k])<<" ";
    out<<"0\n";
 }
 cerr<<"old_points="<<n<<" pair_signs="<<pairs<<" pivot_flags="<<n<<" hexagons="<<hexes.size()<<" clauses="<<foundation.size()+6*hexes.size()<<"\n";
}
