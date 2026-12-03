// Exact GMP-rational adaptation of the previously archived independent affine CNF verifier.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Rational = mpq_class;
using Mask = std::uint64_t;
using Clause = std::array<int, 6>;

struct Point { Rational x, y; };

Rational orient(const Point& a, const Point& b, const Point& c) {
    return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
}

void require(bool condition, const char* issue) {
    if (!condition) throw std::runtime_error(issue);
}

int sign_var(int i, int j, int n) {
    if (i > j) return -sign_var(j,i,n);
    return i*(2*n-i-1)/2+j-i;
}

void add(std::vector<Clause>& out, Clause c) {
    std::sort(c.begin(), c.end());
    out.push_back(c);
}

struct Direction {
    int point, sign;
    Rational dot, cross;
};

int main(int argc, char** argv) {
    if (argc!=3) { std::cerr << "usage: verify_geometry seed.points extension.cnf\n"; return 2; }
    std::ifstream points_file(argv[1]), cnf(argv[2]);
    std::vector<Point> points;
    for (std::string sx; points_file>>sx;) {
        std::string sy;
        require(bool(points_file >> sy), "missing y coordinate");
        Point p{Rational(sx), Rational(sy)};
        require(p.x.get_den()!=0 && p.y.get_den()!=0, "zero rational denominator");
        p.x.canonicalize(); p.y.canonicalize();
        points.push_back(p);
    }
    int n=points.size();
    require(6<=n && n<=32 && points_file.eof(), "expected between 6 and 32 source points");
    std::vector<Clause> expected, actual;
    Mask left[32][32]={};
    for (int a=0;a<n;++a) for (int b=0;b<n;++b) if (a!=b)
        for (int c=0;c<n;++c) if (c!=a && c!=b) {
            Rational d=orient(points[a],points[b],points[c]);
            require(d!=0,"collinear starting set");
            if (d>0) left[a][b] |= Mask(1)<<c;
        }

    const int pairs=n*(n-1)/2;
    for (int center=0;center<n;++center) {
        const int anchor=center==0?1:0;
        const auto o=points[center], a=points[anchor];
        std::vector<Direction> folded;
        for (int i=0;i<n;++i) if (i!=center) {
            auto p=points[i];
            Rational dot=(a.x-o.x)*(p.x-o.x)+(a.y-o.y)*(p.y-o.y);
            Rational cross=orient(o,a,p);
            int side=cross<0?-1:1;
            folded.push_back({i,side,side*dot,side*cross});
        }
        // Decreasing cotangent orders the unsigned lines over one half-turn.
        std::sort(folded.begin(),folded.end(),[](const Direction& a,const Direction& b) {
            return a.dot*b.cross > b.dot*a.cross;
        });
        require(folded.front().point==anchor,"wrong zero-angle ray");
        const int direction=pairs+1+center;
        for (std::size_t k=1;k<folded.size();++k) {
            const auto l=folded[k-1], r=folded[k];
            int x=l.sign*sign_var(center,l.point,n), y=r.sign*sign_var(center,r.point,n);
            add(expected,{-direction,-x,y}); add(expected,{direction,x,-y});
        }
    }
    for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) for (int k=j+1;k<n;++k) {
        int s=(left[i][j] & (Mask(1)<<k))?1:-1;
        add(expected,{s*sign_var(i,j,n),s*sign_var(j,k,n),s*sign_var(k,i,n)});
    }

    int sixes=0, hexes=0;
    const Mask stop=Mask(1)<<n;
    // Gosper's successor enumerates every ordered label set of cardinality six.
    for (Mask mask=63;mask<stop;) {
        int labels[6], t=0;
        for (Mask tmp=mask;tmp;tmp&=tmp-1) labels[t++]=__builtin_ctzll(tmp);
        int edges[6], count=0;
        for (int a : labels) for (int b : labels) if (a!=b) {
            Mask others=mask & ~(Mask(1)<<a) & ~(Mask(1)<<b);
            if (!(others & ~left[a][b])) {
                require(count<6,"too many supporting sides");
                edges[count++]=sign_var(a,b,n);
            }
        }
        if (count==6) {
            ++hexes;
            for (int outside=0;outside<6;++outside) {
                Clause clause{};
                for (int k=0;k<6;++k) clause[k]=(k==outside?1:-1)*edges[k];
                add(expected,clause);
            }
        }
        ++sixes;
        Mask low=mask & -mask, next=mask+low;
        mask=next|(((next^mask)>>2)/low);
    }
    std::string p,cnftype;
    int vars,lines;
    require(bool(cnf>>p>>cnftype>>vars>>lines) && p=="p" && cnftype=="cnf" &&
            vars==pairs+n && lines==int(expected.size()),"invalid DIMACS header");
    int lit;
    Clause clause{};
    int clause_len=0;
    while (cnf>>lit) {
        if (lit==0) {
            require(clause_len==3 || clause_len==6,"invalid clause length");
            add(actual,clause); clause={}; clause_len=0;
        } else {
            require(clause_len<6 && -vars<=lit && lit<=vars,"invalid literal");
            clause[clause_len++]=lit;
        }
    }
    require(cnf.eof() && !clause_len && actual.size()==expected.size(),"invalid DIMACS termination");
    std::sort(expected.begin(),expected.end());
    std::sort(actual.begin(),actual.end());
    require(actual==expected,"clause multisets differ");
    std::cout<<argv[1]<<" "<<sixes<<" "<<hexes<<" "<<expected.size()<<"\n";
}
