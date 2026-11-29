"""Small exact checks for coverage, uncovered cells, degeneracy and direct enumeration."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
from verify import Family,clip,cross,dot,orient,remove

P=[(i,i*i) for i in range(7)]
f=Family({'points':P,'moving':[],'witnesses':[list(range(7))]})
assert f.verify()['status']=='covers_every_general_position_translation'
assert f.direct(0,0)['heptagon']==list(range(7))
bad=Family({'points':P,'moving':[],'witnesses':[list(reversed(range(7)))]}).verify()
assert bad['status']=='uncovered_general_position_translation' and bad['direct_hull_check']['heptagon']
no=Family({'points':P[:-1]+[(Q(21,10),Q(8137,1000))],'moving':[],'witnesses':[]})
assert no.direct(0,0)['general_position'] and no.direct(0,0)['heptagon'] is None
bad=Family({'points':P[:-1]+[P[0]],'moving':[],'witnesses':[]}).verify()
assert bad['status']=='family_has_no_general_position_placement'
moved=Family({'points':P,'moving':[0,2,3,6],'witnesses':[]})
for u,v in [(Q(1,3),Q(-7,4)),(Q(15,4),Q(323,15)),(Q(-2031583),Q(123497))]:
    d=u.denominator*v.denominator
    point=(int(d*u),int(d*v),d);coords=moved.translated(u,v)
    for ids in combinations(range(7),3):
        a=dot(moved.lines[ids],point)
        b=orient(*(coords[i] for i in ids))
        assert (a>0)==(b>0) and (a<0)==(b<0)
square=[(-4,-4,1),(4,-4,1),(4,4,1),(-4,4,1)]
remaining=remove(square,[(1,0,0)])
assert not [p for c in remaining for p in remove(c,[(-1,0,0)])]
pointed=clip(clip(square,(2,0,-3)),(-3,0,5))
assert pointed and all(dot((2,0,-3),p)>=0 and dot((-3,0,5),p)>=0 for p in pointed)
print('All small exact tests passed')
