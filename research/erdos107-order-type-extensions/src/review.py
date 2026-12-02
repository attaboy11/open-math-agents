"""Check exact generic projection chambers independently from the C++ verifier."""
import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def label_det(points):
    n=len(points)
    return {(a,b,c):orient(points[a],points[b],points[c]) for a,b,c in itertools.permutations(range(n),3)}

def closed_masks(order,det,by_height=False,height=None):
    n=len(order)
    reach=[1<<i for i in range(n)]
    for i,j,k in itertools.combinations(order,3):
        if det[i,j,k]>0:
            reach[j]|=1<<i|1<<k
        else:
            reach[i]|=1<<j
            reach[k]|=1<<j
    for pivot,neighbors in enumerate(reach):
        for u,flags in enumerate(reach):
            if flags>>pivot & 1: reach[u]|=neighbors
    if not by_height:return tuple(reach)
    for lev in sorted(set(height))[:-1]:
        upper=sum(1<<i for i in range(n) if height[i]>lev)
        if all(upper&r==r for i,r in enumerate(reach) if upper>>i&1):return True
    return False

def audit(file):
    p=[tuple(map(int,line.split())) for line in file.read_text().splitlines()]
    det=label_det(p)
    assert set(det.values()).isdisjoint({0})
    walls=set();infinity_wall=False
    for (x,y),(xx,yy) in itertools.combinations(p,2):
        if y==yy:infinity_wall=True
        else:walls.add(Fraction(x-xx,yy-y))
    walls=sorted(walls)
    test=[(a+b)/2 for a,b in itertools.pairwise(walls)]+[walls[0]-1]
    if infinity_wall:test.append(walls[-1]+1)
    split=0
    for s in test:
        h=[s.denominator*x+s.numerator*y for x,y in p]
        assert len(set(h))==len(p)
        order=sorted(range(len(p)),key=h.__getitem__)
        reach=closed_masks(order,det)
        split+=min(r.bit_count() for r in reach)<len(p)
    return {'source':file.name,'sha256':hashlib.sha256(file.read_bytes()).hexdigest(),'points':len(p),'distinct_pair_directions':len(test),'oriented_chambers':2*len(test),'chambers_passing_secant_test':2*split}

def counterexample():
    points=[(0,0),(1,2),(2,3),(3,5)]
    det=label_det(points)
    reach=closed_masks(range(4),det)
    assert min(r.bit_count() for r in reach)<4
    assert not closed_masks(range(4),det,True,[p[1] for p in points])
    return {'points':points,'reachable_masks':reach}
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('files',nargs='*',type=Path)
    parser.add_argument('--counterexample',action='store_true')
    arg=parser.parse_args()
    if arg.counterexample:print(json.dumps(counterexample()))
    if arg.files:print(json.dumps([audit(f) for f in arg.files],indent=2))
