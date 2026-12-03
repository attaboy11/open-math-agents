"""Independently check center geometry and compute an explicit perturbation radius."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path
import json

def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def difference(a,b):return a[0]-b[0],a[1]-b[1]
def turn(p,i,j,k):return cross(difference(p[j],p[i]),difference(p[k],p[i]))

def margin(p,i,polygons):
    # For unit max-norm direction (1,t) or (t,1), t in [-1,1], each signed
    # cross product is affine in t. Between intersections the active function
    # in a max of minima is fixed, so an endpoint attains the minimum.
    rays=[[difference(p[j],p[i])for j in h if j!=i]for h in polygons]
    def minima(swap):
        linear = [[((y,-x)if swap else(-x,y)) for x,y in hs] for hs in rays]
        functions=set((slope*e,intercept*e) for hs in linear for slope,intercept in hs for e in [-1,1])
        cuts={Fraction(-1),Fraction(1)}
        for (a,b),(c,d) in combinations(functions,2):
            if a!=c:
                t=Fraction(d-b,a-c)
                if -1<t<1:cuts.add(t)
        def score(t):
            return max(min(e*(a*t+b)for a,b in hs)for hs in linear for e in [-1,1])
        return min(score(t)for t in cuts)
    return min(minima(False),minima(True))

def check_radial_words(p, i, polygons):
    """Enumerate all projective line states using only transversal triple signs."""
    others=[j for j in range(len(p)) if i!=j]
    anchor=others[0]
    folded={j:1 if j==anchor or turn(p,i,anchor,j)>0 else -1 for j in others}
    def order(j,k):
        if j==k:return 0
        return -1 if folded[j]*folded[k]*turn(p,i,j,k)>0 else 1
    ordered=sorted(others,key=cmp_to_key(order))
    assert ordered[0]==anchor
    assert all(order(u,v)<0 for u,v in combinations(ordered,2))
    for h in range(len(ordered)):
        for boundary in (False,True):
            sign={k:0 if boundary and q==h else folded[k]*(1 if q>h else -1)
                  for q,k in enumerate(ordered)}
            assert any(len(set(sign[k] for k in polygon if k!=i))==1 and
                       all(sign[k]!=0 for k in polygon if k!=i) for polygon in polygons)
    return 2*len(ordered)

def verify(r):
    p=r['points'];n=len(p)
    assert len(set(map(tuple,p)))==n
    signs={t:turn(p,*t)>0 for t in combinations(range(n),3)}
    assert all(turn(p,*t)!=0 for t in signs)
    # A four-set is in convex position iff its affine-circuit signs split 2+2.
    bad4=set()
    for a,b,c,d in combinations(range(n),4):
        if sum((signs[b,c,d],not signs[a,c,d],signs[a,b,d],not signs[a,b,c]))!=2:
            bad4.add((a,b,c,d))
    def convex(t):return all(q not in bad4 for q in combinations(t,4))
    six=sum(convex(t) for t in combinations(range(n),6))
    seven=sum(convex(t) for t in combinations(range(n),7))
    assert six==r['convex_hexagons'] and seven==0
    blocked=[]
    for row in r['required_singletons']:
        i,H=row['center'],row['hexagons']
        assert 0<=i<n
        for h in H:
            assert len(h)==6 and len(set(h))==6 and i in h and all(0<=j<n for j in h)
            assert convex(sorted(h))
            for a,b in zip(h,h[1:]+h[:1]):
                assert all(turn(p,a,b,j)>0 for j in h if j not in (a,b))
        m=margin(p,i,H)
        assert m>0
        states=check_radial_words(p,i,H)
        blocked.append({'radial_states':states,'local_label':i,'source_label':r['source_labels'][i],'strict_margin':str(m),'hexagons':len(H)})
    assert len({z['local_label']for z in blocked})==len(blocked)
    max_delta=max(max(v[k] for v in p)-min(v[k] for v in p)for k in (0,1))
    epsilon=min([Fraction(1,16*(max_delta+1))]+[Fraction(z['strict_margin'])/8 for z in blocked])
    assert 8*max_delta*epsilon+8*epsilon**2 < 1
    assert all(4*epsilon < Fraction(z['strict_margin']) for z in blocked)
    return dict(centers=n,hexagons=six,heptagons=seven,required_singletons=blocked,
                no_seven_upper_bound=2*n-len(blocked),max_coordinate_gap=max_delta,
                coordinate_radius=str(epsilon))

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('certificate',type=Path)
    ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    payload=json.dumps(verify(json.loads(args.certificate.read_text())),indent=2)+'\n'
    if args.out:args.out.write_text(payload)
    print(payload,end='')
