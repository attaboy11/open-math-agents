"""Build an integer realization and check every seven-subset with exact half-plane tests."""
from doubles import directions,turn
from itertools import combinations
from pathlib import Path
from math import gcd
import argparse,json


def realize(centers,model):
    vec=[]
    for i,j in enumerate(model):
        if j is None:
            vec.append(None)
        else:
            dx,dy=directions(i,centers,'open')[j]
            g=gcd(dx,dy)
            vec.append((dx//g,dy//g))
    floor=1
    while True:
        points=[];classes=[]
        for i,(x,y) in enumerate(centers):
            points.append((floor*x,floor*y));classes.append(i)
            if vec[i]:
                a,b=vec[i]
                points.append((floor*x+a,floor*y+b));classes.append(i)
        good=True
        for i,j,k in combinations(range(len(points)),3):
            d=turn(points[i],points[j],points[k])
            a,b,c=(classes[h] for h in (i,j,k))
            if d==0 or (a<b<c and d*turn(centers[a],centers[b],centers[c])<0):
                good=False
                break
        if good: break
        floor*=2
    return points,classes,floor


def verify(pts):
    # A general-position set fails convexity exactly if it contains a triangle
    # together with a fourth point strictly inside the triangle.
    bad=set()
    for a,b,c,d in combinations(range(len(pts)),4):
        ids=(a,b,c,d)
        signs=[]
        for j in range(4):
            sub=[pts[h] for f,h in enumerate(ids) if f!=j]
            s=turn(*sub)
            assert s!=0
            signs.append((s>0)^(j%2==1))
        if sum(signs)!=2:
            bad.add(sum(1<<i for i in ids))
    from functools import lru_cache
    @lru_cache(None)
    def extend(rows):
        if len(rows)<4: return True
        if len(rows)==4: return sum(1<<i for i in rows) not in bad
        return all(extend(rows[:q]+rows[q+1:]) for q in range(len(rows)))
    hist={3:len(list(combinations(range(len(pts)),3)))}
    # Grow each convex tuple in ascending order and stop at seven.
    frontier=list(combinations(range(len(pts)),3))
    for n in range(4,8):
        frontier=[t+(j,) for t in frontier for j in range(t[-1]+1,len(pts)) if extend(t+(j,))]
        hist[n]=len(frontier)
    return hist


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path)
    p.add_argument('models',type=Path)
    p.add_argument('--select',default='walk-4-even-plus-one')
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    c=next(r for r in json.loads(a.inputs.read_text()) if r['name']==a.select)
    m=next(r for r in json.loads(a.models.read_text()) if r['name']==a.select)
    pts,classes,scale=realize(c['points'],m['model'])
    counts=verify(pts)
    print(len(pts),scale,counts)
    assert counts[7]==0
    output=dict(name=c['name'],points=pts,centers=c['points'],classes=classes,scale=scale,
                sectors=m['model'],convex_counts=counts)
    a.out.write_text(json.dumps(output,indent=1)+'\n')
