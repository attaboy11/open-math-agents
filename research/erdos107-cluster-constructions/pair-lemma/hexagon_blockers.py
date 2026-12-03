"""Find centers that cannot be split into a tiny pair by using only hexagons."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from collections import deque
import json

def area(p, q, r):
    return (q[0]-p[0]) * (r[1]-p[1]) - (q[1]-p[1]) * (r[0]-p[0])

def hull(points, labels):
    labels = sorted(labels, key=lambda a: points[a])
    def half(seq):
        stack = []
        for k in seq:
            while len(stack)>1 and area(points[stack[-2]],points[stack[-1]],points[k])<=0:
                stack.pop()
            stack.append(k)
        return stack[:-1]
    return half(labels) + half(reversed(labels))

def cover(options, full):
    # Identical test masks need only one supporting hexagon. A mask contained
    # in another mask cannot shorten a cover with minimum cardinality.
    masks = sorted(options, key=int.bit_count, reverse=True)
    useful = []
    for m in masks:
        if m and not any(m&u==m for u in useful):
            useful.append(m)
    if not useful:
        return None
    union=0
    for m in useful:
        union |= m
    if union!=full:
        return None
    parents={0:None}
    queue=deque([0])
    while queue:
        s=queue.popleft()
        if s==full:
            sol=[]
            while parents[s] is not None:
                prev,m=parents[s]
                sol.append(options[m])
                s=prev
            return sol
        for m in useful:
            new=s|m
            if new not in parents:
                parents[new]=(s,m)
                queue.append(new)

def certify(case):
    pts=case['points'];n=len(pts)
    assert all(area(pts[i],pts[j],pts[k])!=0 for i,j,k in combinations(range(n),3))
    signs=[[[area(pts[i],pts[j],pts[k]) for k in range(n)] for j in range(n)] for i in range(n)]
    masks=[{} for i in range(n)]
    num_hexagons=0
    for labels in combinations(range(n),6):
        H=hull(pts,labels)
        if len(H)!=6:
            continue
        num_hexagons += 1
        for j,i in enumerate(H):
            left,right=H[j-1],H[(j+1)%6]
            blocked=sum(1<<k for k in range(n) if signs[i][k][left]*signs[i][k][right]>0)
            masks[i].setdefault(blocked,H)
    bad=[]
    for i in range(n):
        selection=cover(masks[i],((1<<n)-1)^(1<<i))
        if selection:
            bad.append({'center':i,'hexagons':selection})
    return {'name':case['name'],'convex_hexagons':num_hexagons,'required_singletons':bad}

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('centers',type=Path)
    p.add_argument('result',type=Path)
    a=p.parse_args();cases = json.loads(a.centers.read_text())
    out=[certify(c)for c in cases]
    a.result.write_text(json.dumps(out,indent=2)+'\n')
    from collections import Counter
    print('number of required singleton centers and count of backgrounds:',dict(sorted(Counter(len(x['required_singletons'])for x in out).items())))
    examples=[(p['name'],[(w['center'],len(w['hexagons']))for w in p['required_singletons']])for p in out if len(p['required_singletons'])>=2]
    print('backgrounds blocked at 33 by only six-center polygons:',len(examples),'of',len(out))
    print('example:',examples[:1])
