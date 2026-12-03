"""A six-core Valtr construction using Baek–Balko §6.1, with exact integer audit."""
from itertools import combinations
from pathlib import Path
import json

# The recursive separation is adapted from the earlier 107 fixed-grid seed builder.
def merge(left,right,high):
    """Arrange all cross slopes above the two internal families (or below both)."""
    if not high:
        return [-v for v in merge([-v for v in left],[-v for v in right],True)]
    k=len(left)
    # A common integer vertical shift changes each mixed determinant monotonically.
    bound=0
    for a,b in combinations(range(k),2):
        for j,y in enumerate(right,k):
            bound=max(bound,left[a]-y+(left[b]-left[a])*(j-a)//(b-a)+1)
    for a,b in combinations(range(len(right)),2):
        for i,y in enumerate(left):
            bound=max(bound,y-right[a]+(right[b]-right[a])*(k+a-i)//(b-a)+1)
    heights=left+[bound+y for y in right]
    slope=round((heights[-1]-heights[0])/(len(heights)-1))
    return [y-slope*i for i,y in enumerate(heights)]

def cluster(cap, cup):
    if min(cap, cup) == 2:
        return [0]
    return merge(cluster(cap, cup-1), cluster(cap-1, cup), True)

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1]) - (c[0]-a[0])*(b[1]-a[1])

def construct(centers):
    scale = 1_000_000
    points = []
    for i,h in enumerate(centers):
        ys = cluster(7-i,2+i)
        for j,y in enumerate(ys):
            points.append((i*scale+20*j+y,h*scale-1000*j))
    return sorted(points)

def analyze(points, enumerate_all=False):
    turns = {t:area(*(points[i] for i in t)) for t in combinations(range(len(points)),3)}
    assert all(turns.values())
    convex = set(t for t in combinations(range(len(points)),4)
                 if sum(turns[u]<0 for u in combinations(t,3))%2==0)
    if not enumerate_all:
        return len(convex)
    current = list(convex)
    counts = {4:len(current)}
    for size in (5,6,7):
        current = [t+(i,) for t in current for i in range(t[-1]+1,len(points))
                   if all(sub+(i,) in convex for sub in combinations(t,3))]
        counts[size] = len(current)
    return counts

if __name__ == "__main__":
    center_y = [0,1,6,-4,9,-7]
    points = construct(center_y)
    count = analyze(points,True)
    root = Path(__file__).resolve().parent
    source = json.loads((root/'compact.json').read_text())
    compact = source['points']
    assert len(points)==len(compact)==32 and count[7]==0
    assert count=={int(k):v for k,v in source['convex_counts'].items()}
    assert all((area(*(points[i] for i in triple))>0)==(area(*(compact[i] for i in triple))>0)
               for triple in combinations(range(32),3))
    print(json.dumps(dict(center_y=center_y, points=points, convex_counts=count, compact_orientations_checked=4960),indent=2))
