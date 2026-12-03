"""Enumerate convex subsets of the compact integer-coordinate drawing, including deletion counts."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('points',type=Path)
parser.add_argument('references',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
pts=[tuple(map(int,line.split())) for line in args.points.read_text().splitlines()]
n=len(pts)
assert n==33 and all(len(p)==2 for p in pts)
refs=json.loads(args.references.read_bytes())['entries']

def orient(a,b,c):
    (ax,ay),(bx,by),(cx,cy) = (pts[i] for i in [a,b,c])
    return (bx-ax)*(cy-ay)-(cx-ax)*(by-ay)

trips=list(combinations(range(n),3))
assert all(orient(*q)!=0 for q in trips)
# Hull monotone-chain classification of quadruples, independent of orientation parity.
def convex_four(q):
    labels=sorted(q,key=pts.__getitem__)
    def chain(seq):
        stack=[]
        for k in seq:
            while len(stack)>=2 and orient(stack[-2],stack[-1],k)<0:
                stack.pop()
            stack.append(k)
        return len(stack)-1
    return chain(labels)+chain(reversed(labels))==4

# Unlike the hull routine, the subset enumerator uses original label order throughout.
extend={t:0 for t in trips}
for a,b,c,d in combinations(range(n),4):
    if convex_four((a,b,c,d)):extend[a,b,c] |= 1<<d
total=[0]*(n+1)
perpoint=[[0]*(n+1) for _ in pts]
hepts=[]
def search(chosen,remaining):
    k=len(chosen)
    total[k]+=1
    for a in chosen:perpoint[a][k]+=1
    if k==7:hepts.append(chosen)
    while remaining:
        bit=remaining & -remaining
        remaining-=bit
        v=bit.bit_length()-1
        mask=remaining
        for a,b in combinations(chosen,2):
            mask &= extend[a,b,v]
        search(chosen+(v,),mask)
search((),(1<<n)-1)
assert len(hepts)==1 and sum(total[8:])==0
rows=[]
for v in hepts[0]:
    counts=[total[k]-perpoint[v][k] for k in range(4,8)]
    prior=[r['name'] for r in refs if counts==r['counts']]
    rows.append({'deleted':v,'counts_4_to_7':counts,'prior_equal_count_names':prior})
same=defaultdict(list)
for r in rows:same[tuple(r['counts_4_to_7'])].append(r['deleted'])
data={'points_sha256':hashlib.sha256(args.points.read_bytes()).hexdigest(),
      'comparison_sha256':hashlib.sha256(args.references.read_bytes()).hexdigest(),
      'nonzero_triples':len(trips),'whole_counts_4_to_7':total[4:8],'unique_heptagon':hepts[0],
      'prior_entries':len(refs),'prior_distinct_count_vectors':len({tuple(r['counts']) for r in refs}),
      'seven_clean_deletions':rows,'new_distinct_count_vectors':len(same),
      'new_repeated_count_vectors':[labs for labs in same.values() if len(labs)>1]}
args.output.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(data,separators=(',',':')))
