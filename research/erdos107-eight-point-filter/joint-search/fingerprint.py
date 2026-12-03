"""Compare all unlabeled 31-point subconfigurations by convex four- and five-subset counts."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
H={10,11,12,13,14,15,32}
pair=list(combinations(range(33),2))
def degrees(name):
    p=[tuple(map(int,row.split())) for row in Path(name).read_text().splitlines()]
    def side(i,j,k):
        (a,b),(c,d),(e,f)=p[i],p[j],p[k];return (c-a)*(f-b)>(e-a)*(d-b)
    s={t: side(*t) for t in combinations(range(33),3)}
    q={t for t in combinations(range(33),4) if sum((s[t[1:]],not s[t[0],t[2],t[3]],s[t[0],t[1],t[3]],not s[t[:3]]))==2}
    penta=[t for t in combinations(range(33),5) if all(u in q for u in combinations(t,4))]
    def f(tab):
        single=Counter(i for a in tab for i in a);double=Counter(b for a in tab for b in combinations(a,2));return [len(tab)-single[i]-single[j]+double[i,j] for i,j in pair]
    return dict(zip(pair,zip(f(q),f(penta))))
old=degrees('source.points');new=degrees('best.points')
old={k:v for k,v in old.items() if set(k)&H}
possible=[(list(k),list(j)) for k,seq in old.items() for j,t in new.items() if t==seq]
print(json.dumps(dict(old_nontrivial_backgrounds=len(old),target_subsets=len(new),invariant_matches=possible),indent=2))
