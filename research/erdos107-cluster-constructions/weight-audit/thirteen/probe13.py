"""Bounded endpoint-branch probe using inherited N<=12 and small convex-subset lemmas."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from bound import encode
from math import comb
from itertools import combinations
from sys import argv
from pathlib import Path
n=13;vs,base=encode(n,33)
for j in range(1,n-1):
    for b in range(5):
        f=sum(comb(5,h) for h in range(b+1))
        base.append((*(() if b==0 else (-vs[('x',j,b)],)),vs[('sum_at_least',j,f+1)]))
        base.append((*(() if b==0 else (-vs[('y',j,b)],)),-vs[('sum_at_least',j-1,33-f)]))
for size,m in [(5,4),(9,5)]:
    for subset in combinations(range(n),size):
        for a in range(7-m+1):
            b=7-m-a
            clause=[-vs[('x',i,a)] for i in subset[:size-m+1]] if a else []
            if b:clause.extend(-vs[('y',j,b)] for j in subset[m-1:])
            base.append(tuple(clause))
for x,y in [(0,0),(1,0),(1,1),(2,0),(2,1),(3,0)]:
    clauses=list(base)
    for side,j,val in [('x',0,x),('y',n-1,y)]:
        for b in range(1,5):
            v=vs[(side,j,b)];clauses.append((v if b<=val else -v,))
    if x==y:clauses.extend((-vs[('y',n-2,k)],vs[('x',1,k)]) for k in range(1,5))
    (Path(argv[1])/f'probe13-{x}{y}.cnf').write_text(f'p cnf {len(vs)} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
