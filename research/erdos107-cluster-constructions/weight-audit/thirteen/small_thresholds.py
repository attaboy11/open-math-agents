"""Certify the small ES bounds used as optional strengthening clauses."""
from itertools import combinations, product
from pathlib import Path

def threshold(n,m):
    names={}
    rows=[]
    def v(t):
        if t not in names:names[t]=len(names)+1
        return names[t]
    for q in combinations(range(n),4):
        ids=[v(t) for t in combinations(q,3)]
        interior=v(q)
        for bits in product([0,1],repeat=4):
            forb=[(-x if bit else x) for x,bit in zip(ids,bits)]
            if sum(x!=y for x,y in zip(bits,bits[1:]))<=1:
                forb.append(interior if sum(bits)%2 else -interior)
            rows.append(forb)
    for t in combinations(range(n),m):
        rows.append([v(q) for q in combinations(t,4)])
    return f'p cnf {len(names)} {len(rows)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in rows)
if __name__=='__main__':
    from sys import argv
    for n,m in [(5,4),(9,5)]:
        (Path(argv[1])/f'small-{n}-{m}.cnf').write_text(threshold(n,m))
