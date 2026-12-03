"""Specialize each proven nine-label exclusion by inserting a high or low point."""
from itertools import combinations
from pathlib import Path
import argparse
import json
import hashlib
HERE=Path(__file__).resolve().parent

def specialize(rule, slot, high):
    small=list(combinations(range(8),3))
    ids={t:i for i,t in enumerate(small,1)}
    nine=list(combinations(range(9),3))
    out=[]
    for v in rule['required']:
        t=nine[abs(v)-1]
        if slot in t:
            # A high point contributes a positive sign when it is the first
            # or last vertex and negative when it is the middle vertex.
            if ((t.index(slot)!=1)==high)!=(v>0):return
        else:
            u=tuple(i-(i>slot) for i in t)
            out.append((1 if v>0 else -1)*ids[u])
    return tuple(sorted(out,key=abs))

def project_table(s,slot,high):
    out=[]
    for c,t in zip(s,combinations(range(9),3),strict=True):
        if slot not in t:out.append(c)
        elif ((t.index(slot)!=1)==high)!=(c=='+'):return
    return ''.join(out)

def main():
    p=argparse.ArgumentParser();p.add_argument('portfolio',type=Path);p.add_argument('previous',type=Path);p.add_argument('tables',type=Path)
    args=p.parse_args()
    rules=json.loads(args.portfolio.read_text())['rules'];old=json.loads(args.previous.read_text())['rules']
    rows=[x.split()[0] for x in args.tables.read_text().splitlines()]
    cases={};pool={};words=set()
    for slot in range(9):
        for high in (True,False):
            tag=str(slot)+('H' if high else 'L')
            projected={small for s in rows if (small:=project_table(s,slot,high)) is not None}
            cases[tag]=len(projected);words.update(projected)
            for family,rr in [('old',old),('new',rules)]:
                for i,r in enumerate(rr):
                    if (c:=specialize(r,slot,high)) is not None:
                        pool.setdefault(c,dict(slot=slot,high=high,family=family,rule=i))
    W=sorted(words)
    def valid(word,required):return all((word[abs(v)-1]=='+')==(v>0) for v in required)
    hits={r:{i for i,s in enumerate(W) if valid(s,r)} for r in pool}
    best=[];remaining=set(range(len(W)))
    while remaining:
        r=min(pool,key=lambda r:(-len(remaining&hits[r]),len(r),tuple(r)))
        covered=remaining&hits[r]
        assert covered
        best.append(dict(required=r,certificate=pool[r],witnesses=sorted(hits[r])))
        remaining-=covered
    data=dict(tables=W,rules=best,counts_by_insertion=cases,candidate_clauses=len(pool),widths=sorted({len(r) for r in pool}),nine_clause_file_sha256=hashlib.sha256(args.portfolio.read_bytes()).hexdigest())
    (HERE/'eight-rules.json').write_text(json.dumps(data,indent=2)+'\n')
    print('words',len(words),'rules available',len(pool),'selected',len(best),'widths',sorted(len(r['required']) for r in best),'counts',set(cases.values()))
if __name__=='__main__':main()
