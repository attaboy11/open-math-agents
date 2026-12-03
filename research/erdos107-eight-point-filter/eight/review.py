"""Independently check five-label pivot signs and the terminal-sentinel specialization."""
from itertools import combinations
from pathlib import Path
import argparse
import json

FIVE = tuple(combinations(range(5), 3))
QUADS = tuple(combinations(range(5), 4))

def sign(signs, t):
    perm = sum(a>b for i,a in enumerate(t) for b in t[i+1:])
    return (-1 if perm%2 else 1)*signs[tuple(sorted(t))]

def verify_five():
    patterns = 0
    tests = 0
    for code in range(1024):
        signs={t:1 if code>>i&1 else -1 for i,t in enumerate(FIVE)}
        if any(sum(u!=v for u,v in zip(pkt,pkt[1:]))>1
               for q in QUADS for pkt in [[signs[t] for t in combinations(q,3)]]):
            continue
        patterns += 1
        for p in range(5):
            a,b,c,d=(j for j in range(5) if j!=p)
            terms=(sign(signs,(p,a,b))*sign(signs,(p,c,d)),
                   -sign(signs,(p,a,c))*sign(signs,(p,b,d)),
                   sign(signs,(p,a,d))*sign(signs,(p,b,c)))
            assert set(terms)=={-1,1}
            tests += 1
    assert patterns==62 and tests==310
    return {'valid_five':patterns,'pivot_checks':tests}

def verify_sentinel(path,projected):
    triples=list(combinations(range(9),3))
    rows=[line.split()[0] for line in path.read_text().splitlines()]
    assert len(rows)==len(set(rows))==7464
    exact={''.join(s for t,s in zip(triples,row,strict=True) if 8 not in t) for row in rows
           if all(s=='+' for t,s in zip(triples,row,strict=True) if 8 in t)}
    published=json.loads(projected.read_text())['tables']
    assert len(published)==len(set(published))==len(exact)==96 and set(published)==exact
    return {'rank_three_ringel_presentations':len(rows),'terminal_positive':len(exact)}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--nine',type=Path,default=Path(__file__).resolve().parents[1]/'orbits/tables.txt')
    ap.add_argument('--eight',type=Path,default=Path(__file__).with_name('eight-rules.json'))
    args=ap.parse_args()
    print(json.dumps(verify_five()|verify_sentinel(args.nine,args.eight),sort_keys=True))
