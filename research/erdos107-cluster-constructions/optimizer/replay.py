"""Rebuild the two C++17 programs and audit their output, including optimal witnesses."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

def receipt(n, path):
    formal, realized = Counter(), Counter()
    terminal = profiles = 0
    digest = sha256()
    for raw in path.read_bytes().splitlines(keepends=True):
        digest.update(raw)
        key, *rest = raw.split()
        total, real, optimum, leaves, *xy = map(int, rest)
        x, y = xy[:n], xy[n:]
        assert len(y) == n
        pairs = [(i,j) for i in range(n) for j in range(i+1,n)]
        capacity = {ij:6-int(chr(v)) for ij,v in zip(pairs,key,strict=True)}
        if optimum >= 0:
            assert all(a>=0 and b>=0 and a+b<=6 for a,b in zip(x,y))
            assert all(x[i]+y[j]<=c for (i,j),c in capacity.items())
            F = lambda t:sum(comb(5,k) for k in range(t+1))
            assert optimum == F(x[0])+F(y[-1])+sum(comb(x[i]+y[i],x[i]) for i in range(1,n-1))
        else:
            assert min(capacity.values())<0 and leaves==0
        formal[optimum] += total
        realized[optimum] += real
        terminal += leaves
        profiles += 1
    return dict(centers=n,profiles=profiles,formal_tables=sum(formal.values()),real_tables=sum(realized.values()),formal_by_score=dict(sorted(formal.items())),real_by_score=dict(sorted(realized.items())),terminal_weight_choices=terminal,score_rows_sha256=digest.hexdigest())

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--existing',action='store_true',help='Read local score tables already emitted by optimize.cpp')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        if not args.existing:
            for name in ('census','optimize'):
                subprocess.run(['c++','-O3','-std=c++17',str(ROOT/(name+'.cpp')),'-o',str(work/name)],check=True)
        results=[]
        for n in range(2,9):
            if not args.existing:
                with (ROOT/'nonreal8.txt').open() as blocked, (work/'profile').open('w') as out:
                    subprocess.run([str(work/'census'),str(n)],stdin=blocked,stdout=out,check=True)
                with (work/'profile').open() as profiles, (work/'scores').open('w') as out:
                    subprocess.run([str(work/'optimize'),str(n)],stdin=profiles,stdout=out,check=True)
            results.append(receipt(n, ROOT/f'scores-{n}.txt' if args.existing else work/'scores'))
        print(json.dumps(results,indent=2))

if __name__=='__main__':
    main()
