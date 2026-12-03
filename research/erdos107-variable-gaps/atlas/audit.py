"""Check all packet masks, every integer witness, and positive dependency certificates."""
import argparse
from functools import cache
from itertools import combinations, permutations
import json
from math import gcd
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TRIPLES = list(combinations(range(6), 3))
PACKETS = [tuple(TRIPLES.index(t) for t in combinations(q, 3))
           for q in combinations(range(6), 4)]

def packet_codes():
    active = [0]
    for k in range(20):
        tests = [packet for packet in PACKETS if max(packet) == k]
        def valid(p):
            for a,b,c,d in tests:
                signs = tuple((p >> i) & 1 for i in (a,b,c,d))
                if sum(u != v for u,v in zip(signs,signs[1:])) > 1:
                    return False
            return True
        active = [p + bit*(1<<k) for p in active for bit in (0,1) if valid(p+bit*(1<<k))]
    assert len(active) == len(set(active)) == 908
    return set(active)

def orientation_code(x,y):
    code = 0
    for bit,(i,j,k) in enumerate(TRIPLES):
        area = (x[j]-x[i])*(y[k]-y[i])-(x[k]-x[i])*(y[j]-y[i])
        assert area
        if area > 0:
            code += 1 << bit
    return code

def area_rows(x):
    rows = []
    for i,j,k in TRIPLES:
        row=[0]*6
        row[i],row[j],row[k]=x[k]-x[j], x[i]-x[k], x[j]-x[i]
        rows.append(row)
    return rows

def determinant4(rows):
    result=0
    for p in permutations(range(4)):
        term=(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        for j in range(4):
            term *= rows[j][p[j]]
        result += term
    return result

def dependencies(grid, missing):
    rows = area_rows(grid)
    @cache
    def det(indices):
        return determinant4([rows[i][1:5] for i in indices])
    output={}
    for indices in combinations(range(20),5):
        co = [(-1)**i * det(indices[:i]+indices[i+1:]) for i in range(5)]
        if not any(co):
            continue
        divisor = gcd(*co)
        items = [(j,c//divisor) for j,c in zip(indices,co) if c]
        for p in list(missing-output.keys()):
            signed = [c*(1 if p>>j&1 else -1) for j,c in items]
            if min(signed)>0 or max(signed)<0:
                output[p]=[(j,abs(c)) for j,c in items]
        if len(output) == len(missing):
            break
    assert set(output)==missing
    for p,items in output.items():
        for i in range(6):
            assert sum(c*(1 if p>>j&1 else -1)*rows[j][i] for j,c in items)==0
        assert items and all(c > 0 for j,c in items)
    return output

def read_samples(exe, grid):
    raw=subprocess.check_output([exe,*map(str,grid)],text=True)
    samples={}
    for line in raw.splitlines():
        p,*y=map(int,line.split())
        assert orientation_code(grid,[0,*y,0])==p
        samples[p]=y
    return samples

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--counts',action='store_true',help='recompute and independently certify the grid counts')
    args=p.parse_args()
    universe=packet_codes()
    data=json.loads((ROOT/'two.json').read_text())
    assert set(map(int,data['witnesses']))==universe
    assert data['grids']==[[0,3,4,5,8,10],[0,4,5,6,7,15]]
    for code,(g,*interior) in data['witnesses'].items():
        assert len(interior)==4
        assert orientation_code(data['grids'][g],[0,*interior,0])==int(code)
    print('Verified all 908 packet masks and all 18,160 strict integer orientations.')
    if not args.counts:
        return
    output=[]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'discover'
        subprocess.run(['c++','-std=c++17','-O3',ROOT/'discovery.cpp','-o',exe],check=True)
        for grid in [list(range(6)),*data['grids']]:
            samples=read_samples(exe,grid)
            assert set(samples)<=universe
            dual=dependencies(grid,universe-samples.keys())
            output.append({'grid':grid,'realized':len(samples),'excluded':len(dual),
                           'positive_dependences':dual})
            print('grid',grid,'realized',len(samples),'refuted',len(dual))
    serialized = json.dumps(output,indent=2)+'\n'
    receipt=ROOT/'grid-audit.json'
    if receipt.exists():
        assert json.loads(receipt.read_text())==json.loads(serialized)
    else:
        receipt.write_text(serialized)

if __name__=='__main__':
    main()
