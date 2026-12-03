"""Replay the exact full-plane insertion sweep at all seven relevant deletions."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
WITNESS=[10,11,12,13,14,15,32]
def check(test,message):
    if not test:raise ValueError(message)
def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--points',type=Path,default=HERE/'compact.points')
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    source=args.points.read_bytes()
    points=[tuple(map(int,line.split())) for line in source.splitlines()]
    check(len(points)==len(set(x for x,y in points))==33,'expected 33 distinct abscissas')
    check(all(det(*q)!=0 for q in combinations(points,3)),'collinear input')
    result={}
    with tempfile.TemporaryDirectory() as directory:
        binary=Path(directory)/'sweep'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'sweep.cpp'),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
        for i in WITNESS:
            fixed=sorted(p for j,p in enumerate(points) if j!=i)
            proc=subprocess.run([str(binary)],input=''.join(f'{x} {y}\n' for x,y in fixed),capture_output=True,text=True,check=True)
            raw={};hist={}
            for line in proc.stdout.splitlines():
                key,*vals=line.split();nums=list(map(int,vals))
                if key=='vertices':
                    m,k=nums;hist[m]=k
                elif key=='cells':raw['distinct_cells'],=nums
                elif key=='summary':
                    n,visits,scans,used,done=nums
                    check(done==1,'counterexample or interrupted sweep: '+proc.stdout)
                    raw.update(convex_hexagons=n,edge_side_visits=visits,full_scans=scans,cover_hexagons_used=used)
                else:raise ValueError('unexpected result: '+line)
            check(len(fixed)==32 and raw.get('distinct_cells',0)>0,'missing sweep result')
            check(hist.get(31)==32,'unexpected seed multiplicity')
            a=496
            pairs=sum(k*m*(m-1)//2 for m,k in hist.items())
            parallel=a*(a-1)//2-pairs
            slopes=Counter()
            from math import gcd
            for (x0,y0),(x1,y1) in combinations(fixed,2):
                dx,dy=x1-x0,y1-y0;g=gcd(dx,dy);slopes[dx//g,dy//g]+=1
            check(parallel==sum(k*(k-1)//2 for k in slopes.values()),'intersection count mismatch')
            check(raw['distinct_cells']==1+a+sum((m-1)*k for m,k in hist.items()),'cell count mismatch')
            check(raw['edge_side_visits']==2*(a+sum(m*k for m,k in hist.items())),'edge count mismatch')
            raw.update(vertex_count_by_incident_lines=hist,parallel_line_pairs=parallel)
            result[i]=raw
            print(i,raw['distinct_cells'],raw['edge_side_visits'],raw['convex_hexagons'],flush=True)
    receipt={'input_sha256':sha256(source).hexdigest(),'sweep_source_sha256':sha256((HERE/'sweep.cpp').read_bytes()).hexdigest(),'n':33,'mobile_labels':WITNESS,'fixed_pair_lines_per_deletion':496,'input_general_position_triples':5456,'results':result,'distinct_cells_across_seven_arrangements':sum(r['distinct_cells'] for r in result.values()),'edge_side_visits':sum(r['edge_side_visits'] for r in result.values())}
    if args.out:args.out.write_text(json.dumps(receipt,indent=2)+'\n')
if __name__=='__main__':main()
