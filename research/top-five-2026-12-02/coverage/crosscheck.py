"""Cross-check the bounded matches using coordinates and a consecutive-triple prefilter."""
import argparse
from itertools import combinations
import json
from pathlib import Path

def signs(points, *, consecutive):
    triples = zip(points,points[1:],points[2:]) if consecutive else combinations(points,3)
    bits = []
    for (x,y),(u,v),(s,t) in triples:
        # Homogeneous determinant, independently evaluated on the ordered coordinates.
        determinant = x*(v-t) + u*(t-y) + s*(y-v)
        if not determinant:
            raise ValueError('three collinear points')
        bits.append(determinant>0)
    return tuple(bits)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('point_directory', type=Path)
    ap.add_argument('receipt', type=Path)
    ap.add_argument('output', type=Path)
    args = ap.parse_args()
    manifest = json.loads(args.receipt.read_text())
    points = {p.stem:[tuple(map(int,l.split())) for l in p.read_text().splitlines()]
              for p in sorted(args.point_directory.glob('*.points'))}
    core = [p for i,p in enumerate(points['walk-1']) if i not in [0,15,31]]
    short = signs(core,consecutive=True)
    long = signs(core,consecutive=False)
    report = []
    for entry in manifest['cases']:
        name=entry['background']
        shape=points[name]
        maps=[]
        shortlisted=0
        for deleted in combinations(range(32),3):
            remaining=[p for i,p in enumerate(shape) if i not in deleted]
            for ordering,q in [('increasing',remaining),('decreasing',remaining[::-1])]:
                seed = signs(q,consecutive=True)
                if seed==short:
                    expected,sign=long,1
                elif all(a!=b for a,b in zip(seed,short)):
                    expected,sign=tuple(not a for a in long),-1
                else:
                    continue
                shortlisted+=1
                if signs(q,consecutive=False)==expected:
                    maps.append({'deleted':list(deleted),'label_order':ordering,'global_sign':sign})
        if maps!=entry['hits']:
            raise ValueError(f'checkers disagree on {name}')
        report.append({'background':name,'ordered_subsets':9920,'passing_27_consecutive_signs':shortlisted,
                       'passing_all_3654_signs':len(maps)})
    args.output.write_text(json.dumps({'independent_crosscheck_agrees':True,'inputs':report},indent=2)+'\n')
    print('All sixteen agree;',sum(r['passing_27_consecutive_signs'] for r in report),
          'ordered subsets passed the independent prefilter.')

if __name__=='__main__':
    main()
