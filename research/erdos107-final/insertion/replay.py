"""Replay the fixed-chart whole-plane insertion screen on explicit integer seeds."""
import argparse
from fractions import Fraction
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
N = 32


def det(a, b, c):
    return ((a[0] * b[1] - a[1] * b[0]) * c[2]
            + (a[1] * b[2] - a[2] * b[1]) * c[0]
            + (a[2] * b[0] - a[0] * b[2]) * c[1])


def hull_count(points):
    def half(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and det(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return len(out) - 1
    # All z values are positive. This is the ordinary planar lexicographic order.
    ordered = sorted(points, key=lambda p: (Fraction(p[0],p[2]), Fraction(p[1],p[2])))
    return half(ordered) + half(reversed(ordered))


def audit_candidate(points):
    if len(points)!=33 or any(not det(*q) for q in combinations(points,3)):
        raise ValueError('invalid general-position candidate')
    # For each quadruple use the exact planar convex hull independently of
    # the C++ visibility test. A set is convex if and only if every four are.
    bad = {q for q in combinations(range(33),4) if hull_count([points[i] for i in q]) != 4}
    visited = 0
    for q in combinations(range(33),7):
        visited += 1
        if all(sub not in bad for sub in combinations(q,4)):
            if hull_count([points[i] for i in q]) != 7:
                raise ValueError('four-set test disagreed with the seven-point hull')
            return {'checked_sevens':visited,'witness':q}
    if visited!=4_272_048:
        raise ValueError('incorrect seven-set count')
    return {'checked_sevens':visited,'witness':None}


def screen(binary, seed):
    ys=seed['heights']
    if len(ys)!=N or any(type(v) is not int for v in ys):
        raise ValueError(f'invalid heights in {seed["name"]}')
    points=[(i,y,1) for i,y in enumerate(ys)]
    determinants=[abs(det(*p)) for p in combinations(points,3)]
    if not min(determinants):
        raise ValueError(f'nonuniform seed {seed["name"]}')
    lines=[(ys[i]-ys[j], j-i, i*ys[j]-j*ys[i]) for i,j in combinations(range(N),2)]
    a,b,c=(max(abs(line[i]) for line in lines) for i in range(3))
    result={'name':seed['name'],'minimum_abs_source_determinant':min(determinants),
            'maximum_abs_source_determinant':max(determinants),
            'maximum_abs_line_coefficients':[a,b,c],
            'upper_bound_rational_sort_product':(2*a*b)*(2*b*c)}
    run=subprocess.run([binary],input=' '.join(map(str,ys))+'\n',text=True,
                       capture_output=True,check=True)
    if run.stderr:
        raise ValueError(f'{seed["name"]}: {run.stderr}')
    for line in run.stdout.splitlines():
        key,*values=line.split()
        values=list(map(int,values))
        if key=='existing':
            (mask,)=values
            witness=[i for i in range(N) if mask>>i&1]
            if len(witness)!=7 or hull_count([points[i] for i in witness])!=7:
                raise ValueError(f'invalid old heptagon in {seed["name"]}')
            result.update(status='existing_seven',old_witness=witness)
        elif key=='candidate':
            result['candidate_homogeneous']=values
            result['candidate_audit']=audit_candidate(points+[tuple(values)])
            if result['candidate_audit']['witness'] is not None:
                raise ValueError(f'sweep left a false candidate in {seed["name"]}')
        elif key=='summary':
            hexagons,probes,scans,witnesses,complete=values
            if not complete and 'candidate_audit' not in result:
                raise ValueError('missing candidate')
            result.update(status='all_insertions_excluded' if complete else 'verified_counterexample',
                          convex_hexagons=hexagons,edge_side_probes=probes,
                          full_hexagon_scans=scans,distinct_hexagons_used=witnesses)
        else:
            raise ValueError(f'unexpected solver output {key}')
    if 'status' not in result:raise ValueError('no verdict')
    return result


def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--seeds',type=Path,default=HERE.parent/'seeds.json')
    arg.add_argument('--output',type=Path)
    args=arg.parse_args()
    payload=args.seeds.read_bytes()
    seeds=json.loads(payload)['seeds']
    if not seeds or len({row['name'] for row in seeds})!=len(seeds):
        raise ValueError('seeds must have distinct names')
    # Keep the temporary binary and all compiler scratch inside the chosen workspace.
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        env={**os.environ,'TMPDIR':td}
        binary=Path(td)/'sweep'
        subprocess.run([env.get('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra',
                        '-fsanitize=undefined','-fno-sanitize-recover=all',str(HERE/'sweep.cpp'),
                        '-lgmpxx','-lgmp','-o',binary],env=env,check=True)
        results=[screen(binary,row) for row in seeds]
    report={'input_sha256':hashlib.sha256(payload).hexdigest(),
            'source_sha256':hashlib.sha256((HERE/'sweep.cpp').read_bytes()).hexdigest(),
            'integer_arithmetic':'GMP, with undefined-behavior sanitizer',
            'records':results}
    text=json.dumps(report,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    else:print(text,end='')


if __name__=='__main__':
    main()
