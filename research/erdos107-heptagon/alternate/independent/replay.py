"""Replay the two independent projective verifiers, with UBSan, on an alternate seed."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bound_check(ys):
    lines = [(ys[i]-ys[j],j-i,i*ys[j]-j*ys[i])
             for i,j in itertools.combinations(range(len(ys)),2)]
    max_line = max(abs(c) for l in lines for c in l)
    max_vertex = max(abs(a[(k+1)%3]*b[(k+2)%3]-a[(k+2)%3]*b[(k+1)%3])
                     for a,b in itertools.combinations(lines,2) for k in range(3))
    max_tangent_dot_bound = 6*max_line**2*max_vertex
    if max_vertex >= 2**63 or max_tangent_dot_bound >= 2**127:
        raise ValueError('integer range exceeds checked implementation')
    return {'max_abs_line_coordinate':max_line,'max_abs_unnormalized_vertex_coordinate':max_vertex,
            'conservative_tangent_test_bound':max_tangent_dot_bound}


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('original_source_dir',type=Path)
    arg.add_argument('--output',type=Path,default=Path('receipt.json'))
    args=arg.parse_args()
    local=Path(__file__).resolve().parent
    seed=(local/'seed.json').read_bytes()
    ys=json.loads(seed)
    if len(ys)!=33 or any(type(y) is not int for y in ys):
        raise ValueError('expected 33 integer heights')
    bounds=bound_check(ys)
    hashes={}
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        for name in ('atlas.cpp','sectors.cpp'):
            raw=(args.original_source_dir/name).read_bytes()
            hashes[name]=digest(raw)
            source=raw.decode()
            if name=='sectors.cpp':
                source,n=re.subn(r'constexpr int y\[N\]=\{[^}]*\};',
                                  'constexpr int y[N]={'+','.join(map(str,ys))+'};',source)
                if n!=1:raise ValueError('source coordinate declaration changed')
                # Avoid narrowing a high-order tangent cross product: evaluate
                # its scalar triple product as (line[j] cross line[i]) dot v.
                old='                Vec tangent=cross(lines[i],v);'
                old2='                        W d=dot(lines[j],tangent);'
                if source.count(old)!=1 or source.count(old2)!=1:
                    raise ValueError('sector verifier source changed')
                source=source.replace(old,'').replace(old2,'                        W d=dot(cross(lines[j],lines[i]),v);')
            (tmp/name).write_text(source)
        for name in ('atlas','sectors'):
            subprocess.run(['c++','-O2','-std=c++17','-fsanitize=undefined',
                            '-fno-sanitize-recover=undefined','-Wall','-Wextra',
                            str(tmp/(name+'.cpp')),'-o',str(tmp/name)],check=True)
        atlas=subprocess.run([str(tmp/'atlas')],text=True,capture_output=True,check=True)
        print(atlas.stderr.strip(),flush=True)
        rows=[]
        for line in atlas.stdout.splitlines():
            a,m=line.split()
            s=subprocess.run([str(tmp/'sectors'),a,m],text=True,capture_output=True,check=True)
            if s.stderr:raise ValueError(f'unexpected checker stderr for {(a,m)}: {s.stderr}')
            print(s.stdout.strip(),flush=True)
            t=s.stdout.split()
            rows.append({'deleted':int(t[0]),'chart_mask':int(t[1]),
                         **{t[i]:int(t[i+1]) for i in range(2,len(t),2)}})
        if any(r['uncovered'] for r in rows):raise ValueError('uncovered insertion')
        report={'seed_sha256':digest(seed),'original_source_sha256':hashes,
                'arithmetic':bounds,'sanitizer':'undefined; abort on first report',
                'atlas':atlas.stderr.strip(),'backgrounds':rows,
                'total_sector_probes':sum(r['tested'] for r in rows),
                'total_infeasible':sum(r['infeasible'] for r in rows),
                'total_uncovered':sum(r['uncovered'] for r in rows)}
        args.output.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    main()
