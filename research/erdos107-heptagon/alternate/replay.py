"""Reuse the projective checker, with exact range checks for the alternate seed."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import os
import re
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--source',type=Path,help='path to the projective verifier directory')
opt = parser.parse_args()
src = opt.source or here.parent / 'projective'
if not (src/'geometry.hpp').exists():
    src = src/'release'
files = {
    'geometry.hpp': '8401967bef604ee34582c7d181dacf430fc9191b2982b147da83d0877331ec35',
    'charts.cpp': '0626048608b4bf26bc5f00d783cf084ca30e849a279103b2a9a707af223d4424',
    'insert.cpp': '1e88a6016e68aa363043da1fa12ab94ca26fdd052eabb46f90c3b13bf4c262cb',
}
for name, digest in files.items():
    if hashlib.sha256((src/name).read_bytes()).hexdigest() != digest:
        raise ValueError(f'wrong version of {name}')
Y = json.loads((here/'seed.json').read_text())
if len(Y) != 33 or any(type(y) is not int for y in Y):
    raise ValueError('expected 33 integer y coordinates')
det = lambda i,j,k: (j-i)*(Y[k]-Y[i])-(k-i)*(Y[j]-Y[i])
trips = [abs(det(i,j,k)) for i,j,k in combinations(range(33),3)]
if not min(trips):
    raise ValueError('three source points are collinear')
lines = [(Y[i]-Y[j],j-i,i*Y[j]-j*Y[i]) for i,j in combinations(range(33),2)]
# Upper bounds for signed 64-bit products/subtractions on LP64 hosts.
A,B,C = [max(abs(z[i]) for z in lines) for i in range(3)]
coord = max(abs(y) for y in Y)
det_limit=2*32*(2*coord)
xden_limit = 2*A*B
xnum_limit = 2*C*B
frac_compare_limit = xden_limit*xnum_limit
if max(abs(x) for x in Y)*2 >= 2**31:
    raise ValueError('height differences might overflow int')
if max(det_limit, A*32+B*coord, xden_limit,xnum_limit) >= 2**63 or frac_compare_limit >= 2**127:
    raise ValueError('line sweep exceeds signed arithmetic range')
print('Range bounds:',json.dumps(dict(height=coord,determinant=det_limit,
     minimum_actual_absolute_determinant=min(trips),line_coefficients=[A,B,C],
     intersection_denominator=xden_limit,intersection_numerator=xnum_limit,
     comparison_product=frac_compare_limit)),flush=True)
with TemporaryDirectory() as work:
    tmp=Path(work)
    for name in files:
        text=(src/name).read_text()
        if name=='geometry.hpp':
            text, changes = re.subn(r'const int Y\[N\]=\{[^}]*\};',
                'const int Y[N]={'+','.join(map(str,Y))+'};\nstatic_assert(sizeof(long)>=8);',text)
            if changes!=1: raise ValueError('missing coordinate declaration')
        (tmp/name).write_text(text)
    for module in ('charts','insert'):
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall',
                        '-fsanitize=undefined','-fno-sanitize-recover=all',str(tmp/f'{module}.cpp'),
                        '-o',str(tmp/module)],check=True)
    charts=subprocess.run([tmp/'charts'],text=True,capture_output=True,check=True)
    print(charts.stderr.strip(),flush=True)
    records=[line.split() for line in charts.stdout.splitlines()]
    expected=f'charts 529 deletion charts 16401 clean {len(records)}'
    if charts.stderr.strip()!=expected or len(set(map(tuple,records)))!=len(records):
        raise ValueError('invalid chart atlas')
    for i,s in records:
        run=subprocess.run([tmp/'insert',i,s],text=True,capture_output=True,check=True)
        print(run.stdout.strip(),flush=True)
        if run.stderr or run.stdout.split()[-2:]!=['uncovered','0']:
            raise ValueError(f'incomplete elimination at {(i,s)}')
    print('All 33 one-point relocations and all affine charts verified.')
