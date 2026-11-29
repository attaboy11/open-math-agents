"""Check every seven-subset using exact projective determinants and four-subsets."""
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess
import tempfile


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def orientation(a,b,c):
    x,y,w=a
    u,v,t=b
    j,k,h=c
    return x*(v*h-t*k)-y*(u*h-t*j)+w*(u*k-v*j)


def check(binary, heights, point):
    if not (len(heights)==32 and all(type(x) is int for x in heights)
            and len(point)==3 and all(type(x) is int for x in point) and point[2]>0):
        raise ValueError('invalid seed or point')
    pts=[(i,y,1) for i,y in enumerate(heights)]+[tuple(point)]
    s={}
    minimum=None
    for a,b,c in combinations(range(33),3):
        v=orientation(pts[a],pts[b],pts[c])
        if not v: raise ValueError(f'collinear triple {(a,b,c)}')
        minimum=abs(v) if minimum is None else min(minimum,abs(v))
        sign=1 if v>0 else -1
        s[a,b,c]=s[b,c,a]=s[c,a,b]=sign
        s[a,c,b]=s[c,b,a]=s[b,a,c]=-sign
    hulls=bytearray()
    for quad in combinations(range(33),4):
        inside=False
        for j,d in enumerate(quad):
            a,b,c=quad[:j]+quad[j+1:]
            if s[a,b,d]==s[b,c,d]==s[c,a,d]:
                inside=True
                break
        hulls.append(ord('0') if inside else ord('1'))
    out=subprocess.check_output([binary],input=hulls).splitlines()
    inspected,nconvex=map(int,out[0].split())
    witnesses=[list(map(int,x.split())) for x in out[1:]]
    if inspected!=comb(33,7) or nconvex!=len(witnesses):
        raise ValueError('failed exhaustive subset accounting')
    return {'point_XYZ':point,'minimum_absolute_homogeneous_determinant':minimum,
            'triples_checked':comb(33,3),'four_subsets_checked':len(hulls),
            'convex_four_subsets':hulls.count(ord('1')),'seven_subsets_checked':inspected,
            'convex_seven_subsets':witnesses}


def main():
    here=Path(__file__).resolve().parent
    root=here.parent
    inputs=[(root/'seeds.json', root/'insertion'/'seeds-receipt.json'),
            (root/'mutations.json', root/'insertion'/'mutations-receipt.json')]
    heights={}
    prior={}
    for seeds, lower_receipt in inputs:
        lower=read(lower_receipt)
        assert lower['input_sha256']==digest(seeds)
        for rec in read(seeds)['seeds']:heights[rec['name']]=rec['heights']
        for rec in lower['records']:prior[rec['name']]=rec['status']
    candidate_file=root/'near'/'split-receipt.json'
    witnesses=read(candidate_file)
    assert len(set(e['name'] for e in witnesses))==len(witnesses)==len(heights)
    src=here/'enumerate.cpp'
    result={'source_sha256':digest(src),'driver_sha256':digest(here/'replay.py'),
            'candidate_table_sha256':digest(candidate_file),
            'lower_bound_receipts':{p.name:digest(p) for _,p in inputs},
            'records':[]}
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'enumerate'
        subprocess.run(['g++','-O3','-std=c++17',src,'-o',exe],check=True)
        for entry in witnesses:
            name=entry['name'];r=check(exe,heights[name],entry['point'])
            r['name']=name
            if len(r['convex_seven_subsets'])!=1:
                raise ValueError(f'{name} does not attain one')
            if 32 not in r['convex_seven_subsets'][0] or prior[name]!='all_insertions_excluded':
                raise ValueError(f'{name} lacks the required lower bound or new-point witness')
            r['whole_plane_lower_bound_status']=prior[name]
            r['exact_minimum_convex_heptagons']=1
            result['records'].append(r)
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
