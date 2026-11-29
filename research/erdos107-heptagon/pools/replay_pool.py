"""Verify a finite 33-column height pool and optionally save its compressed cover.

Install python-sat and run: python replay_pool.py cert5.json.gz
"""
import argparse
import collections
import functools
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path

from pysat.solvers import Solver


def read(path):
    raw = path.read_bytes()
    encoded = gzip.decompress(raw) if path.suffix == '.gz' else raw
    return json.loads(encoded), hashlib.sha256(raw).hexdigest()


def encode_records(data, options):
    rows = {}
    if 'boxes' in data:
        for witness_id, *digits in data['boxes']:
            witness = data['witness_dictionary'][witness_id]
            yield tuple(digits), tuple(witness)
        return
    for row in data.get('records', data.get('clauses', [])):
        restrictions = row.get('box')
        if restrictions is None:
            restrictions = [(i, [a]) for i, a in row['clause']]
        labels = set()
        packed = []
        for i, values in restrictions:
            if not 0 <= i < len(options) or i in labels:
                raise ValueError('invalid restriction label')
            labels.add(i)
            if not values or len(values) != len(set(values)) or not all(0 <= a < len(options[i]) for a in values):
                raise ValueError('invalid restriction values')
            mask = sum(1 << a for a in values)
            if mask != (1 << len(options[i]))-1:
                packed.append((i << 8) | mask)
        key = tuple(sorted(packed))
        if key in rows:
            continue
        rows[key] = True
        polygon = row.get('ccw')
        if polygon is None:
            yield key, tuple(row['collinear'])
        else:
            yield key, tuple(polygon)


def check(options, boxes, solver_name):
    n = len(options)
    if n != 33 or not all(1 <= len(o) <= 8 and len(set(o)) == len(o)
                          and all(type(y) is int for y in o) for o in options):
        raise ValueError('expected 33 columns of one to eight distinct integer heights')
    full = [(1 << len(o)) - 1 for o in options]
    extremes = [{mask:(min(y for k,y in enumerate(o) if mask >> k & 1),
                       max(y for k,y in enumerate(o) if mask >> k & 1))
                 for mask in range(1,1<<len(o))} for o in options]
    def orientation_min(i,j,k,mi,mj,mk):
        # det((i,yi),(j,yj),(k,yk)) is linear in the three independent heights.
        a,b,c = k-j,i-k,j-i
        return (a*extremes[i][mi][a<0]+b*extremes[j][mj][b<0]+c*extremes[k][mk][c<0])
    minimum = functools.lru_cache(maxsize=200000)(orientation_min)
    # Use a binary code per column, plus an auxiliary literal for each subset
    # actually used. For each valid code, the subset membership is forced by
    # one short implication. This is independent of one-hot geometry searches.
    var = 0
    bits = []
    domain = []
    def complement_code(row, code):
        return [(-v if code >> k & 1 else v) for k,v in enumerate(row)]
    for o in options:
        width = (len(o)-1).bit_length()
        row = list(range(var+1,var+1+width)); var += width
        bits.append(row)
        for k in range(len(o),1<<width):
            domain.append(complement_code(row,k))
    membership = {}
    def subset(i,mask,solver):
        nonlocal var
        if (i,mask) not in membership:
            var += 1
            lab=membership[i,mask]=var
            for value in range(len(options[i])):
                solver.add_clause(complement_code(bits[i],value)+
                                  [lab if mask>>value&1 else -lab])
        return membership[i,mask]
    hulls = lines = tests = 0
    with Solver(name=solver_name,bootstrap_with=domain) as solver:
        for digits,w in boxes:
            masked={d>>8:d&255 for d in digits}
            if (len(masked)!=len(digits) or any(i>=n or i<0 or not(0<mask<=full[i])
                                               for i,mask in masked.items())):
                raise ValueError('invalid packed restriction')
            if len(w) not in (3,7) or len(set(w))!=len(w) or not all(0<=i<n for i in w):
                raise ValueError('invalid geometric witness')
            masks={i:masked.get(i,full[i]) for i in w}
            if len(w)==3:
                a,b,c=w
                if minimum(a,b,c,masks[a],masks[b],masks[c])!=0 or minimum(c,b,a,masks[c],masks[b],masks[a])!=0:
                    raise ValueError('noncollinearity inside a collinearity box')
                lines += 1;tests+=2
            else:
                for a,b in zip(w,w[1:]+w[:1]):
                    for c in w:
                        if c!=a and c!=b and minimum(a,b,c,masks[a],masks[b],masks[c])<=0:
                            raise ValueError(f'invalid oriented convex polygon {w} in box {digits}')
                hulls += 1;tests += 35
            solver.add_clause([-subset(i,mask,solver) for i,mask in masked.items()])
        verdict=solver.solve()
        if verdict:
            selected=set(solver.get_model())
            model=[sum((1<<j) for j,b in enumerate(row) if b in selected) for row in bits]
        else:
            model=None
        return {'solver':solver_name,'sat':verdict,'uncovered_height_indices':model,
                'number_of_height_choices':str(math.prod(map(len,options))),
                'boxes':hulls+lines,'convex_heptagon_boxes':hulls,'collinearity_boxes':lines,
                'determinant_extrema_checked':tests,'membership_variables':len(membership),
                'binary_variables':sum(map(len,bits))}


def save(path, options, boxes):
    table = {}
    rec = []
    for digits, w in boxes:
        idx = table.setdefault(w,len(table))
        rec.append([idx,*digits])
    content = json.dumps({'format':'integer-column-boxes-v1','options':options,
                          'witness_dictionary':list(table),'boxes':rec},separators=(',',':')).encode()
    path.write_bytes(gzip.compress(content,compresslevel=8,mtime=0))
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('--save',type=Path)
    p.add_argument('--solver',default='minisat22')
    args=p.parse_args()
    data,checksum=read(args.certificate)
    options=data['options']
    boxes=list(encode_records(data,options))
    del data
    print(f'{len(boxes)} unique geometric boxes', file=__import__('sys').stderr,flush=True)
    result=check(options,boxes,args.solver)
    result['source_sha256']=checksum
    if result['sat']:
        print(json.dumps(result,indent=2))
        raise SystemExit('pool uncovered')
    if args.save:
        result['compressed_certificate_sha256']=save(args.save,options,boxes)
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
