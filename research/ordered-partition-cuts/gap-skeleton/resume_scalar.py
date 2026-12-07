"""Resume one serial Lean-kernel arithmetic check per block of native rank-32 shapes.

Run after ScalarChunks.olean and its project dependencies are on LEAN_PATH.
A Python-produced fraction is only accepted when the Lean kernel checks it.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path
import fcntl
import json
import os
import shutil
import subprocess
import time

COUNT = 25988
TOTAL = 110661531594
CAP = Fraction(110523711088219292, 110339065093984667)
SOURCES = ('GapCode', 'GapFibers', 'GapSignatures', 'GapScores', 'GapDemand',
           'GapLocality', 'MergeWeight', 'Rank32Examples', 'Rank32Sum',
           'Rank32Patterns', 'Rank32Distinct', 'Rank32Count', 'ScalarChunks')

def patterns(fuel, excess):
    if excess == 0:
        yield ((False, 0),)
        yield ((True, 0),)
    elif fuel:
        for j in range(excess):
            for tail in patterns(fuel-1, excess-j-1):
                yield ((False, j+2), *tail)
                yield ((True, j+2), *tail)

@cache
def pair(a, b):
    return Fraction(1, comb(a+b, a))

def value(pattern):
    q = sum(flag for flag, _ in pattern)
    if q == 0:
        return None
    solids = [b for _, b in pattern if b]
    ones = 23-len(solids)
    # Build one actual completion. The certified fiber theorem justifies
    # this representative and the binomial multiplicity below.
    parts = []
    extra = ones-q
    for flag, b in pattern:
        if flag:
            parts.extend([1]*(extra+1))
            extra = 0
        if b:
            parts.append(b)
    assert len(parts) == 23 and sum(parts) == 32
    coarse = Fraction(7257600, prod(factorial(b) for b in parts))
    score = sum(pair(a,b) for a,b in zip(parts,parts[1:]))
    ratios = []
    for i,b in enumerate(parts):
        for x in range(1,b):
            y = b-x
            v = score + pair(x,y)
            if i:
                a = parts[i-1]
                v += pair(a,x)-pair(a,b)
            if i+1 < len(parts):
                c = parts[i+1]
                v += pair(y,c)-pair(b,c)
            ratios.append(1/v)
    assert len(ratios) == 9
    return comb(ones-1,q-1) * min(coarse,CAP*coarse*sum(ratios))

def literal(z):
    return f'(({z.numerator} : ℚ) / {z.denominator})'

def digest(data):
    return sha256(data).hexdigest()

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--lean', default='lean')
    p.add_argument('--width', type=int, default=64)
    p.add_argument('--max-batches', type=int,
                   help='Run only this many previously unchecked batches, and checkpoint')
    p.add_argument('--generate-only', action='store_true')
    args=p.parse_args()
    if args.width <= 0 or (args.max_batches is not None and args.max_batches < 0):
        p.error('width must be positive and max-batches nonnegative')
    root=Path(__file__).resolve().parent
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    lock=(work/'lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    checker=str(Path(shutil.which(args.lean) or args.lean).resolve())
    ver=subprocess.check_output([checker,'--version'],text=True).strip()
    if '4.33.1' not in ver:
        raise SystemExit('Use the project Lean 4.33.1 for this receipt')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(filter(None,[str(work),str(root),os.environ.get('LEAN_PATH')])))
    values=[z for s in patterns(9,9) if (z:=value(s)) is not None]
    assert len(values)==COUNT and sum(values)==TOTAL
    assert sum(values[:8]) == Fraction(2078320243997550829267215,1213729716033831337)
    chunk_sums=[sum(values[i:i+args.width]) for i in range(0,COUNT,args.width)]
    manifest={'version':ver,'width':args.width,'count':COUNT,'target':TOTAL,
              'inputs':{s:digest((root/(s+'.lean')).read_bytes()) for s in SOURCES},
              'chunk_values':[str(z) for z in chunk_sums]}
    old_manifest=work/'manifest.json'
    if old_manifest.exists() and json.loads(old_manifest.read_text()) != manifest:
        raise SystemExit('The checkpoint inputs differ. Use a fresh work directory.')
    old_manifest.write_text(json.dumps(manifest,indent=2)+'\n')
    rcpt=work/'checked.json'
    receipts=json.loads(rcpt.read_text()) if rcpt.exists() else {}
    def check_module(name,source,do_check=True):
        src=work/(name+'.lean')
        obj=src.with_suffix('.olean')
        source_hash=digest(source.encode())
        if src.exists() and src.read_text()!=source and name in receipts:
            raise RuntimeError(f'Source changed for completed module {name}')
        src.write_text(source)
        prior=receipts.get(name,{})
        if prior.get('source')==source_hash and obj.is_file() and digest(obj.read_bytes())==prior.get('object'):
            return False
        if not do_check:
            return False
        start=time.monotonic()
        with src.with_suffix('.log').open('w') as log:
            proc=subprocess.run([checker,'-j1','-o',obj.name,src.name],cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT)
        report=src.with_suffix('.log').read_text()
        if proc.returncode or 'sorryAx' in report or 'error:' in report:
            raise RuntimeError(f'Kernel check failed: {src.with_suffix(".log")}')
        receipts[name]={'source':source_hash,'object':digest(obj.read_bytes()),'seconds':round(time.monotonic()-start,3)}
        tmp=rcpt.with_suffix('.tmp');tmp.write_text(json.dumps(receipts,indent=2)+'\n');tmp.replace(rcpt)
        print(f'{name} passed in {receipts[name]["seconds"]} s',flush=True)
        return True
    prefix='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nopen OrderedPartition.Gaps.Rank32\nnamespace R32Scalar\n'
    jobs=[f'B32_{j:04}' for j in range(len(chunk_sums))]
    ran=0
    for j,(name,v) in enumerate(zip(jobs,chunk_sums)):
        i=j*args.width;n=min(args.width,COUNT-i)
        src='import ScalarChunks\n'+prefix+f'theorem val_{j} : chunkValue {i} {n} = {literal(v)} := by decide +kernel\n#print axioms val_{j}\nend R32Scalar\n'
        allowed=not args.generate_only and (args.max_batches is None or ran<args.max_batches)
        if check_module(name,src,allowed): ran+=1
    lines=[*(f'import {name}' for name in jobs),'',prefix.rstrip(),
           f'theorem tail_{COUNT} : suffixValue {COUNT} = 0 := suffix_end']
    suffix=Fraction()
    for j in reversed(range(len(chunk_sums))):
        i=j*args.width;n=min(args.width,COUNT-i);v=chunk_sums[j];prev=suffix;suffix+=v
        lines.extend([f'theorem tail_{i} : suffixValue {i} = {literal(suffix)} :=',
            f'  chunk_join {i} {n} {literal(v)} {literal(prev)} {literal(suffix)} val_{j} tail_{i+n} (by decide +kernel)'])
    lines.extend([f'theorem actual : (∑ L : Coarse, OrderedPartition.Gaps.demand scale cap L.val) = {TOTAL} :=',
                  f'  close_total {TOTAL} tail_0','#print axioms actual','end R32Scalar',''])
    complete=all(name in receipts for name in jobs)
    if complete:
        # Validate objects also for this process before admitting aggregation.
        complete=all((work/(name+'.olean')).is_file() and digest((work/(name+'.olean')).read_bytes())==receipts[name]['object'] and digest((work/(name+'.lean')).read_bytes())==receipts[name]['source'] for name in jobs)
    check_module('Total32','\n'.join(lines),complete and not args.generate_only)
    print(f'{sum(name in receipts for name in jobs)}/{len(jobs)} batches; '
          f'aggregate status: {"passed" if "Total32" in receipts else "pending"}',flush=True)

if __name__ == '__main__':
    main()
