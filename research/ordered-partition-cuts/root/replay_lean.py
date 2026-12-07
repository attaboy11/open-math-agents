"""Build a binary tree of finite Lean certificates and replay each leaf with kernel reduction."""
import argparse
import concurrent.futures
import json
import hashlib
import fcntl
import math
import os
from pathlib import Path
import subprocess
import time


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--source',type=Path,default=Path(__file__).resolve().parent)
    a=p.parse_args();out=a.work.resolve();out.mkdir(parents=True,exist_ok=True)
    lock = (out/'replay.lock').open('w')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    checkpoint = out/'progress.json'
    old = {e['module']:e for e in json.loads(checkpoint.read_text())} if checkpoint.exists() else {}
    lean=str(a.lean.resolve());source=a.source.resolve()
    env=dict(os.environ,LEAN_PATH=str(out))
    for name in ['Packed21','Check21']:
        src=(source/(name+'.lean')).read_bytes()
        packed=out/(name+'.lean')
        same=packed.exists() and packed.read_bytes()==src
        if old and not same: raise RuntimeError('Checkpoint input changed: '+name)
        if old and same and (out/(name+'.olean')).is_file(): continue
        packed.write_bytes(src)
        result=subprocess.run([lean,'-j1','-o',name+'.olean',name+'.lean'],cwd=out,env=env,capture_output=True,text=True)
        if result.returncode:raise RuntimeError(result.stdout+result.stderr)
    header='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nopen Check21\nnamespace Rank21Replay\n'
    def run(name,body):
        path=out/(name+'.lean')
        obj=out/(name+'.olean')
        if name in old and obj.is_file() and path.read_text()==body:
            prior=old[name]
            digest=hashlib.sha256(obj.read_bytes()).hexdigest()
            if prior.get('olean_sha256',digest)!=digest:raise RuntimeError('Changed compiled batch '+name)
            return dict(prior,olean_sha256=digest)
        path.write_text(body)
        begin=time.monotonic()
        r=subprocess.run([lean,'-j1','-o',name+'.olean',name+'.lean'],cwd=out,env=env,capture_output=True,text=True)
        log=r.stdout+r.stderr;(out/(name+'.log')).write_text(log)
        if r.returncode:raise RuntimeError(name+' '+log[:750])
        return {'module':name,'seconds':round(time.monotonic()-begin,2),'olean_sha256':hashlib.sha256(obj.read_bytes()).hexdigest()}
    base=run('Scalar21','import Check21\n'+header+'theorem mass : massOK = true := by decide +kernel\ntheorem enum : enumerationOK = true := by decide +kernel\ntheorem seven : sevenOK = true := by decide +kernel\nend Rank21Replay\n')
    # Favor expensive branches, and measure rather than estimate the final verdict.
    def size(i):
        return sum(sum(math.comb(10,level-p) for level in [14,15] if 0<=level-p<=10) for h in range(8*i,8*i+8) for p in [h.bit_count()])
    order=sorted(range(128),key=size,reverse=True)
    def leaf(i):
        name='Batch'+str(i)
        lemmas=[]
        def recurse(depth, g):
            score=0
            for sub in range(g<<depth,(g+1)<<depth):
                score+=sum(math.comb(7,level-sub.bit_count()) for level in [14,15] if 0<=level-sub.bit_count()<=7)
            prefix=f'theorem a{depth}_{g} : sectorTree {depth} {g} = true := '
            if score>42 and depth>0:
                recurse(depth-1,2*g)
                recurse(depth-1,2*g+1)
                lemmas.append(prefix+f'Bool.and_eq_true_iff.mpr ⟨a{depth-1}_{2*g}, a{depth-1}_{2*g+1}⟩')
            else:
                lemmas.append(prefix+'by decide +kernel')
        recurse(6,i)
        lemmas.append(f'theorem t3_{i} : sumTree 3 {i} = true := by decide +kernel')
        return run(name,'import Check21\n'+header+'\n'.join(lemmas)+'\nend Rank21Replay\n')
    results=[base]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        futures=[pool.submit(leaf,i) for i in order]
        for f in concurrent.futures.as_completed(futures):
            results.append(f.result())
            old.update({r['module']:r for r in results})
            pending=checkpoint.with_suffix('.tmp')
            pending.write_text(json.dumps(list(old.values())))
            pending.replace(checkpoint)
    text=''.join('import Batch'+str(i)+'\n' for i in range(128))+'import Scalar21\n'+header
    for d in range(7,14):
        for index in range(1<<(13-d)):
            text+=f'theorem a{d}_{index} : sectorTree {d} {index} = true := Bool.and_eq_true_iff.mpr ⟨a{d-1}_{2*index}, a{d-1}_{2*index+1}⟩\n'
    for d in range(4,11):
        for index in range(1<<(10-d)):
            text+=f'theorem t{d}_{index} : sumTree {d} {index} = true := Bool.and_eq_true_iff.mpr ⟨t{d-1}_{2*index}, t{d-1}_{2*index+1}⟩\n'
    text+='theorem audited : sectorTree 13 0 = true ∧ massOK = true ∧ enumerationOK = true ∧ sevenOK = true ∧ sumTree 10 0 = true := ⟨a13_0, mass, enum, seven, t10_0⟩\n#print axioms audited\nend Rank21Replay\n'
    results.append(run('Result21',text))
    print((out/'Result21.log').read_text(),flush=True)
    (out/'receipt.json').write_text(json.dumps(results,indent=2))
if __name__=='__main__':main()
