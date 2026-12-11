"""Replay the 100 disjoint parts. Optional first argument sets parallelism."""
from pathlib import Path
import hashlib, subprocess, re,sys,concurrent.futures
if not __debug__:raise RuntimeError("Keep assertions enabled")
seeds=Path('seeds0').read_bytes()
assert hashlib.sha256(seeds).hexdigest()=='00d37ec2aa0711ea8e58aee04e14b951db11986d7e47e96810e833332d0a428e'
lines=seeds.splitlines(keepends=True)
assert len(lines)==37147
def run(i):
    data=lines[i::100]
    r=subprocess.run(['./quick',str(len(data))],input=b''.join(data),capture_output=True)
    if r.returncode:
        print('Failure',i,r.stderr[-250:],file=sys.stderr,flush=True)
        r.check_returncode()
    pattern=rb'mode 0 prefixes (\d+) states (\d+) tests (\d+) skips (\d+) peak-bits (\d+) max-hi (\d+)\n'
    result=list(map(int,re.fullmatch(pattern,r.stdout).groups()))
    assert result[0]==len(data)
    print(i,*result,file=sys.stderr,flush=True)
    return result
with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as ex:
    rows=list(ex.map(run,range(100)))
print('part prefixes states tests skips peak-bits max-hi')
for i,row in enumerate(rows):print(i,*row)
print('all',*[sum(c) if i<4 else max(c) for i,c in enumerate(zip(*rows))])
