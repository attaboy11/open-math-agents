"""Independent full triangle replay using exact division for primes and in-place rows."""
import json
from hashlib import sha256
from math import isqrt
from pathlib import Path
from struct import pack

def prime_prefix(count):
    primes=[2]; n=3
    while len(primes)<count:
        bound=isqrt(n)
        for p in primes:
            if p>bound:
                primes.append(n)
                break
            if n%p==0: break
        n+=2
    return primes

def run(checkpoints):
    primes=prime_prefix(16384)
    row=[2]+primes[1::2]
    book=json.loads(checkpoints.read_text())
    bounds=book['cones']
    assert len(row)==8193 and bounds[0][0]==0 and bounds[-1][1]==8095
    assert all(a[1]==b[0] for a,b in zip(bounds,bounds[1:]))
    for depth in range(1,98):
        for j in range(len(row)-1): row[j]=abs(row[j+1]-row[j])
        row.pop()
        for start,stop,rank in bounds:
            if rank!=depth:continue
            # To derive target indices [start+1,stop], the rightmost ancestor is stop+(97-rank).
            assert max(row[start+1:stop+97-rank+1])<=2
    zs=row[1:]
    assert len(zs)==8095 and max(zs)==2 and min(zs)==0
    return dict(prime_count=len(primes),last_prime=primes[-1],rank=97,first=row[0],count_checked=len(zs),zeros=zs.count(0),twos=zs.count(2),other=len(zs)-zs.count(0)-zs.count(2),cones=len(bounds),row97_le32_sha256=sha256(b''.join(pack('<I',v) for v in row)).hexdigest())
if __name__=='__main__':
    import sys
    print(json.dumps(run(Path(sys.argv[1])),indent=2))
