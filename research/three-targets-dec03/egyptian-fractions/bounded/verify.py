"""Independently parse the Lean certificate and enumerate every checked prime."""
from pathlib import Path
import argparse, json, re
from math import isqrt
from collections import Counter

def audit(source):
    text=source.read_text()
    entries=text.split('private def dictionary : Array Record := #[\n',1)[1].split('\n]',1)[0].splitlines()
    records=[]
    for line in entries:
        tag,*values=line.strip().removeprefix('.').removesuffix(',').split()
        records.append((tag,*map(int,values)))
    area=text.split('private def blockCode : Array ℕ := #[\n',1)[1].split('\n]',1)[0]
    blocks=[int(token,16) for token in re.findall(r'0x[0-9a-f]+',area)]
    rad,width=map(int,re.search(r'checkBlock dictionary (\d+) (\d+) \(1\+',text).groups())
    bound=int(re.search(r'hbound : p ≤ (\d+)',text).group(1))
    assert len(blocks)*width*24==bound and rad>=len(records)
    sieve=bytearray([1])*(bound+1)
    sieve[0]=sieve[1]=0
    for prime in range(2,isqrt(bound)+1):
        if sieve[prime]:
            sieve[prime**2::prime]=bytes((bound-prime**2)//prime+1)
    counts=Counter()
    maximum=0
    for j,code in enumerate(blocks):
        for t in range(width):
            p=1+24*(width*j+t)
            code,word=divmod(code,rad)
            tag,*v=records[word]
            counts[tag]+=1
            if tag=='small': assert p<2 and not sieve[p]
            elif tag=='factor':
                (factor,)=v
                assert 1<factor<p and p%factor==0 and not sieve[p]
            elif tag=='left':
                a,c,d=v
                assert min(a,c,d)>0 and (c*p+a)%(4*a*c*d-1)==0 and sieve[p]
            elif tag=='right':
                c,d,k,s=v
                assert c>0 and d>0 and k*s==4*c*c*d+1 and (p+s)%(4*c*d)==0 and sieve[p]
            else: raise ValueError(tag)
            if sieve[p]: maximum=p
        assert code==0
    assert sum(sieve[1::24])==counts['left']+counts['right']
    return dict(through=bound,total=len(blocks)*width,prime_count=sum(sieve[1::24]),largest_prime=maximum,records=dict(counts))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path,default=Path('Bounded.lean'),nargs='?')
    print(json.dumps(audit(parser.parse_args().source)))
