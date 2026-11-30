"""Audit the serialized branch topology, masks and packed tree numbers of the submitted Lean source."""
import hashlib, re, json
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
source=Path(sys.argv[1])
s=source.read_text()
head,body=s.split('private theorem u ',1)
assert 'rejectMin3 218 g 3 [2,2,2,2,2,5] h c s = true' in body.split('set_option',1)[0]
defs={}
for m in re.finditer(r'private theorem (b\d+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\n(.*?)(?=\n\n)',body,re.S):
    name,r,b,expr=m.groups()
    assert name not in defs
    defs[name]=(int(r,16),int(b,16),expr)
expr=body.split('private theorem complete121 : ClosedState 218 (rootR121, rootB121) :=\n')[1].split('\n\n')[0]
assert body.endswith('OMA.W315FirstRed.target121_of_closed OMA.W315FirstRed.complete121\n')
seen=set()
counts={'packed_batches':0,'terminal_leaves':0,'explicit_splits':0}
samples=[]
def expand(expression,r,b):
    tokens=re.findall(r'0x[a-f0-9]+|b\d+|br|u|[0-9]+|[()]',expression)
    assert ''.join(tokens)==''.join(expression.split())
    tokens=iter(tokens)
    def statement(red,blue):
        token=next(tokens)
        if token!='(':
            assert token not in seen and token in defs
            seen.add(token); rr,bb,ex=defs[token]; assert (red,blue)==(rr,bb)
            return expand(ex,rr,bb)
        directive=next(tokens)
        if directive=='br':
            split=int(next(tokens)); assert 0<=split<218
            out=bytes([split])+statement(red|1<<split,blue)+statement(red,blue|1<<split)
            counts['explicit_splits']+=1
        else:
            assert directive=='u'
            g,h,bits=int(next(tokens)),int(next(tokens)),int(next(tokens),16)
            if counts['packed_batches'] in (0,47,1533,2121):samples.append((red,blue,g,h,bits))
            counts['packed_batches']+=1
            out=bytearray()
            def collect(depth):
                nonlocal bits
                if depth==0 or bits&1==0:
                    if depth>0:bits >>= 1
                    out.append(255);return
                x=(bits>>1)&255;bits >>= 9
                assert x<218; out.append(x);collect(depth-1);collect(depth-1)
            collect(h+1); assert bits==0
            num=out.count(255); assert 0<num<=2**g
            counts['terminal_leaves']+=num
        assert next(tokens)==')'
        return out
    output=statement(r,b);assert next(tokens,None) is None
    return output
red=1<<121
blue=(1<<217)|(((1<<13)-1)<<108)
actual=expand(expr,red,blue)
expected=b'\x6a\x84'+(p/'H1.min3.d6.tree').read_bytes()+(p/'H2.min3.d6.tree').read_bytes()+b'\x66'+(p/'H3.min3.d6.tree').read_bytes()+(p/'H4.min3.d6.tree').read_bytes()
assert expected==actual and seen==defs.keys()
receipt=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),bytes=source.stat().st_size,exact_tree_sha256=hashlib.sha256(actual).hexdigest(),section_theorems=len(seen),**counts)
print(json.dumps(receipt,indent=2))
(p/'source-audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
