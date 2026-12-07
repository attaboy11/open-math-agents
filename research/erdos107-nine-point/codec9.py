"""Read the finite certificate directly from this family's generated Lean source."""
from itertools import combinations
import re

def select_values(text, count, convert):
    """Evaluate the generated balanced lookup tree for the valid chunk indices."""
    tokens = re.findall(r'0x[0-9a-f]+|resolutionData[0-9]+|[0-9]+|[A-Za-z]+|[<(\)]', text)
    it = iter(tokens)
    def read():
        token = next(it)
        if token != '(':
            return convert(token)
        assert [next(it) for _ in range(3)] == ['if', 'q', '<']
        bound = int(next(it))
        assert next(it) == 'then'
        left = read()
        assert next(it) == 'else'
        right = read()
        assert next(it) == ')'
        return (bound, left, right)
    root = read()
    assert next(it, None) is None
    out = []
    for key in range(count):
        node = root
        while isinstance(node, tuple):
            bound, left, right = node
            node = left if key < bound else right
        out.append(node)
    return out

def extracted(code):
    def get(pattern):return re.search(pattern,code).group(1)
    n=int(get(r'private def premiseCount : Nat := (\d+)'))
    m=int(get(r'private def learnedCount : Nat := (\d+)'))
    fuel=int(get(r'readParents dict (\d+) w width'))
    masks=select_values(get(r'let v : Nat := ([^\n]+)\n  \(v >>> \(29\*'), (n+95)//96, lambda v:int(v,16))
    words=[(masks[i//96]>>(29*(i%96)))%(1<<29) for i in range(n)]
    chunks={}
    for name, one, two, three in re.findall(
        r'private def resolutionData(\d+) : Nat × Nat × Nat := \((0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)\)',code):
        chunks[int(name)] = tuple(int(v,16) for v in (one,two,three))
    keys = select_values(get(r'let z : Nat × Nat × Nat := ([^\n]+)\n  let start'), (m+127)//128, lambda v:int(v.removeprefix('resolutionData')))
    rows=[]
    for i in range(m):
        offsets,data,dictionary=chunks[keys[i//128]]
        start=(offsets>>(16*(i%128)))%65536
        end=(offsets>>(16*(i%128+1)))%65536
        assert start<=end
        row=[]
        offset=start
        while offset<end:
            word=data>>offset
            if word&1:
                idx=(word>>1)%16384
                offset+=15
            else:
                idx=(dictionary>>(14*((word>>1)%128)))%16384
                offset+=8
            row.append(idx+1)
        assert offset==end and len(row)<=fuel
        rows.append(row)
    return words,rows
