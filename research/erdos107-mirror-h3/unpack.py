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

def unpack(code):
    def get(pattern):
        return re.search(pattern, code).group(1)
    n = int(get(r'private def premiseCount : Nat := (\d+)'))
    m = int(get(r'private def learnedCount : Nat := (\d+)'))
    fuel = int(get(r'readParents dict (\d+) w width'))
    lex = list(combinations(range(16), 3))
    atom = {t: i+1 for i,t in enumerate(lex)}
    unit_block = code[code.index('private def premise ('):code.index('private theorem premise_sound')]
    unit = {}
    for key, body in re.findall(r'\| (\d+) => \[([^\]]+)\]', unit_block):
        unit[int(key)] = [(int(a),int(b),int(c),sgn == 'true') for a,b,c,sgn in
                          re.findall(r'lit (\d+) (\d+) (\d+) (true|false)',body)]
        assert unit[int(key)]
    masks = select_values(get(r'let v : Nat := ([^\n]+)\n  \(v >>> \(29\*'), (n+95)//96, lambda v:int(v,16))
    premises = []
    for i in range(n):
        word = (masks[i//96] >> (29*(i%96))) % (1<<29)
        tag = word%32
        p = [(word >> (5+4*j))%16 for j in range(6)]
        a,b,c,d,e,f = p
        if tag in unit:
            signed = [atom[t[:3]]*(1 if t[3] else -1) for t in unit[tag]]
            origin = ['unit' if len(signed)==1 else 'assumption', []]
        elif 5<=tag<=12:
            q=p[:4]
            remain=[v for j,v in enumerate(combinations(q,3)) if j != (tag-5)//2]
            signed=[atom[t]*((-1 if tag%2==0 else 1) if j!=1 else (1 if tag%2==0 else -1)) for j,t in enumerate(remain)]
            origin=['packet',q]
        elif tag==13 or tag==14:
            count=5 if tag==13 else 6
            q=p[:count]
            signed=[atom[tuple(q[j:j+3])]*(-1 if tag==13 else 1) for j in range(count-2)]
            origin=['cup5' if tag==13 else 'cap6',q]
        elif tag==15:
            signed=[-atom[a,c,d],-atom[c,d,b],atom[a,e,f],atom[e,f,b]]
            origin=['mixed44',p]
        elif tag==16:
            signed=[-atom[a,c,b],atom[a,d,e],atom[d,e,f],atom[e,f,b]]
            origin=['mixed35',p]
        else:
            raise ValueError(f'Unknown premise tag {tag}')
        premises.append({'lits':signed,'origin':origin})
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
    return {'variables':lex, 'premises':premises, 'rows':rows}
