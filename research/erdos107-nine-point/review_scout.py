"""Review the actual retained premises and signed resolution in the nine-label candidate."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
from hashlib import sha256
import argparse, json
from independent_sat import convex, packet

def review(premises,rows):
    keys=range(9)
    triples=sorted(combinations(keys,3), key=lambda x:x[::-1])
    quads=sorted(combinations(keys,4), key=lambda x:x[::-1])
    tnum={t:i for i,t in enumerate(triples,1)}
    qnum={q:i for i,q in enumerate(quads,85)}
    lookup=Counter();db=[]
    for item in premises:
        word=item['origin']
        bits=tuple(bool(word&(1<<i)) for i in range(4))
        pent=bool(word&16)
        point=tuple((word>>(5+4*i))&15 for i in range(5 if pent else 4))
        assert list(point)==sorted(set(point)) and max(point)<9
        lits=frozenset(item['lits'])
        if pent:
            assert lits=={-qnum[q] for q in combinations(point,4)}
            lookup['exclude_convex_pentagon']+=1
        else:
            vars=[tnum[t] for t in combinations(point,3)]
            required={-v if b else v for v,b in zip(vars,bits)}
            if packet(bits):
                assert convex(bits) and lits==required|{qnum[point]}
                lookup['valid_convex_quadruple']+=1
            else:
                assert lits==required
                lookup['invalid_packet']+=1
            for sample in product((False,True),repeat=4):
                if packet(sample):
                    truth={**dict(zip(vars,sample)),qnum[point]:convex(sample)}
                    assert any(truth[abs(x)]==(x>0) for x in lits)
        db.append(lits)
    pivots=0
    for chain in rows:
        assert chain and all(1<=i<=len(db) for i in chain)
        cur=db[chain[0]-1]
        for i in chain[1:]:
            other=db[i-1]
            complement={l for l in cur if -l in other}
            assert len(complement)==1
            lit=complement.pop()
            cur=(cur-{lit}) | (other-{-lit})
            pivots+=1
        db.append(cur)
    assert db[-1]==frozenset()
    return dict(premises=len(premises),categories=dict(lookup),learned_rows=len(rows),single_pivot_resolutions=pivots,empty=True)
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('dag',type=Path);args=arg.parse_args()
    raw=args.dag.read_bytes(); data=json.loads(raw)
    print(json.dumps(dict(dag_sha256=sha256(raw).hexdigest(),**review(data['premises'],data['rows'])),indent=2))
