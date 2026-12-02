"""Audit each added clause in a joint two-point CNF against its falsifying signs.

This auditor infers the support from the CNF alone; it does not import the lazy
generator, its model, pentagon labeling, or its matrix formulas.
"""
from collections import Counter
from itertools import combinations
import argparse, hashlib, json
from pathlib import Path


def rows(p):
    with p.open() as fp:
        header=next(fp).split()
        assert header[:2]==['p','cnf']
        clauses=[]
        for raw in fp:
            vals=list(map(int,raw.split()))
            assert vals.pop()==0
            clauses.append(tuple(vals))
        assert len(clauses)==int(header[3])
    return int(header[2]),clauses


def audit(directory):
    points=[tuple(map(int,line.split())) for line in (directory/'core.points').read_text().splitlines()]
    n=len(points); X,Y=n,n+1
    nv,one=rows(directory/'one.cnf')
    joint_path=directory/'proof.cnf'
    maxvar, joint=rows(joint_path)
    assert maxvar==2*nv+n
    pairs=list(combinations(range(n),2))
    triples={j+1:(a,b,X) for j,(a,b) in enumerate(pairs)}
    triples.update({nv+j+1:(a,b,Y) for j,(a,b) in enumerate(pairs)})
    triples.update({2*nv+j+1:(j,X,Y) for j in range(n)})
    assert joint[:len(one)]==one
    assert joint[len(one):2*len(one)]==[tuple((abs(x)+nv)*(1 if x>0 else -1) for x in c) for c in one]
    k=2*len(one)
    assert joint[k]==(2*nv+1,)
    k+=1
    # The four oriented triangle areas of (a,b,X,Y) sum alternately to zero.
    expected=[]
    for j,(a,b) in enumerate(pairs,1):
        signs=(j,-(j+nv),-(2*nv+1+b),2*nv+1+a)
        expected.append(tuple(-v for v in signs))
        expected.append(signs)
    assert joint[k:k+len(expected)]==expected
    k+=len(expected)

    old={}
    for labels in combinations(range(n),3):
        a,b,c=[points[i] for i in labels]
        det=(b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])
        assert det
        old[labels]=1 if det>0 else -1
    old_pentagons={}
    def orient(a,b,c):
        flip=(a>b)^(a>c)^(b>c)
        ids=tuple(sorted((a,b,c)))
        value=old[ids] if ids[-1]<n else val.get(ids)
        return -value if flip and value is not None else value

    def pentagon(order):
        # Recover the directed supporting edges by testing all other vertices.
        if order not in old_pentagons:
            successor={}
            for a in order:
                targets=[b for b in order if b!=a and
                         all(orient(a,b,c)==1 for c in order if c!=a and c!=b)]
                if len(targets)!=1: return None
                successor[a]=targets[0]
            q=[order[0]]
            while successor[q[-1]]!=q[0]: q.append(successor[q[-1]])
            assert len(q)==5
            old_pentagons[order]=tuple(q)
        return old_pentagons[order]

    counts=Counter()
    for idx,row in enumerate(joint[k:],k+1):
        assert len(set(map(abs,row)))==len(row),(idx,row)
        val={triples[abs(v)]:(-1 if v>0 else 1) for v in row}
        support=sorted(set().union(*val))
        if len(support)==5:
            # Nonzero determinant factors in the Grassmann-Pluecker relation
            # have mixed signs over the reals. Inspect every possible pivot.
            found=False
            for pivot in support:
                a,b,c,d=[i for i in support if i!=pivot]
                prod=[(a,b,c,d),(a,c,b,d),(a,d,b,c)]
                s=[]
                for h,(r,t,u,w) in enumerate(prod):
                    e,f=orient(pivot,r,t),orient(pivot,u,w)
                    if e is None or f is None: break
                    s.append(e*f*(-1 if h==1 else 1))
                if len(s)==3 and s[0]==s[1]==s[2]:
                    found=True
                    break
            assert found,(idx,row,support)
            counts['rank_two_determinant']+=1
        elif len(support)==7:
            assert X in support and Y in support
            poly=pentagon(tuple(v for v in support if v<n))
            assert poly is not None,(idx,row,support)
            found=False
            for first,second in ((X,Y),(Y,X)):
                border=[orient(poly[i-1],poly[i],first) for i in range(5)]
                if border.count(1)!=4 or border.count(-1)!=1: continue
                i=border.index(-1)
                hexagon=poly[:i]+(first,)+poly[i:]
                nextborder=[orient(hexagon[i-1],hexagon[i],second) for i in range(6)]
                if nextborder.count(1)==5 and nextborder.count(-1)==1:
                    found=True
                    break
            assert found,(idx,row,support,poly)
            counts['two_visible_edge_insertions']+=1
        else:
            raise ValueError((idx,row,support))
    return dict(source=directory.name,joint_cnf_sha256=hashlib.sha256(joint_path.read_bytes()).hexdigest(),
                base_one_copies=len(one)*2,swap_clauses=1,area_identity_clauses=len(expected),
                added=len(joint)-k,classification=dict(counts))


if __name__=='__main__':
    ap=argparse.ArgumentParser(__doc__)
    ap.add_argument('directory',type=Path,nargs='+')
    args=ap.parse_args()
    for d in args.directory: print(json.dumps(audit(d)),flush=True)
