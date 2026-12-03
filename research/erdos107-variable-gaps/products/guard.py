"""Translate the positive-product certificate to a necessary clause on nine planar labels."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent


def guards(certificate):
    """A guard fires when the two small signed Plücker terms have the same sign."""
    tests=[]
    balance=Counter()
    for term in certificate['terms']:
        _,p,a,b,c,d,_,_=term['why']
        terms={}
        for coefficient,(i,j,k,l) in zip((1,-1,1),((a,b,c,d),(a,c,b,d),(a,d,b,c))):
            t=(p,i,j);u=(p,k,l)
            flips=sum(v>w for q in (t,u) for v,w in combinations(q,2))
            key=tuple(sorted((tuple(sorted(t)),tuple(sorted(u)))))
            terms[key]=(-1)**flips*coefficient
        big=tuple(map(tuple,term['greater'])); small=tuple(map(tuple,term['less']))
        assert big!=small and big in terms and small in terms and int(term['weight'])>0
        other,=set(terms)-{big,small}
        # Orientation bits are True for positive determinants. Four signs are used.
        expected_odd = int(terms[small]*terms[other]<0)
        tests.append((tuple(sorted(small+other)),expected_odd))
        for trip in big:balance[trip]+=term['weight']
        for trip in small:balance[trip]-=term['weight']
    assert len(tests)>0 and all(x==0 for x in balance.values())
    return tests


def applies(tests,signs,labels):
    return all(sum(signs[tuple(labels[i] for i in t)]>0 for t in terms)%2==odd
               for terms,odd in tests)


def parity_clauses(ids,odd,flag):
    """On each matching assignment force flag true."""
    for bits in product((0,1),repeat=len(ids)):
        if sum(bits)%2==odd:
            yield [(-v if bit else v) for v,bit in zip(ids,bits)]+[flag]


def embeddings(n):
    for step in range(1,(n-1)//8+1):
        for first in range(n-8*step):
            yield tuple(first+i*step for i in range(9))


def emit(n,first_flag,tests):
    var={t:i for i,t in enumerate(combinations(range(n),3),1)}
    rows=[]
    for labs in embeddings(n):
        flags=[]
        for terms,odd in tests:
            ids=[var[tuple(labs[i] for i in t)] for t in terms]
            flags.append(first_flag);first_flag+=1
            rows.extend(parity_clauses(ids,odd,flags[-1]))
        rows.append([-v for v in flags])
    return first_flag-1,rows


def packet_rows(ids):
    for p,q,r in ((ids[0],ids[1],ids[2]),(ids[0],ids[2],ids[3])):
        yield [-p,q,-r];yield [p,-q,r]


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate',type=Path,default=HERE/'best.json')
    parser.add_argument('--append',nargs=2,type=Path,metavar=('INPUT','OUTPUT'))
    parser.add_argument('--size',type=int,default=33)
    args=parser.parse_args()
    tests=guards(json.loads(args.certificate.read_text()))
    if args.append:
        source,target=args.append
        with source.open() as fi,target.open('w') as fo:
            line=fi.readline().split();assert line[:2]==['p','cnf']
            nvar,ncl=map(int,line[2:]);newvar,rows=emit(args.size,nvar+1,tests)
            print('p cnf',newvar,ncl+len(rows),file=fo)
            for ln in fi:fo.write(ln)
            for cl in rows:print(*cl,0,file=fo)
        print(f'{len(rows)} clauses, {newvar-nvar} auxiliary variables')
    else:
        print(json.dumps(tests))
