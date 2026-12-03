"""Append a requested prefix of the verified new nine-point exclusions to a DIMACS input.

The first choose(n,3) variables must encode positive triangle orientations in
lexicographic triple order. Each nine-point embedding is an arithmetic progression
of labels in increasing order; geometric horizontal gaps remain unrestricted.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path
from rules import HERE,TRIPLES

def append(source,target,n,records):
    if source.resolve()==target.resolve():raise ValueError("input and output must differ")
    names={q:i for i,q in enumerate(combinations(range(n),3),1)}
    embeddings=[tuple(k+step*j for j in range(9)) for step in range(1,(n-1)//8+1) for k in range(n-8*step)]
    added=len(embeddings)*len(records)
    with source.open() as src,target.open('w') as dst:
        p,kind,nvars,nclauses=src.readline().split()
        assert (p,kind)==('p','cnf') and int(nvars)>=len(names)
        print('p cnf',nvars,int(nclauses)+added,file=dst)
        for row in src:dst.write(row)
        for labels in embeddings:
            ids=[names[tuple(labels[i] for i in q)] for q in TRIPLES]
            for rule in records:
                print(*[(-1 if v>0 else 1)*ids[abs(v)-1] for v in rule['required']],0,file=dst)
    return added

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--size',type=int,default=33)
    parser.add_argument('--limit',type=int,required=True,help='number of new clauses from the archived greedy order')
    args=parser.parse_args()
    rules=json.loads((HERE/'orbit-clauses.json').read_text())['rules']
    if not 0<=args.limit<=len(rules) or args.size<9:parser.error('invalid limit or label count')
    print('appended',append(args.input,args.output,args.size,rules[:args.limit]),'clauses')
