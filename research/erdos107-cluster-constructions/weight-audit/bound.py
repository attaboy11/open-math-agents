"""Encode existence of a factor-7 Lemma 14 blowup of at least T points."""
from itertools import combinations, product
from math import comb
from pathlib import Path
from argparse import ArgumentParser

def encode(n, target):
    variables = {}
    clauses = set()

    def v(*name):
        if name not in variables:
            variables[name] = len(variables)+1
        return variables[name]

    def add(*xs):
        if any(x is True for x in xs):
            return
        row = set(x for x in xs if x is not False)
        if not any(-x in row for x in row):
            clauses.add(tuple(sorted(row)))

    def neg(var):
        return not var if isinstance(var, bool) else -var

    def weight(side,i,a):
        if a <= 0: return True
        if a > 4 or (side=='x' and i==n-1) or (side=='y' and i==0): return False
        return v(side,i,a)

    # Endpoint quantities y_1,x_N can be zero without loss; all other coordinates
    # are at most 4 because a consecutive pair has s_ij=2 and both are nonnegative.
    for i in range(n):
        for side in 'xy':
            for a in range(1,5):
                add(neg(weight(side,i,a)),weight(side,i,a-1))
        for a in range(3,5):
            add(neg(weight('x',i,a)),neg(weight('y',i,7-a)))

    # In each increasing quadruple the four orientations undergo at most one change.
    # The signed circuit alternately negates them, so for legal packets its Radon
    # partition has a singleton exactly when the number of negative signs is odd.
    for subset in combinations(range(n),4):
        triples=[v('chi',*t) for t in combinations(subset,3)]
        concave=v('one_in_three',*subset)
        for sig in product([False,True],repeat=4):
            contrary=[-x if b else x for x,b in zip(triples,sig)]
            if sum(a!=b for a,b in zip(sig,sig[1:]))>1:
                add(*contrary)
            else:
                add(*contrary,concave if sum(sig)%2 else -concave)
    # Reverse all orientations with no effect on feasibility.
    if n>=3: add(v('chi',0,1,2))

    for m in range(2,min(n,7)+1):
        for sub in combinations(range(n),m):
            obstruction=[v('one_in_three',*q) for q in combinations(sub,4)]
            for a in range(7-m+1):
                b=7-m-a
                add(neg(weight('x',sub[0],a)),neg(weight('y',sub[-1],b)),*obstruction)

    def total(i,t):
        if t<=0:return True
        if i<0:return False
        return v('sum_at_least',i,t)

    def threshold(a): return sum(comb(5,h) for h in range(a+1))

    # d(i,t) certifies the first i+1 clusters contribute at least t. If both
    # coordinates at i are upper bounded, its contribution is also upper bounded.
    for i in range(n):
        for t in range(1,target+1):
            add(neg(total(i,t)),total(i,t-1))
        xmax=4 if i<n-1 else 0
        ymax=4 if i>0 else 0
        for a,b in product(range(xmax+1),range(ymax+1)):
            w=threshold(a) if i==0 else threshold(b) if i==n-1 else comb(a+b,a)
            for t in range(w+1,target+1):
                add(neg(total(i,t)),total(i-1,t-w),weight('x',i,a+1),weight('y',i,b+1))
    add(total(n-1,target))
    return variables,sorted(clauses)

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('n',type=int);ap.add_argument('target',type=int);ap.add_argument('output',type=Path)
    args=ap.parse_args()
    assert args.n>=2 and args.target>=1
    vs,cs=encode(args.n,args.target)
    nv=len(vs)
    args.output.write_text(f'p cnf {nv} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs))
    print(args.n,args.target,nv,len(cs),flush=True)
