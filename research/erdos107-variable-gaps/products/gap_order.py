"""Exact horizontal gap comparisons forced by an ordered triangle sign table."""
from itertools import combinations, permutations
from collections import Counter
from math import lcm
from pathlib import Path
import argparse
import json


def between(i, j):
    return 1 if j > i else -1


def ordered_pair(i, j):
    return tuple(sorted((i, j)))


def sign(t, signs):
    inv = sum(i>j for i,j in combinations(t,2))
    return (-1)**inv * signs[tuple(sorted(t))]


def witness_row(names, signs):
    a,b,c,d,e,f = names
    x = between
    # These are the signs of the four coefficients in the determinant identity.
    coeff = (x(e,f)*x(b,d)*x(a,d), -x(a,b)*x(b,d)*x(c,f),
             x(a,b)*x(c,e)*x(a,d), -x(a,b)*x(b,d)*x(a,d))
    values = [u*sign(t,signs) for u,t in zip(coeff, [(a,b,c),(a,d,e),(b,d,f),(c,e,f)])]
    if len(set(values)) != 1:
        return None
    sign_h = -values[0]*sign((a,b,d),signs)
    plus = [(a,b),(d,e),(c,f)]
    minus = [(b,c),(e,f),(a,d)]
    def product_sign(pairs):
        from math import prod
        return prod(between(i,j) for i,j in pairs)
    left = product_sign(plus)
    if left != product_sign(minus):
        if left != sign_h:
            raise ValueError("Locally impossible six-point determinant signs")
        return None
    if sign_h != left:
        plus, minus = minus, plus
    return (tuple(sorted(ordered_pair(*t) for t in plus)),
            tuple(sorted(ordered_pair(*t) for t in minus)))


def rows(n, signs):
    out = {}
    def add(plus, minus, why):
        out.setdefault((tuple(sorted(plus)),tuple(sorted(minus))), why)
    for i,j,k in combinations(range(n),3):
        add([(i,k)],[(i,j)],('span-left',i,j,k))
        add([(i,k)],[(j,k)],('span-right',i,j,k))
    for i,j,k,l in combinations(range(n),4):
        add([(i,k),(j,l)],[(i,j),(k,l)],('cross-outer',i,j,k,l))
        add([(i,k),(j,l)],[(i,l),(j,k)],('cross-inner',i,j,k,l))
    for seq in permutations(range(n),6):
        row = witness_row(seq,signs)
        if row is not None:
            add(row[0], row[1], ('areas',*seq))
    return out


def check_obstruction(rows, weights):
    balance=Counter()
    for (plus,minus),w in zip(rows,weights):
        if not isinstance(w,int) or w < 0:
            raise ValueError("Expected nonnegative integer multiplier")
        for pair in plus:
            balance[pair] += w
        for pair in minus:
            balance[pair] -= w
    return any(weights) and all(v==0 for v in balance.values())


def area_rows(n, signs):
    """Order absolute products when an affine or Grassmann-Plücker sum vanishes."""
    out = {}
    def relation(terms, reason):
        for group in (-1,1):
            singleton=[q for s,q in terms if s==group]
            others=[q for s,q in terms if s==-group]
            if not others:
                raise ValueError("Sign table violates an area identity")
            if len(singleton)==1 and len(others)>1:
                for i,q in enumerate(others):
                    out[tuple(sorted(singleton[0])),tuple(sorted(q))] = (*reason, group, i)
    def det(i,j,k):
        t=i,j,k
        return sign(t,signs), tuple(sorted(t))
    for i,j,k,l in combinations(range(n),4):
        # D_ijk - D_ijl + D_ikl - D_jkl = 0.
        terms=[]
        for coeff,q in zip((1,-1,1,-1),combinations((i,j,k,l),3)):
            s,t=det(*q);terms.append((coeff*s,(t,)))
        relation(terms,('area-sum',i,j,k,l))
        for pivot in (i,j,k,l):
            a,b,c=(r for r in (i,j,k,l) if r!=pivot)
            terms=[]
            for t,u,v,coeff in [(a,b,c,1),(b,a,c,-1),(c,a,b,1)]:
                s,tri=det(pivot,u,v)
                terms.append((coeff*between(pivot,t)*s, (ordered_pair(pivot,t),tri)))
            relation(terms,('horizontal-area',pivot,a,b,c))
    for five in combinations(range(n),5):
        for pivot in five:
            a,b,c,d = (i for i in five if i!=pivot)
            terms=[]
            for coeff,r,t,u,v in ((1,a,b,c,d),(-1,a,c,b,d),(1,a,d,b,c)):
                s,left=det(pivot,r,t); w,right=det(pivot,u,v)
                terms.append((s*w*coeff,(left,right)))
            relation(terms,('plucker',pivot,a,b,c,d))
    return out


def test(n, signs, mode='gaps'):
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix
    constraints = rows(n, signs) if mode in ('gaps','joint') else {}
    if mode in ('areas','joint','plucker'):
        extra=area_rows(n,signs)
        constraints.update({r:c for r,c in extra.items() if mode!='plucker' or c[0]=='plucker'})
    pairs = sorted(set(t for sides in constraints for side in sides for t in side))
    ix = {p:i for i,p in enumerate(pairs)}
    mat = np.zeros((len(constraints),len(pairs)),dtype=int)
    for row,(plus,minus) in enumerate(constraints):
        for p in plus: mat[row,ix[p]]+=1
        for p in minus:mat[row,ix[p]]-=1
    result = linprog(np.zeros(len(pairs)), A_ub=-mat,b_ub=-np.ones(len(mat)), bounds=(None,None), method='highs')
    if result.success:
        # Round to exact integers and validate every strict comparison.
        for scale in (1,10,1000,1000000):
            w=np.rint(scale*result.x).astype(np.int64)
            if (mat@w>0).all():
                return {'grid_pairs':pairs,'rows':len(mat),'result':'compatible','integer_log_weights':w.tolist(),
                        'note':'An exact feasible vector for the gap comparison relaxation does not establish geometric realizability.'}
        raise ArithmeticError('Could not round a primal witness')
    if result.status!=2:raise RuntimeError(result.message)
    dual = linprog(np.zeros(len(mat)), A_eq=np.vstack((mat.T,np.ones(len(mat)))),
                   b_eq=[0]*len(pairs)+[1],bounds=(0,None),method='highs')
    if not dual.success:raise ArithmeticError(dual.message)
    indices=np.where(dual.x>1e-8)[0]
    basis=Matrix(mat[indices].T).nullspace()
    if len(basis)!=1:raise ArithmeticError('Degenerate dual support')
    v=basis[0];den=lcm(*(int(w.q) for w in v))
    weights=[int(w*den) for w in v]
    if weights[0]<0:weights=[-w for w in weights]
    keys=list(constraints);chosen=[keys[i] for i in indices]
    if not check_obstruction(chosen, weights):raise ArithmeticError('Invalid product witness')
    return {'rows':len(mat),'result':'impossible','terms':[dict(why=constraints[row],greater=row[0],less=row[1],weight=w)
                                                            for row,w in zip(chosen,weights)]}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('signature',type=Path, help='JSON: n and list of +/-1 signs in lexicographic triple order')
    parser.add_argument('--mode',choices=['gaps','areas','plucker','joint'],default='gaps')
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    inp=json.loads(args.signature.read_text());n=inp['n'];bits=inp['signs']
    assert len(bits)==n*(n-1)*(n-2)//6 and all(b in (-1,1) for b in bits)
    result=test(n,dict(zip(combinations(range(n),3),bits)),args.mode)
    data=json.dumps(result,indent=2)+'\n'
    if args.out:args.out.write_text(data)
    print(result['result'],result['rows'],len(result.get('terms',[])))
