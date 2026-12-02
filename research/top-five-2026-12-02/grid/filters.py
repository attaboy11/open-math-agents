"""Emit necessary orientation clauses for n labeled points on an equally spaced x-grid."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb

FIRST = ((0,1,2), (0,3,4), (1,3,5), (2,4,5))
SECOND = tuple(tuple(5-i for i in reversed(t)) for t in reversed(FIRST))

def clauses(n):
    triples = {indices:index for index,indices in enumerate(combinations(range(n),3),1)}
    result = []
    for gap in range(1,(n-1)//5+1):
        for base in range(n - 5*gap):
            for support in (FIRST, SECOND):
                ids = [triples[tuple(base+gap*i for i in t)] for t in support]
                signed = tuple((1 if j%2==0 else -1)*term for j,term in enumerate(ids))
                result.extend((signed,tuple(-term for term in signed)))
    assert len(set(tuple(sorted(row)) for row in result)) == len(result)
    return result

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    args=parser.parse_args()
    if args.n<3:parser.error('n must be at least 3')
    formula=clauses(args.n)
    print('p cnf', comb(args.n,3), len(formula))
    for row in formula:print(*row,0)
