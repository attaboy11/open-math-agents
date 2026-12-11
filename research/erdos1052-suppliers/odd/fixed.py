"""Exact prefix tests for the remaining small odd exponents."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from functools import cache
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'supply'))
from suppliers import prime,children,continuation,pure,g,C
from collections import Counter
if not __debug__:raise RuntimeError('Keep assertions enabled')
forced=json.loads(Path(__file__).with_name('odd.json').read_text())['forced']
forced.update({'5':[31,61],'7':[23,137,547]})
def v(n):
    i=0
    while n%3==0:
        i+=1
        n//=3
    return i

def visit(e,limit=1000,allowance=6):
    spent=set(forced[str(e)])
    F0=g(3**e)*prod(g(p) for p in spent)
    budget=allowance-sum(p%3==2 for p in spent)
    cost=e-sum(v(1+p) for p in spent)
    primes=[p for p in range(5,limit+1) if p not in spent and prime(p) and
            children(p)!=None and not(children(p)&spent)]
    ordinary=[p for p in primes if p%3==2]
    target=2/g(2**111)
    @cache
    def unchosen(cut,k):
        candidates=[s for s in ordinary if s>cut]+[limit+1]*k
        return pure(cut)*prod(C(s) for s in candidates[:k])
    seen=0
    rows=[]
    def search(i,included,free,left,remaining,F):
        nonlocal seen
        seen+=1
        if F>=2 or (not left and remaining>3):return
        cut=limit if i==len(primes) else primes[i]-1
        if F*unchosen(cut,min(left,remaining))*prod(continuation(p,cut,free) for p in free)<target:return
        if i==len(primes):
            rows.append((left,remaining, included))
            return
        p=primes[i]
        search(i+1,included,free,left,remaining,F)
        if left<(p%3==2) or remaining<v(1+p) or not children(p)<=free:return
        search(i+1,included+(p,),free-children(p)|{p},left-(p%3==2),remaining-v(p+1),F*g(p))
    search(0,(),frozenset(),budget,cost,F0)
    print(e,seen,len(rows),Counter((i,j) for i,j,_ in rows),flush=True)
    return rows
if __name__=='__main__':
    with open("powers", "w") as out:
        for e in (11,13,19):
            F=g(3**e)*prod(g(p) for p in forced[str(e)])
            for left,remaining,r in visit(e):
                assert min(left,remaining)<=2
                print(F.numerator,F.denominator,min(left,remaining),*r,file=out)
