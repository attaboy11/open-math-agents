"""Independent verification of a two-witness cover for every integer d >= 2.

Needs only Python's standard library. For a < b < c, the orientation for
Y[i]+t*i**d is A+t*B(d), where B(d)>0 by strict convexity of x**d on
nonnegative x. These certificates use only cups and caps. Checking every
triple of each seven, their thresholds are max{-A/B} and min{-A/B}.
A strict overlap proves the result even for other collinearities in the set.
"""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

data=json.loads(Path(__file__).with_name('all-monomial.json').read_text())
Y=data['heights'];W=data['witnesses'];cert=data['covers_by_exponent']
tail=data['stable_from']
assert len(Y)==33 and tail==max(map(int,cert))
def forms(poly):
    assert len(set(poly))==7
    s=sorted(poly)
    return [({a:c-b,b:a-c,c:b-a},(b-a)*(Y[c]-Y[a])-(c-a)*(Y[b]-Y[a])) for a,b,c in combinations(s,3)]
def value(coeff,d):
    return sum(v*k**d for k,v in coeff.items())
def pairs(d):
    cap,cup=(W[i] for i in cert[str(min(d,tail))])
    assert cap==[min(cap),*sorted(cap[1:],reverse=True)] and cup==sorted(cup)
    return forms(cap),forms(cup)
def finite(d):
    cap,cup=pairs(d)
    floor=max(Fraction(-bias,value(poly,d)) for poly,bias in cup)
    ceil=min(Fraction(-bias,value(poly,d)) for poly,bias in cap)
    return floor<ceil

def tail_test(d):
    cap,cup=pairs(d)
    for q,a in cap:
        for r,b in cup:
            # Sign of r_cap-r_cup; all denominators strictly positive.
            coeff={i:b*q.get(i,0)-a*r.get(i,0) for i in q.keys()|r.keys()}
            terms=sorted((i,v) for i,v in coeff.items() if i>0 and v)
            if not terms:return False
            hi,pos=terms[-1]
            if pos*hi**d <= sum(max(0,-v)*i**d for i,v in terms[:-1]):return False
    return True

for d in range(2,500):
    assert finite(d), f'missing strict overlap at {d}'
    if d>=tail and tail_test(d):
        print(f'PASS all real t and all integers d >= 2; finite d=2..{d-1}, exponential dominance for d >= {d}; 1225 cross-triple tail inequalities.')
        break
else:raise RuntimeError('Tail not certified')
