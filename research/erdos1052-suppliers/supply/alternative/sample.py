"""Independent sample replay for the six-supplier search in mode 3."""
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from subprocess import check_output
from collections import Counter

def u(p): return Q(p+1,p)
def bits(p): return p.bit_length()
@cache
def keep(p):
    return all(p%q for q in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)) and all(pow(q,p-1,p)==1 for q in (2,3,5,7))

def enumerate_node(g, free, last, left, special):
    counters['calls']+=1
    if g>=2:return
    counters[bits(last)]+=1
    assert all(p>3 and p%3!=0 for p in free)
    a=2*g.denominator
    b=a-g.numerator
    lo=max(a//b+1,last+2)
    hi=(2*len(free)+8+2*left)*a//b
    assert hi<2**110 and len(free)<63
    if lo>hi:return
    for n in range(len(free)+1):
        for T in combinations(free,n):
            z=prod(T)
            if 2*z>hi:continue
            nxt=free.difference(T)
            times3=0
            while 2*z<=hi:
                x=2*z
                while x<=hi:
                    p=x-1
                    if x>=lo:
                        if not times3:
                            if p%3==1:
                                counters['primes']+=1
                                if keep(p):
                                    enumerate_node(g*u(p),nxt|{p},p,left,special)
                        else:
                            if left:
                                counters['primes']+=1
                                if keep(p):
                                    enumerate_node(g*u(p),nxt|{p},p,left-1,special)
                            if special and x==2*z and p%8192==1:
                                counters['primes']+=1
                                if keep(p) and any(pow(3,1<<h,p)==p-1 for h in range(12,bits(p)) if (p-1)%(2<<h)==0):
                                    counters['rare']+=1
                                    enumerate_node(g*u(p),nxt,p,left,False)
                    x*=2
                if not (left or special):break
                times3+=1
                z*=3
def parse(row):return tuple(map(int,row.split()))
def charge(row): return sum(p%3==2 for p in parse(row))
def start(row):
    L=parse(row)
    assert sorted(L)==list(L) and len(L)==len(set(L))
    F=prod(map(u,L))
    free=frozenset(p for p in L if not any((q+1)%p==0 for q in L))
    assert prod(free)==F.denominator
    assert all(sum((q+1)%p==0 for q in L)<=1 for p in L)
    return F,free,1000,4-charge(row),True

for q,text,name,sample in [(3,'three','extra',list(range(7))), (4,'four','case3',list(range(8)))]:
    lines=[row for row in Path('seeds3').read_text().splitlines() if charge(row)==q]
    assert len(lines)==(77 if q==3 else 2145)
    assert Path(text).read_text().splitlines()==lines
    for row in lines:start(row)
    counters=Counter()
    for i in sample:
        enumerate_node(*start(lines[i]))
    data="".join(lines[i]+"\n" for i in sample).encode()
    calc=check_output(["./"+name,"110","3"],input=data).decode().splitlines()
    fields=calc[0].split()
    for key in ("calls","primes","rare"):
        assert int(fields[fields.index(key)+1])==counters[key]
    assert int(fields[fields.index("alive")+1])==0
    hist={k:v for k,v in counters.items() if type(k)==int}
    assert hist==dict(map(lambda ln:tuple(map(int,ln.split())),calc[1:]))
    print(name,"full seeds",len(lines),"samples",sample,"calls",counters['calls'],"candidates",counters['primes'],"rare",counters["rare"],"histogram matched",flush=True)
