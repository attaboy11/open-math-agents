"""Independently enumerate all convex subsets by the four-point criterion."""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys

file=Path(sys.argv[1])
points=[tuple(map(int,line.split())) for line in file.read_text().splitlines()]
n=len(points)
assert n==33 and len(set(points))==n
def det(a,b,c):
    x,y=points[a]; X,Y=points[b]; u,v=points[c]
    return (X-x)*(v-y)-(Y-y)*(u-x)
sign={}
for a,b,c in combinations(range(n),3):
    z=det(a,b,c)
    assert z, f"collinear {a,b,c}"
    sign[a,b,c]=z>0
extensions={}
for a,b,c in combinations(range(n),3):
    mask=0
    for d in range(c+1,n):
        # The affine dependence coefficients on (a,b,c,d) have signs
        # s(b,c,d), -s(a,c,d), s(a,b,d), -s(a,b,c). A 2+2 split is a
        # convex quadrilateral. A 1+3 split places one vertex inside.
        signs=[sign[b,c,d],not sign[a,c,d],sign[a,b,d],not sign[a,b,c]]
        if sum(signs)==2:mask|=1<<d
    extensions[a,b,c]=mask
by_size=[0]*(n+1)
largest=[]
def visit(prefix,possible):
    global largest
    by_size[len(prefix)]+=1
    if len(prefix)>len(largest):largest=prefix
    while possible:
        bit=possible & -possible
        possible ^=bit
        d=bit.bit_length()-1
        left=possible
        for a,b in combinations(prefix,2):
            left &= extensions[a,b,d]
            if not left:break
        visit(prefix+[d],left)
visit([],2**n-1)
report=dict(input_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),
            general_position_triples=len(sign),largest_convex_size=len(largest),
            witness=largest,counts=by_size[:len(largest)+1])
print(json.dumps(report,indent=2))
