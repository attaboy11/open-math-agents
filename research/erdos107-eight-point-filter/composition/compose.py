"""Compose ordered abstract triangle signs with constant signs across a split.

Positive cross slopes put ++ on left-left-right and -- on left-right-right;
the reverse split interchanges these. An ordered convex set has two opposite
monotone hull chains. This script also checks the model via independent CNF.
"""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import json
import argparse

HERE=Path(__file__).resolve().parent

@lru_cache(None)
def triples(n):
    return tuple(combinations(range(n),3))

def stats(n, mask):
    """Exact longest convex chains and polygons in a four-packet-consistent type."""
    signs=dict(zip(triples(n),mask))
    cup={(i,j):2 for i,j in combinations(range(n),2)}
    cap=dict(cup)
    lower={};upper={}
    for a in range(n):
        cp={};ct={}
        for j in range(a+1,n):
            for i in range(a,j):
                if i==a:
                    cp[i,j]=ct[i,j]=2
                    continue
                cp[i,j]=max((cp[h,i]+1 for h in range(a,i) if signs[h,i,j]=='+'),default=0)
                ct[i,j]=max((ct[h,i]+1 for h in range(a,i) if signs[h,i,j]=='-'),default=0)
            lower[a,j]=max(cp[i,j] for i in range(a,j))
            upper[a,j]=max(ct[i,j] for i in range(a,j))
    return max(lower.values()),max(upper.values()),max(lower[p]+upper[p]-2 for p in lower)

def combine(L,R,high):
    n,A,nodeL=L;m,B,nodeR=R
    a=dict(zip(triples(n),A)); b=dict(zip(triples(m),B))
    mask=''.join(a[i,j,k] if k<n else b[i-n,j-n,k-n] if i>=n else
                 ('+' if (j<n)==high else '-') for i,j,k in triples(n+m))
    return n+m,mask,{'high':high,'parts':[nodeL,nodeR]}

def merged(l,r,high):
    a,b,c=l; d,e,f=r
    return (max(a+1,d),max(b,e+1),max(c,f,a+e)) if high else (max(a,d+1),max(b+1,e),max(c,f,b+d))

def assemble(source):
    # Keyed by whether the candidate contains exactly one marked nine-label table,
    # longest cup, longest cap and largest convex subset. Keep a largest specimen.
    db={(False,(1,1,1)):(1,"","point")}
    for line in source.read_text().splitlines():
        mask,perm,flips,multiplicity=line.split()
        s=stats(9,mask)
        if s[2]>6:continue
        db.setdefault((True,s),(9,mask,{'ringel':mask,'permutation':perm,'mask':int(flips)}))
    print('eligible seed summaries', {(s[0],s[1],s[2]):v[0] for (has,s),v in db.items() if has},flush=True)
    changed=True
    while changed:
        changed=False
        snapshot=list(db.items())
        for (marked1,sl),L in snapshot:
            for (marked2,sr),R in snapshot:
                if marked1 and marked2:continue
                for high in (False,True):
                    s=merged(sl,sr,high)
                    if s[2]>6:continue
                    key=(marked1 or marked2,s)
                    size=L[0]+R[0]
                    if size<=db.get(key,(0,))[0]:continue
                    assert size<=64
                    db[key]=combine(L,R,high)
                    changed=True
    return db

def validate(n,mask,old):
    S=dict(zip(triples(n),mask))
    for quad in combinations(range(n),4):
        p=[S[t] for t in combinations(quad,3)]
        assert sum(a!=b for a,b in zip(p,p[1:]))<=1
    local=triples(9)
    for step in range(1,(n-1)//8+1):
        for start in range(n-8*step):
            sig=[S[tuple(start+i*step for i in t)] for t in local]
            for rule in old:
                if all((sig[abs(v)-1]=='+')==(v>0) for v in rule['required']):return False
    return True

def flatten(node):
    if node=='point':return [False]
    if 'ringel' in node:return [True]*9
    return [x for p in node['parts'] for x in flatten(p)]

def main():
    parser=argparse.ArgumentParser();parser.add_argument('tables',type=Path);parser.add_argument('rules',type=Path)
    parser.add_argument('--out',type=Path,default=HERE/'witness.json')
    args=parser.parse_args();old=json.loads(args.rules.read_text())['rules']
    db=assemble(args.tables)
    for (_,s),(n,mask,node) in sorted(((k,v) for k,v in db.items() if k[0]), key=lambda item:-item[1][0]):
        if not validate(n,mask,old):continue
        assert stats(n,mask)==s
        labels=[i for i,v in enumerate(flatten(node)) if v]
        print(n,s,labels,flush=True)
        x=node
        while 'ringel' not in x:x=next(p for p in x['parts'] if any(flatten(p)))
        assert len(labels)==9
        data=dict(n=n,listed_signs_lex=mask,max_cup=s[0],max_cap=s[1],largest_convex=s[2],tree=node,
                  nonrealizable_subsequence=labels,ringel_seed=x)
        args.out.write_text(json.dumps(data,indent=2)+'\n')
        break
    else:raise RuntimeError('No specimen')
if __name__=='__main__':main()
