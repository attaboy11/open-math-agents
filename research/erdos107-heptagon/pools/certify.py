"""Check pool covers by integer chain inequalities and a finite direct decision tree."""
from functools import lru_cache
from pathlib import Path
from collections import Counter
from itertools import product,combinations
from math import prod
import argparse,json

def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def check_line(options,clause,h):
    choices=dict(clause)
    assert len(choices)==len(clause)
    s=h.index(max(h))
    assert h[0]==min(h) and h[:s+1]==sorted(h[:s+1]) and h[s:]==sorted(h[s:],reverse=True)
    lower=h[:s+1];upper=[h[0],*h[:s:-1],h[s]]
    for ch,sign in [(lower,1),(upper,-1)]:
        for a,b,c in zip(ch,ch[1:],ch[2:]):
            outs=[[options[i][choices[i]]] if i in choices else options[i] for i in (a,b,c)]
            assert all(sign*det((a,i),(b,j),(c,k))>0 for i,j,k in product(*outs))

def verify(data):
    opts=data['options'];n=len(opts)
    assert n==33 and all(len(set(os))==len(os) and os for os in opts)
    terms=[];sets=set()
    for rec in data['clauses']:
        term=tuple(sorted(map(tuple,rec['clause'])))
        if term in sets:continue
        if 'ccw' in rec:
            h=rec['ccw'];assert len(h)==len(set(h))==7
            check_line(opts,term,h)
        else:
            a,b,c=rec['collinear'];t=dict(term)
            assert det(*[(i,opts[i][t[i]]) for i in (a,b,c)])==0
        terms.append(term);sets.add(term)
    terms.sort(key=len)
    minimal=[]
    for t in terms:
        if not any(sub in sets for length in range(len(t)) for sub in combinations(t,length)):
            minimal.append(t)
    index={t:i for i,t in enumerate(minimal)}
    evidence={}
    for e in data['clauses']:
        t=tuple(sorted(map(tuple,e['clause'])))
        if t in index:evidence[index[t]]=e
    leaves=set();steps=0
    def cover(left):
        nonlocal steps
        steps+=1
        counts=Counter()
        for idx,t in left:
            if not t:leaves.add(idx);return True
            for i,k in t:counts[i]+=1
        if not counts:return False
        i=counts.most_common(1)[0][0]
        for k in range(len(opts[i])):
            branch=[]
            for idx,t in left:
                d=next((a for j,a in t if j==i),None)
                if d is None:branch.append((idx,t))
                elif d==k:branch.append((idx,tuple(pair for pair in t if pair[0]!=i)))
            if not cover(branch):return False
        return True
    assert cover(list(enumerate(minimal)))
    return [evidence[i] for i in sorted(leaves)],{'placements':prod(map(len,opts)),'cover_leaves':len(leaves),'tree_nodes':steps}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('file',type=Path);p.add_argument('--compact',type=Path)
    a=p.parse_args();d=json.loads(a.file.read_text());rows,stats=verify(d);print(json.dumps(stats))
    if a.compact:
        d['clauses']=rows;d['verification']=stats
        a.compact.write_text(json.dumps(d,separators=(',',':'))+'\n')
