"""Reconstruct and cross-check Ringel's sign table and a wiring word for it."""
from pathlib import Path
from itertools import combinations, permutations
from html import unescape
import argparse
import hashlib
import json
import re

D=Path(__file__).resolve().parent
labels=tuple(range(9))
triples=list(combinations(labels,3))

def projection(source, infinity):
    html=source.read_text()
    raw=re.search(r'<h3>Line Order At Infinity</h3>\s*<p>(.*?)</p>',html).group(1)
    order=tuple(map(int,re.findall(r'[0-8]',unescape(raw))))
    reor=re.search(r'<h3>Reoriented</h3>\s*<p>(.*?)</p>',html)
    flip=set(map(int,re.findall(r'[0-8]',reor[1]))) if reor else set()
    tab={}
    def put(seq,sgn):
        inv=sum(a>b for a,b in combinations(seq,2))
        sgn*=(-1)**(inv+len(set(seq)&flip))
        k=tuple(sorted(seq))
        if k in tab:raise ValueError(f'duplicate {seq}')
        tab[k]=sgn
    for a,b in combinations(order,2):put((infinity,a,b),1)
    for title,sgn in [('Positively',1),('Negatively',-1)]:
        nodes=re.search(r'<h3>'+title+r' Oriented</h3>(.*?)<h3>',html,re.S).group(1)
        for word in re.findall(r'\b\d{3}\b',nodes):put(tuple(map(int,word)),sgn)
    assert set(tab)==set(triples)
    return tab

def wiring(signs):
    pairs=list(combinations(labels,2))
    before={p:set() for p in pairs}
    for (i,j,k),s in signs.items():
        seq=[(i,j),(i,k),(j,k)]
        if s<0:seq.reverse()
        for a,b in zip(seq,seq[1:]):before[b].add(a)
    order=list(labels);remaining=set(pairs);word=[];cross=[]
    while remaining:
        p=next((p for p in sorted(remaining) if not before[p]&remaining),None)
        if p is None:raise ValueError('cycle')
        a,b=map(order.index,p)
        assert b==a+1,(order,p)
        word.append(a+1);cross.append(p);order[a:b+1]=order[a:b+1][::-1]
        remaining.remove(p)
    assert order==list(reversed(labels))
    return word,cross

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-source',type=Path,help='compare the pinned independent Lean table')
    args=parser.parse_args()
    t0=projection(D/'carroll-projection-0.html',0)
    t7=projection(D/'carroll-projection-7.html',7)
    assert t0==t7, [k for k in t0 if t0[k]!=t7[k]]
    if args.lean_source:
        raw=args.lean_source.read_text().split('def chiSorted :',1)[1].split('| _, _, _',1)[0]
        lean={(int(i),int(j),int(k)):int(s) for i,j,k,s in re.findall(r'\| (\d+), (\d+), (\d+) => (-?1)',raw)}
        assert lean==t0
    word,cross=wiring(t0)
    for q in combinations(labels,4):
        vals=[t0[s] for s in combinations(q,3)]
        assert sum(a!=b for a,b in zip(vals,vals[1:]))<=1,q
    idx={pair:i for i,pair in enumerate(cross)}
    recovered={ (a,b,c):1 if idx[a,b]<idx[b,c] else -1 for a,b,c in triples}
    assert recovered==t0
    data={'n':9,'labels_in_increasing_x_order':list(labels),'positive':'counterclockwise; for i<j<k, slope(i,j)<slope(j,k)','triple_order':'itertools.combinations(range(9),3), lexicographic','signs':''.join('+' if t0[t]>0 else '-' for t in triples),'triples':[[*t,t0[t]] for t in triples],'adjacent_swaps_one_based':word,'crossed_labels_zero_based':cross,'packets_checked':126,'crossings_checked':36}
    (D/'ringel.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k not in ('triples','crossed_labels_zero_based')}))
if __name__=='__main__':main()
