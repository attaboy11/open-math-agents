"""Recheck all saved signed permutations, order packets and geometric obstructions."""
from collections import Counter
from itertools import combinations
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
T=list(combinations(range(9),3))
lookup={t:i for i,t in enumerate(T)}
fours=[[lookup[t] for t in combinations(q,3)] for q in combinations(range(9),4)]
def chi(row,indices):
    ix=lookup[tuple(sorted(indices))]
    inversions=sum(a>b for a,b in combinations(indices,2))
    return (1 if row[ix]=='+' else -1)*(-1 if inversions%2 else 1)

def sign_products(row, ordered, term):
    _,pivot,a,b,c,d,*_=term['why']
    groups=[((a,b,c,d),1),((a,c,b,d),-1),((a,d,b,c),1)]
    values={}
    for (i,j,k,l),weight in groups:
        u=(pivot,i,j);v=(pivot,k,l)
        key=tuple(sorted((tuple(sorted(u)),tuple(sorted(v)))))
        values[key]=weight*chi(row,[ordered[h] for h in u])*chi(row,[ordered[h] for h in v])
    big=tuple(map(tuple,term['greater']))
    small=tuple(map(tuple,term['less']))
    other,=set(values)-{big,small}
    return values[small]==values[other]

def main():
    table_source=(HERE/'source-signs.txt').read_text().strip()
    old=json.loads((HERE/'previous-clauses.json').read_text())['rules']
    prod=json.loads((HERE/'ringel-products.json').read_text())['terms']
    balance=Counter()
    for term in prod:
        assert term['weight']>0
        for v in term['greater']:balance[tuple(v)]+=term['weight']
        for v in term['less']:balance[tuple(v)]-=term['weight']
    assert all(n==0 for n in balance.values())
    lines=(HERE/'tables.txt').read_text().splitlines()
    covered=0; transforms=0;hist=Counter();prev=None
    fixed=False; first=None; new_code=None
    for line in lines:
        row,digits,mask,multiplicity=line.split()
        p=list(map(int,digits));inv=[p.index(i) for i in range(9)]
        assert len(row)==84 and sorted(p)==list(range(9)) and 0<=int(mask)<512 and (prev is None or prev<row)
        prev=row
        for t,ch in zip(T,row):
            flip=sum((int(mask)>>i)&1 for i in t)
            assert (ch=='+')==(chi(table_source,[p[i] for i in t])*(-1)**flip>0)
        for ids in fours:
            assert sum(row[i]!=row[j] for i,j in zip(ids,ids[1:]))<=1
        assert all(sign_products(row,inv,term) for term in prod)
        if row==table_source:fixed=True
        old_hit=any(all((row[abs(v)-1]=='+')==(v>0) for v in rule['required']) for rule in old)
        covered+=old_hit
        if not old_hit and new_code is None:
            new_code=row
            first=dict(signs=row,new_to_old=p,reorientation_mask=int(mask),all_126_packets=True,
                       permuted_product_guards=9,prior_rules_triggered=0)
        hist[int(multiplicity)]+=1;transforms+=int(multiplicity)
    assert fixed
    out=dict(label_count=9,permutations=362880,reorientations_per_permutation=512,
             signed_transformations=362880*512,packet_compatible_signed_transformations=transforms,
             distinct_signed_tables=len(lines),duplicates_per_table_histogram={str(key):value for key,value in hist.items()},
             prior_rules_hit=covered,additional_to_previous=len(lines)-covered,
             witness_file_sha256=hashlib.sha256((HERE/'tables.txt').read_bytes()).hexdigest(),
             first_new_pattern=first)
    return out

if __name__=='__main__': print(json.dumps(main(),indent=2))
