"""Independent audit. No project generator, SAT solver, or third-party dependency."""
import argparse
import hashlib
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import re

def require(b, msg):
    if not b:
        raise ValueError(msg)

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def literals(line):
    q=tuple(map(int,line.split()))
    require(q[-1:]==(0,) and 0 not in q[:-1], 'invalid clause')
    return q[:-1]

def dimacs(p):
    with p.open() as f:
        kind,tag,n,k=f.readline().split()
        require((kind,tag)==('p','cnf'), 'bad header')
        db=[literals(line) for line in f]
    require(len(db)==int(k) and all(1<=abs(v)<=int(n) for row in db for v in row), 'DIMACS count or variable range')
    return int(n),db

def holds(clauses,vals):
    return all(any(vals[abs(v)]==(v>0) for v in clause) for clause in clauses)

def packet(vals):
    return sum(a!=b for a,b in zip(vals,vals[1:]))<=1

def rup(proof,clauses,n):
    db=dict(enumerate(clauses,1))
    additions=0
    previous=len(db)
    empty=False
    for line in proof.read_text().splitlines():
        parts=line.split()
        if parts[1]=='d':
            require(parts[-1]=='0','bad deletion')
            for i in map(int,parts[2:-1]): del db[i]
            continue
        step,*r=map(int,parts);cut=r.index(0);row=r[:cut];hints=r[cut+1:-1]
        require(step>previous and r[-1]==0 and hints and all(i>0 for i in hints), 'unsupported LRAT step')
        previous=step
        require(all(0<abs(i)<=n for i in row) and len(set(map(abs,row)))==len(row), 'invalid learnt clause')
        vals={abs(v):v<0 for v in row}
        for pos,i in enumerate(hints):
            alive=[v for v in db[i] if abs(v) not in vals]
            true=any(abs(v) in vals and vals[abs(v)]==(v>0) for v in db[i])
            require(not true,'RUP used a satisfied hint')
            if pos==len(hints)-1:
                require(not alive, 'RUP hints did not reach conflict')
            else:
                require(len(alive)==1, 'non-unit RUP antecedent')
                v,=alive;vals[abs(v)]=v>0
        db[step]=row; additions+=1
        if not row:empty=True
    require(empty,'no proof of contradiction')
    return additions

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--products',type=Path,default=Path(__file__).resolve().parents[1])
    parser.add_argument('--base',type=Path,required=True)
    parser.add_argument('--out',type=Path)
    args=parser.parse_args(); d=args.products
    triples=list(combinations(range(9),3))
    var={t:i for i,t in enumerate(triples,1)}
    proofsrc=d/'lean/Ringel.lean';body=proofsrc.read_text().split('def ProductGuard ',1)[1].split(':=',1)[1].split('/--',1)[0].strip()
    lean_receipt=json.loads((d/'lean/receipt.json').read_text())
    require(lean_receipt['exit_code']==0 and digest(proofsrc)==lean_receipt['inputs']['Ringel.lean'], 'Lean source fails checked hash')
    require(any('GapProducts.Ringel.impossible_of_productGuard' in s for s in lean_receipt['audit']), 'missing geometric guard theorem')
    guards=[]
    for line in body.split('∧'):
        fields=re.findall(r'bracket p (\d) (\d) (\d)',line)
        tris=[var[tuple(map(int,q))] for q in fields]
        require(len(set(tris))==4,'guard arity')
        syntax=re.sub(r'bracket p \d \d \d','b',line)
        require(bool(re.fullmatch(r'[\s0<()*b\-]+',syntax)) and syntax.count('*')==3 and syntax.count('0')==1 and syntax.count('<')==1,'unexpected guard syntax')
        guards.append((tris,(-1)**line.count('-')))
    require(len(guards)==9,'nine Lean guards')
    rules=[r['required'] for r in json.loads((d/'small-clauses.json').read_text())['rules']]
    sigs=(d/'negative-signatures.txt').read_text().splitlines()
    require(len(sigs)==len(set(sigs))==8 and all(len(s)==84 and set(s)=={'+','-'} for s in sigs),'bad signatures')
    items=[]; hash_inputs={str(p.relative_to(d)):digest(p) for p in [proofsrc,d/'lean/receipt.json',d/'small-clauses.json',d/'negative-signatures.txt']}
    for i,name in enumerate([f'clause-{i}' for i in range(4)]+['count']):
        cnf=d/(name+'.cnf');lrat=d/(name+'.lrat')
        n,clauses=dimacs(cnf)
        require(n==(84 if i==4 else 93),'wrong variable count')
        # Each four-clause block is checked on every one of the 16 inputs
        # against the packet predicate, without generating its expected clauses.
        for k,q in enumerate(combinations(range(9),4)):
            ids=[var[t] for t in combinations(q,3)]
            blk=clauses[4*k:4*k+4]
            for vals in product([False,True],repeat=4):
                require(holds(blk,dict(zip(ids,vals)))==packet(vals),'packet mismatch')
        for k,(ids,coef) in enumerate(guards):
            blk=clauses[504+8*k:512+8*k];flag=85+k
            for vals in product([False,True],repeat=4):
                v=dict(zip(ids,vals));gp=coef*prod(1 if z else -1 for z in vals)>0
                if i==4:
                    require(holds(blk,v)==gp,'count encoding differs from Lean guard')
                else:
                    for f in (False,True):
                        require(holds(blk,v|{flag:f})==(f or not gp),'parity/flag polarity mismatch')
        if i!=4:
            require(set(clauses[576])==set(range(-93,-84)) and len(clauses[576])==9,'not-all guard polarity')
            require(clauses[577:]==[(v,) for v in rules[i]],'units differ from clause being proved')
        else:
            expect=[tuple(-i if c=='+' else i for i,c in enumerate(s,1)) for s in sigs]
            require(clauses[576:]==expect,'enumeration blocking clause mismatch')
            for s in sigs:
                vals={i:c=='+' for i,c in enumerate(s,1)}
                require(holds(clauses[:576],vals),'listed signature is invalid')
                require(any(all(vals[abs(v)]==(v>0) for v in rule) for rule in rules),'compressed list misses a signature')
        items.append({'name':name,'verified_rup_additions':rup(lrat,clauses,n)})
        hash_inputs[cnf.name]=digest(cnf);hash_inputs[lrat.name]=digest(lrat)
    # All local literals map to the first C(33,3) variables. Verify the original
    # clauses remain byte-identical and every embedded packet has the exact semantics.
    large={t:i for i,t in enumerate(combinations(range(33),3),1)}
    guarded=d/'guarded.cnf'
    with args.base.open('rb') as fb, guarded.open('rb') as fg:
        h0=fb.readline().split(); h1=fg.readline().split()
        require(h0[:3]==h1[:3]==[b'p',b'cnf',b'36090'],'wrong benchmark header')
        lookup=set();num=0
        for row in fb:
            require(row==fg.readline(),'changed original clause')
            num+=1
            terms=row.split()
            if len(terms)==4:
                clause=tuple(int(x) for x in terms[:-1])
                if max(map(abs,clause))<=5456:lookup.add(clause)
        require(num==int(h0[3]),'incorrect base count')
        suffix=[literals(row) for row in fg]
        require(len(suffix)+num==int(h1[3]),'incorrect guarded count')
    expected=[];emb=0;seen=set()
    for a in range(33):
        for b in range(a+1,33):
            step=b-a;labels=tuple(a+i*step for i in range(9))
            if labels[-1]>=33:continue
            emb+=1
            for q in combinations(labels,4):
                ids=tuple(large[t] for t in combinations(q,3))
                if ids in seen:continue
                seen.add(ids)
                p,r,s,t=ids
                need=[(-p,r,-s),(p,-r,s),(-p,s,-t),(p,-s,t)]
                require(all(c in lookup for c in need),'missing four-point constraints for embedding')
                require(all(holds(need,dict(zip(ids,v)))==packet(v) for v in product([False,True],repeat=4)),'33-vertex literal convention')
            for rule in rules:
                clause=[]
                for v in rule:
                    tri=triples[abs(v)-1]
                    value=large[tuple(labels[k] for k in tri)]
                    clause.append(-value if v>0 else value)
                expected.append(tuple(clause))
    require(len(expected)==len(set(expected))==len(suffix) and set(suffix)==set(expected),'embedded clauses or signs differ')
    out={'assertion':'Each of the four clauses is necessary for a strict planar realization under the verified order and signs. Within the packet system they exclude exactly the eight enumerated nine-label orientations satisfying all nine guards.','checked_pivot_guard_source_sha256':digest(proofsrc),'lrats':items,'signature_count':len(sigs),'rule_lengths':list(map(len,rules)),'nine_label_packet_blocks':126,'distinct_33_label_packet_blocks_tested':len(seen),'embedded_arithmetic_progressions':emb,'appended_clauses':len(suffix),'unchanged_base_clauses':num,'variables':int(h0[2]),'base_sha256':digest(args.base),'guarded_sha256':digest(guarded),'input_hashes':hash_inputs,'verifier_sha256':digest(Path(__file__))}
    print(json.dumps(out,indent=2))
    if args.out:args.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
