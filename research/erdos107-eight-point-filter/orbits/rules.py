"""Reindex the nine homogeneous bracket-product guards and certify short ordered clauses."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import gzip
import hashlib
import json
from pathlib import Path
import random
import subprocess

HERE=Path(__file__).resolve().parent
TRIPLES=list(combinations(range(9),3))
ID={t:i+1 for i,t in enumerate(TRIPLES)}

def parity(x):
    return sum(a>b for a,b in combinations(x,2))%2

def source_guards(cert):
    balance=Counter()
    tests=[]
    for row in cert['terms']:
        kind,p,a,b,c,d,*_=row['why']
        assert kind=='plucker'
        products={}
        for odd,(i,j,k,l) in enumerate(((a,b,c,d),(a,c,b,d),(a,d,b,c))):
            u,v=(p,i,j),(p,k,l)
            key=tuple(sorted((tuple(sorted(u)),tuple(sorted(v)))))
            products[key]=(odd%2)^parity(u)^parity(v)
        hi=tuple(map(tuple,row['greater']));lo=tuple(map(tuple,row['less']))
        assert hi in products and lo in products and hi!=lo
        other,=products.keys()-{hi,lo}
        terms=lo+other
        # Require the two signed bracket products to have the same sign.
        tests.append((terms,products[lo]^products[other]))
        mult=Counter(i for t in terms for i in t)
        assert all(n%2==0 for n in mult.values())
        for tri in hi:balance[tri]+=row['weight']
        for tri in lo:balance[tri]-=row['weight']
        assert row['weight']>0
    assert not any(balance.values()) and len(tests)==9
    return tests

def reindex(guards,p):
    # p[new] is the old label. The proof on old labels uses new[p^{-1}(old)].
    inv=[p.index(i) for i in range(9)]
    result=[]
    for terms,constant in guards:
        ids=[]
        for t in terms:
            mapped=tuple(inv[i] for i in t)
            constant^=parity(mapped)
            ids.append(ID[tuple(sorted(mapped))])
        result.append((ids,constant))
    return result

def packets():
    for q in combinations(range(9),4):
        v=[ID[t] for t in combinations(q,3)]
        for a,b,c in ((v[0],v[1],v[2]),(v[0],v[2],v[3])):
            yield [-a,b,-c]
            yield [a,-b,c]

def formula(tests):
    clauses=list(packets())
    for j,(ids,odd) in enumerate(tests,85):
        for pattern in product((0,1),repeat=4):
            if sum(pattern)%2==odd:
                clauses.append([(-v if bit else v) for bit,v in zip(pattern,ids)]+[j])
    clauses.append(list(range(-85,-94,-1)))
    return clauses

def read_tables():
    cases=[]
    for line in (HERE/'tables.txt').read_text().splitlines():
        s,p,m,k=line.split()
        cases.append((s,tuple(map(int,p)),int(m),int(k)))
    return cases

def hits(rule,sets,universe):
    out=universe
    for v in rule:out&=sets[v]
    return out

def prep_masks(cases):
    allbits=(1<<len(cases))-1
    sets={}
    for i in range(84):
        yes=sum((s[i]=='+')<<pos for pos,(s,*_) in enumerate(cases))
        sets[i+1]=yes
        sets[-i-1]=allbits^yes
    return sets,allbits

def discover(cases,guards,sets,allbits,old,attempts):
    from pysat.solvers import Solver
    candidates={}
    rng=random.Random(107)
    indices=list(range(len(cases)));rng.shuffle(indices)
    # Vertical reflection of an entire type gives the opposite trigger on the same permutation.
    seen=set()
    for pos in indices:
        s,p,_,_=cases[pos]
        signs=tuple(i if ch=='+' else -i for i,ch in enumerate(s,1))
        reflected=''.join('-' if ch=='+' else '+' for ch in s)
        if s in seen:continue
        seen.update((s,reflected))
        clauses=formula(reindex(guards,p))
        with Solver(name='cadical195',bootstrap_with=clauses) as solver:
            for _ in range(attempts):
                active=list(signs);rng.shuffle(active)
                assert not solver.solve(assumptions=active)
                core=set(solver.get_core())
                for v in active:
                    if v in core and not solver.solve(assumptions=sorted(core-{v})):
                        core=set(solver.get_core())
                for polarity in (1,-1):
                    required=tuple(sorted((polarity*v for v in core),key=abs))
                    if required not in candidates:candidates[required]=(p,hits(required,sets,allbits))
    remaining=allbits
    for rule in old:remaining&=~hits(rule,sets,allbits)
    chosen=[]
    # Lazy greedy cover. The maximum uncovered gain of a rule can only decrease.
    import heapq
    heap=[(-(mask&remaining).bit_count(),len(rule),rule) for rule,(_,mask) in candidates.items()]
    heapq.heapify(heap)
    while remaining:
        neg,_,rule=heapq.heappop(heap)
        p,mask=candidates[rule]
        gain=(mask&remaining).bit_count()
        if gain!=-neg:
            heapq.heappush(heap,(-gain,len(rule),rule));continue
        assert gain>0
        chosen.append(dict(permutation=p,required=rule,covered=mask.bit_count(),new=gain))
        remaining&=~mask
    return dict(old_count=4,heuristic_candidates=len(candidates),attempts_per_reflection_pair=attempts,
                added_count=len(chosen),rules=chosen)

def encode(rows):
    return ('p cnf 93 '+str(len(rows))+'\n'+''.join(' '.join(map(str,row))+' 0\n' for row in rows)).encode()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--discover',action='store_true')
    ap.add_argument('--attempts',type=int,default=1)
    ap.add_argument('--rules',type=Path,default=HERE/'orbit-clauses.json')
    ap.add_argument('--check-proofs',type=Path,metavar='LRAT_CHECKER')
    ap.add_argument('--certify',type=Path,metavar='CADICAL')
    ap.add_argument('--output',type=Path,default=HERE/'proofs')
    a=ap.parse_args()
    cases=read_tables();sets,allbits=prep_masks(cases)
    previous=[r['required'] for r in json.loads((HERE/'previous-clauses.json').read_text())['rules']]
    guards=source_guards(json.loads((HERE/'ringel-products.json').read_text()))
    if a.discover:
        rules=discover(cases,guards,sets,allbits,previous,a.attempts)
        a.rules.write_text(json.dumps(rules,separators=(',',':'))+'\n')
    else: rules=json.loads(a.rules.read_text())
    remaining=allbits
    for req in previous:remaining&=~hits(req,sets,allbits)
    certs=[]
    for j,rule in enumerate(rules['rules']):
        mask=hits(rule['required'],sets,allbits)
        assert rule['covered']==mask.bit_count() and rule['new']==(mask&remaining).bit_count()
        remaining&=~mask
        if a.certify or a.check_proofs:
            import tempfile
            a.output.mkdir(parents=True,exist_ok=True)
            with tempfile.TemporaryDirectory() as td:
                cnf=Path(td)/'formula.cnf';proof=Path(td)/'proof.lrat'
                c=encode(formula(reindex(guards,rule['permutation']))+[[v] for v in rule['required']])
                cnf.write_bytes(c);saved=a.output/f'{j:04d}.lrat.gz'
                if a.certify:
                    r=subprocess.run([a.certify,'-q','--lrat','--no-binary',cnf,proof],capture_output=True)
                    if r.returncode!=20:raise ValueError(f'clause {j} not certified: {r.returncode}')
                    saved.write_bytes(gzip.compress(proof.read_bytes(),mtime=0))
                else:proof.write_bytes(gzip.decompress(saved.read_bytes()))
                if a.check_proofs:
                    r=subprocess.run([a.check_proofs,cnf,proof],capture_output=True,text=True)
                    if r.returncode or 'c VERIFIED' not in r.stdout.splitlines():
                        raise ValueError(f'clause {j}: {r.stdout} {r.stderr}')
                certs.append(dict(rule=j,cnf_sha256=hashlib.sha256(c).hexdigest(),
                                  lrat_sha256=hashlib.sha256(proof.read_bytes()).hexdigest()))
    assert not remaining
    print('rules',len(rules['rules']),'all cases covered',len(cases),'lengths',dict(sorted(Counter(len(r['required']) for r in rules['rules']).items())),'LRAT',len(certs),flush=True)
    if a.certify:a.output.joinpath('hashes.json').write_text(json.dumps(certs,separators=(',',':'))+'\n')
    elif a.check_proofs:assert certs==json.loads(a.output.joinpath('hashes.json').read_text())

if __name__=='__main__':main()
