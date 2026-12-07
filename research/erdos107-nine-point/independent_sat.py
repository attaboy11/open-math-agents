"""A truth-table encoding independent of the submitted nine-point certificate."""
from itertools import combinations,product
from collections import Counter
import argparse,json,subprocess,hashlib,time
from pathlib import Path

def packet(bits):
    a,b,c,d=bits
    return (a!=c or b==a) and (b!=d or c==b) and (a!=d or b==a)
def convex(bits):
    a,b,c,d=bits
    return a==b and c==d
def make(n):
    triples=list(combinations(range(n),3));quad=list(combinations(range(n),4));pents=list(combinations(range(n),5))
    v={t:i+1 for i,t in enumerate(triples)};u={q:i+len(v)+1 for i,q in enumerate(quad)}
    clauses=[]
    for q in quad:
        local=[v[t] for t in combinations(q,3)]
        for b in product((False,True),repeat=4):
            clause=[-idx if value else idx for idx,value in zip(local,b)]
            if packet(b):
                clause.append(u[q] if convex(b) else -u[q])
            clauses.append(clause)
    clauses.extend([-u[q] for q in combinations(s,4)] for s in pents)
    return triples,quad,pents,clauses
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('--cadical',default='cadical');args=p.parse_args();n=args.n
    ts,qs,ps,clauses=make(n)
    cnf=Path(f'independent{n}.cnf')
    cnf.write_text(f'p cnf {len(ts)+len(qs)} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
    start=time.monotonic()
    r=subprocess.run([args.cadical,'--lrat','--no-binary',str(cnf),f'independent{n}.lrat'],capture_output=True,text=True)
    result={'vertices':n,'variables':len(ts)+len(qs),'clauses':len(clauses),'elapsed_seconds':round(time.monotonic()-start,3),'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'solver_status':r.returncode}
    if r.returncode==10:
        lits=[int(x) for line in r.stdout.splitlines() if line.startswith('v ') for x in line.split()[1:] if int(x)]
        m={abs(x):x>0 for x in lits};f={t:m[i+1] for i,t in enumerate(ts)}
        flags={q:tuple(f[t] for t in combinations(q,3)) for q in qs}
        assert all(packet(b) for b in flags.values())
        assert all(any(not convex(flags[q]) for q in combinations(s,4)) for s in ps)
        result['triple_bits_lex']=''.join('1' if v else '0' for v in f.values())
        result['packet_quadruples']=len(qs);result['five_subsets_checked']=len(ps)
    else:assert r.returncode==20
    Path(f'independent{n}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
