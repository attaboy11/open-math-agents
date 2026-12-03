"""Try every slot for one extra label in a complete signed-triple example."""
import argparse, json
from itertools import combinations
from pathlib import Path
from compose import triples, validate, stats
from baseline import Encoding


def old_clauses(n,signs,rules):
    for step in range(1,(n-1)//8+1):
        for start in range(n-8*step):
            ids=[signs[tuple(start+i*step for i in t)] for t in triples(9)]
            for rule in rules:
                yield [-ids[v-1] if v>0 else ids[-v-1] for v in rule['required']]


def extend(src, dest, conflicts):
    from pysat.solvers import Solver
    data=json.loads(src.read_text());old=data['listed_signs_lex'];n=data['n']+1
    rules=json.loads((Path(__file__).parent/'previous-rules.json').read_text())['rules']
    e=Encoding(n,7,Path('unused'),packet_mode="four")
    counts={}
    with Solver(name='cadical195') as s:
        for name,row in e.clauses():s.add_clause(row)
        for row in old_clauses(n,e.signs,rules):s.add_clause(row)
        for slot in range(n):
            perm=[i for i in range(n) if i!=slot]
            units=[e.signs[tuple(perm[j] for j in t)]*(1 if sign=='+' else -1) for t,sign in zip(triples(n-1),old,strict=True)]
            s.conf_budget(conflicts);answer=s.solve_limited(assumptions=units)
            counts[slot]=answer
            print(n,slot,answer,flush=True)
            if answer:
                model=s.get_model();mask=''.join('+' if model[v-1]>0 else '-' for v in e.signs.values())
                assert validate(n,mask,rules)
                hull=stats(n,mask);assert hull[2]<7
                result=dict(n=n,listed_signs_lex=mask,max_cup=hull[0],max_cap=hull[1],largest_convex=hull[2],
                            nonrealizable_subsequence=[perm[i] for i in data['nonrealizable_subsequence']],
                            ringel_seed=data['ringel_seed'],inserted_slot=slot)
                dest.write_text(json.dumps(result,indent=2)+'\n')
                break
    return counts

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--budget',type=int,default=10000);args=p.parse_args()
    done=extend(args.input,args.output,args.budget)
    args.output.with_suffix('.trials.json').write_text(json.dumps(done,indent=2)+'\n')
