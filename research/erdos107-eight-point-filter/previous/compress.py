"""Find short orientation clauses relative to the four-point packet axioms, with replayable proofs."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import random

from guard import guards,packet_rows,parity_clauses,embeddings


def base_formula(certificate):
    tests=guards(json.loads(certificate.read_text()))
    triples=list(combinations(range(9),3))
    names={t:i+1 for i,t in enumerate(triples)}
    packet=[]
    for quad in combinations(range(9),4):
        packet.extend(packet_rows([names[t] for t in combinations(quad,3)]))
    real=list(packet);flags=[]
    for terms,odd in tests:
        flag=85+len(flags);flags.append(flag)
        real.extend(parity_clauses([names[t] for t in terms],odd,flag))
    real.append([-i for i in flags])
    return triples,real


def write_cnf(path,nvar,clauses):
    with path.open('w') as f:
        print('p cnf',nvar,len(clauses),file=f)
        for clause in clauses:print(*clause,0,file=f)


def discover(certificate, signature_file):
    from pysat.solvers import Solver
    triples,real=base_formula(certificate)
    signatures=signature_file.read_text().splitlines()
    signatures=[{i+1 if t=='+' else -(i+1) for i,t in enumerate(row)} for row in signatures]
    rng=random.Random(107)
    guards_found=set()
    with Solver(name='cadical195',bootstrap_with=real) as solver:
        for signature in signatures:
            for trial in range(24):
                active=sorted(signature);rng.shuffle(active)
                assert not solver.solve(assumptions=active)
                core=set(solver.get_core())
                for candidate in active:
                    if candidate in core and not solver.solve(assumptions=list(core-{candidate})):
                        core=set(solver.get_core())
                guards_found.add(tuple(sorted(core,key=abs)))
    uncovered=set(range(len(signatures)));picked=[]
    while uncovered:
        def key(rule):
            return (-sum(set(rule)<=signatures[i] for i in uncovered),len(rule),rule)
        rule=min(guards_found,key=key)
        hits=[i for i in uncovered if set(rule)<=signatures[i]]
        assert hits
        picked.append(dict(required=rule,covers=hits))
        uncovered-=set(hits)
    return {'ordered_triples':'lex, one based IDs','rules':picked,
            'note':'Each listed conjunction is impossible for points in increasing x-order. Shortening is heuristic.'}


def append(source,target,n,atlas):
    old=list(combinations(range(9),3)); name={t:i for i,t in enumerate(combinations(range(n),3),1)}
    added=[]
    for labs in embeddings(n):
        mapped=[name[tuple(labs[i] for i in t)] for t in old]
        for r in atlas['rules']:
            added.append([(-1 if v>0 else 1)*mapped[abs(v)-1] for v in r['required']])
    with source.open() as fi,target.open('w') as fo:
        header=fi.readline().split();assert header[:2]==['p','cnf'];nvars,count=map(int,header[2:])
        print('p cnf',nvars,count+len(added),file=fo)
        for line in fi:fo.write(line)
        for clause in added:print(*clause,0,file=fo)
    print('appended',len(added),'clauses, without new variables')


def write_rejections(rules, certificate, output):
    _, real = base_formula(certificate)
    nvar = max(abs(lit) for row in real for lit in row)
    for index, rule in enumerate(rules["rules"]):
        units = [[lit] for lit in rule["required"]]
        write_cnf(output / f"clause-{index}.cnf", nvar, real + units)


HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--discover", action="store_true", help="heuristically rediscover short clauses")
    parser.add_argument("--replay", action="store_true", help="regenerate the four archived proof inputs")
    parser.add_argument("--append", nargs=2, type=Path, metavar=("INPUT", "OUTPUT"))
    parser.add_argument("--certificate", type=Path, default=HERE / "best.json")
    parser.add_argument("--signatures", type=Path, default=HERE / "negative-signatures.txt")
    parser.add_argument("--rules", type=Path, default=HERE / "small-clauses.json")
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    parser.add_argument("--size", type=int, default=33)
    args = parser.parse_args()
    if not (args.discover or args.replay or args.append):
        parser.error("select --discover, --replay or --append")
    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.discover:
        rules = discover(args.certificate, args.signatures)
        (args.out_dir / "small-clauses.json").write_text(json.dumps(rules,indent=2)+"\n")
        print([len(c["required"]) for c in rules["rules"]])
    else:
        rules = json.loads(args.rules.read_text())
    if args.discover or args.replay:
        write_rejections(rules, args.certificate, args.out_dir)
    if args.append:
        if args.append[0].resolve() == args.append[1].resolve():
            parser.error("input and output DIMACS files must differ")
        append(*args.append, args.size, rules)
