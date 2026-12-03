"""Enumerate the nine-label obstructions or regenerate their completeness CNF."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from guard import guards, packet_rows

HERE = Path(__file__).resolve().parent


def formula(tests, names):
    cnf = []
    for four in combinations(range(9), 4):
        cnf.extend(packet_rows([names[triple] for triple in combinations(four, 3)]))
    for terms, odd in tests:
        ids = [names[triple] for triple in terms]
        for assignment in product((0, 1), repeat=len(ids)):
            if sum(assignment) % 2 != odd:
                cnf.append([-v if bit else v for v, bit in zip(ids, assignment)])
    return cnf


def enumerate_models(cnf, size):
    from pysat.solvers import Solver

    found = []
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        while solver.solve():
            projection = solver.get_model()[:size]
            if [abs(lit) for lit in projection] != list(range(1, size+1)):
                raise ValueError("unexpected orientation-variable ordering in PySAT model")
            found.append("".join("+" if lit > 0 else "-" for lit in projection))
            solver.add_clause([-lit for lit in projection])
    return sorted(found)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE / "best.json")
    parser.add_argument("--ringel", type=Path, default=HERE / "ringel-input.json")
    parser.add_argument("--replay", type=Path, metavar="SIGNATURES",
                        help="check a saved list and rebuild its completeness CNF without PySAT")
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    triples = list(combinations(range(9), 3))
    names = {t: i+1 for i,t in enumerate(triples)}
    tests = guards(json.loads(args.certificate.read_text()))
    cnf = formula(tests, names)
    signatures = (args.replay.read_text().splitlines() if args.replay
                  else enumerate_models(cnf, len(triples)))
    if sorted(set(signatures)) != signatures:
        raise ValueError("expected sorted, distinct signatures")
    ringel = "".join("+" if v > 0 else "-" for v in json.loads(args.ringel.read_text())["signs"])
    if ringel not in signatures:
        raise ValueError("the named input instance is missing")
    blocks = []
    for row in signatures:
        if len(row) != len(triples) or set(row) - {"+", "-"}:
            raise ValueError("malformed sign assignment")
        def literal_true(lit):
            return (row[abs(lit)-1] == "+") == (lit > 0)
        if not all(any(map(literal_true, clause)) for clause in cnf):
            raise ValueError("listed assignment does not satisfy the packet and parity constraints")
        blocks.append([-i if bit == "+" else i for i,bit in enumerate(row, 1)])
    payload = "\n".join(signatures)+"\n"
    if not args.replay:
        (args.out_dir / "negative-signatures.txt").write_text(payload)
    final = cnf + blocks
    with (args.out_dir / "count.cnf").open("w") as out:
        print("p cnf",len(triples),len(final),file=out)
        for clause in final:
            print(*clause,0,file=out)
    action = "listed" if args.replay else "enumerated"
    print(action,len(signatures),sha256(payload.encode()).hexdigest())


if __name__ == "__main__":
    main()
