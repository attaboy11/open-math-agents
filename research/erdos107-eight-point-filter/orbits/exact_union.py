"""Enumerate packet-compatible assignments triggering any selected short exclusion."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from pysat.solvers import Solver
from rules import HERE,packets,read_tables

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--receipt',type=Path,default=HERE/'union-summary.json')
    args=p.parse_args()
    rows=json.loads((HERE/'previous-clauses.json').read_text())['rules']+json.loads((HERE/'orbit-clauses.json').read_text())['rules']
    expected={s for s,_,_,_ in read_tables()}
    found=set();maximum=0
    with Solver(name='cadical195',bootstrap_with=list(packets())) as s:
        for record in rows:
            n=0
            while s.solve(assumptions=record['required']):
                model=s.get_model()[:84]
                signs=''.join('+' if v>0 else '-' for v in model)
                assert signs not in found
                found.add(signs);s.add_clause([-v for v in model]);n+=1
            maximum=max(n,maximum)
    diff=found-expected
    out=dict(distinct_triggers=len(found),distinct_orbit=len(expected),extra=len(diff),missed=len(expected-found),
             maximum_new_tables_for_one_rule=maximum,signs_sha256=sha256(('\n'.join(sorted(found))+'\n').encode()).hexdigest())
    args.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
    if diff:args.receipt.with_name('extra-tables.txt').write_text('\n'.join(sorted(diff))+'\n')
    assert expected<=found
if __name__=='__main__':main()
