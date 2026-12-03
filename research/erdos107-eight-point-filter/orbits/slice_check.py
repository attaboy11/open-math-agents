"""Independently specialize the published nine-label rules to two extreme last-point signatures."""
from hashlib import sha256
import json
from rules import HERE,TRIPLES,hits,prep_masks,read_tables

def main():
    old=json.loads((HERE/'previous-clauses.json').read_text())['rules']
    rules=json.loads((HERE/'orbit-clauses.json').read_text())['rules']
    cases=read_tables()
    kept=[i for i,t in enumerate(TRIPLES) if 8 not in t]
    added=[i for i,t in enumerate(TRIPLES) if 8 in t]
    result={}
    for sign in ('+','-'):
        rows=[row for row in cases if all(row[0][u]==sign for u in added)]
        projected={''.join(s[i] for i in kept) for s,*_ in rows}
        masks,universe=prep_masks(rows)
        before=0;after=0;count=0
        for r in old: before|=hits(r['required'],masks,universe)
        for r in rules:
            bitset=hits(r['required'],masks,universe)
            after|=bitset
            count+=bool(bitset)
        assert after==universe
        payload=('\n'.join(sorted(projected))+'\n').encode()
        result[sign]=dict(distinct=len(projected),prior_rule_hits=before.bit_count(),new_rule_hits=after.bit_count(),
                          active_new_rules=count,projected_sha256=sha256(payload).hexdigest())
    assert result['+']==result['-']
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
