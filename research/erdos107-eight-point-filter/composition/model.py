"""Check a complete 32-variable-label instance against every original search clause."""
from pathlib import Path
from itertools import combinations
import hashlib
import json
from baseline import Encoding
from compose import triples,validate
from extend import old_clauses


def run(file, assignment_path=None):
    data=json.loads(file.read_text()); n=data["n"]
    e=Encoding(n,7,Path("unused"),packet_mode="four")
    signs=data["listed_signs_lex"]; raw=dict(zip(triples(n),signs,strict=True))
    truth={i:signs[i-1]=='+' for i in e.signs.values()}
    # Dynamic programming, per endpoint pair and last turn. Lengths used by the
    # CNF count the initial endpoint, the final endpoint, and all internal ones.
    longest={};ends={}
    for a in range(n):
        for c in range(a+2,n):
            for b in range(a+1,c):
                for s in (1,-1):
                    init=3 if (raw[a,b,c]=='+')==(s>0) else 0
                    prior=max((longest[s,a,x,b] for x in range(a+1,b) if (raw[x,b,c]=='+')==(s>0)),default=0)
                    value=max(init,prior+1 if prior else 0)
                    longest[s,a,b,c]=value
                    ends[s,a,c]=max(ends.get((s,a,c),0),value)
    for _ in e.clauses():pass
    for (s,a,b,c,length),v in e.chains.items():truth[v]=longest.get((s,a,b,c),0)>=length
    for (s,a,c,length),v in e.endpoints.items():truth[v]=ends.get((s,a,c),0)>=length
    assert set(truth)==set(range(1,e.next_id+1))
    def holds(clause):return any(truth[abs(v)]==(v>0) for v in clause)
    tally={}
    for name,row in e.clauses():
        assert holds(row),(name,row)
        tally[name]=1+tally.get(name,0)
    rules=json.loads((file.parent/'previous-rules.json').read_text())['rules']
    added=list(old_clauses(n,e.signs,rules));assert all(holds(clause) for clause in added)
    bits=''.join('1' if truth[v] else '0' for v in range(1,e.next_id+1))
    if assignment_path is not None:
        with assignment_path.open('w') as output:
            output.write('s SATISFIABLE\n')
            for start in range(1,e.next_id+1,16):
                values=[str(v if truth[v] else -v) for v in range(start,min(start+16,e.next_id+1))]
                if start+16>e.next_id:values.append('0')
                output.write('v '+' '.join(values)+'\n')
    return dict(labels=n,triangle_signs=len(raw),variables=len(bits),clause_families=tally,
                previous_geometric_clauses=len(added),total_satisfied=sum(tally.values())+len(added),
                complete_model_ascii01_sha256=hashlib.sha256(bits.encode()).hexdigest())
if __name__=='__main__':
    p=Path(__file__).resolve().parent
    import argparse
    parser=argparse.ArgumentParser(); parser.add_argument('--assignment',type=Path)
    args=parser.parse_args()
    print(json.dumps(run(p/'n32.json',args.assignment),indent=2))
