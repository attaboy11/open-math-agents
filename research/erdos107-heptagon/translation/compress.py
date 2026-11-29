"""Extract a smaller witness family from an existing unrestricted translation cover."""
import json,sys
from pathlib import Path
import z3

def compact(path):
    d=json.loads(path.read_text())
    u,v=z3.Reals('u v')
    s=z3.SolverFor('QF_LRA')
    edges=d['facets']
    for i,fs in enumerate(edges):
        s.assert_and_track(z3.Or(*[a*u+b*v+c<0 for a,b,c in fs]),'p'+str(i))
    assert s.check()==z3.unsat
    ids=sorted(int(str(x)[1:]) for x in s.unsat_core())
    d['full_witness_count']=len(edges)
    d['witnesses']=[d['witnesses'][i] for i in ids]
    for k in ['facets','discarded_boundary','samples']:del d[k]
    (path.parent/(path.stem+'-core.json')).write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(path.stem,len(ids))
if __name__=='__main__':compact(Path(sys.argv[1]))
