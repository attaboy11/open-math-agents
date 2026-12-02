"""Compare CNF satisfiability with exact straight-line examples at the ES(4) boundary."""
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from encode import Encoding
import json
import subprocess

SOLVER='cadical'

def turn(pts,a,b,c):
    u,v,w=(pts[t] for t in (a,b,c))
    return (v[0]-u[0])*(w[1]-u[1])-(v[1]-u[1])*(w[0]-u[0])

def convex(pts, seq):
    sides=[]
    for ordered in (seq,seq[::-1]):
        hull=[]
        for p in ordered:
            while len(hull)>=2 and turn(pts,*hull[-2:],p) <= 0: hull.pop()
            hull.append(p)
        sides += hull[:-1]
    return len(sides)==len(seq)

def sign_tests():
    # Enumerate all general-position permutations on five equally spaced vertical lines.
    # A complete truth assignment to all triple signs is sent to the SAT checker.
    n=5; k=4; results={'with_convex_four':0,'without_convex_four':0}
    with TemporaryDirectory() as t:
        path=Path(t)/'small.cnf'
        for n in (4,5):
            for heights in permutations(range(n)):
                pts=list(enumerate(heights));tri=list(combinations(range(n),3));turns=[turn(pts,*trip) for trip in tri]
                if 0 in turns:continue
                e=Encoding(n,k,path);e.write()
                clauses=path.read_text().splitlines()[1:]+[str(i if x>0 else -i)+' 0' for i,x in enumerate(turns,1)]
                path.write_text(f'p cnf {e.next_id} {len(clauses)}\n'+'\n'.join(clauses)+'\n')
                expected=not any(convex(pts,z) for z in combinations(range(n),k))
                ret=subprocess.run([SOLVER,'-q',str(path)],capture_output=True,timeout=5).returncode
                assert ret==(10 if expected else 20),(pts,ret,expected)
                results['without_convex_four' if expected else 'with_convex_four']+=1
        out=[]
        for n,k in [(4,4),(5,4),(8,5),(9,5)]:
            e=Encoding(n,k,path);e.write();z=subprocess.run([SOLVER,'-q','-t','8',str(path)],capture_output=True)
            out.append((n,k,z.returncode))
            if n<=5 or n==8: assert z.returncode==({4:10,5:20,8:10}[n])
    return dict(realized_direct_sign_assignments=results,unrestricted_small=out)
if __name__=='__main__':print(json.dumps(sign_tests(),indent=2))
