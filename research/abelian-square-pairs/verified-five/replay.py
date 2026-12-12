"""With the 3/4-defect verification directory as ../verified, regenerate
the ten five-defect queries. Uses rank encoding only for alternating signs."""
import sys
import pathlib
import rank
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent.parent / 'verified'))
import intervals
destination = pathlib.Path('smt')
destination.mkdir(exist_ok=True)
for signs in intervals.pats(5):
    pat = ''.join('p' if i == 1 else 'm' for i in signs)
    model = rank if pat == 'pmpmp' else intervals
    q = model.smt(signs, klo=4, exact=True)
    (destination/(pat+'.smt2')).write_text(q+'\n')
    out,t = model.solve(q, 300000)
    print(pat, out, t, flush=True)
    if out != 'unsat':
        raise RuntimeError(pat)
