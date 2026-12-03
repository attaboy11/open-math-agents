"""Find violated eight-label clauses at arbitrary, possibly unequal, label distances."""
from itertools import combinations
from math import comb
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile

def main():
    here=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(description=__doc__);g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--orientation',type=Path,help='JSON with n, listed_signs_lex')
    g.add_argument('--solver-model',type=Path,help='standard SAT output with v lines (supply --points)')
    g.add_argument('--drawing',type=Path,help='integer x y per row; ordered by increasing x')
    p.add_argument('--points',type=int);p.add_argument('--scanner',type=Path,help='already built separate.cpp')
    p.add_argument('--out',type=Path);p.add_argument('--append',nargs=2,type=Path,metavar=('BASE_CNF','OUTPUT_CNF'))
    a=p.parse_args();book=json.loads((here/'eight-rules.json').read_text())
    if a.orientation:
        data=json.loads(a.orientation.read_text());n=data['n'];w=data['listed_signs_lex']
    elif a.drawing:
        pts=sorted(tuple(map(int,l.split())) for l in a.drawing.read_text().splitlines() if l.strip())
        n=len(pts)
        if len({x for x,y in pts})!=n:raise ValueError('Drawing requires distinct x coordinates')
        det=[(x2-x1)*(y3-y1)-(y2-y1)*(x3-x1) for (x1,y1),(x2,y2),(x3,y3) in combinations(pts,3)]
        if not all(det):raise ValueError('non-general-position drawing')
        w=''.join('+' if d>0 else '-' for d in det)
    else:
        n=a.points
        if n is None:raise ValueError('supply --points for a model')
        values={}
        for row in a.solver_model.read_text().splitlines():
            tokens=row.split()
            if not tokens or tokens[0]!='v':continue
            for token in tokens[1:]:
                v=int(token)
                if v==0 or abs(v)>comb(n,3):continue
                if abs(v) in values and values[abs(v)]!=(v>0):raise ValueError('inconsistent variable')
                values[abs(v)]=v>0
        w=''.join('+' if values[i] else '-' for i in range(1,comb(n,3)+1))
    if not 8<=n<=64 or len(w)!=comb(n,3) or set(w)-set('+-'):raise ValueError('invalid sign table')
    names={t:i for i,t in enumerate(combinations(range(n),3),1)}
    payload=f"{n}\n{w}\n{len(book['tables'])}\n"+'\n'.join(book['tables'])+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        exe=a.scanner.resolve() if a.scanner else Path(tmp)/'scan'
        if not a.scanner:subprocess.run(['c++','-O3','-std=c++17',str(here/'separate.cpp'),'-o',str(exe)],check=True)
        r=subprocess.run([str(exe)],input=payload,text=True,capture_output=True,check=True)
    tested,hits=map(int,r.stderr.split()); assert tested==comb(n,8)
    cases=[]
    for row in r.stdout.splitlines():
        *labels,key=map(int,row.split())
        ids=[names[t] for t in combinations(labels,3)]
        sub=''.join(w[v-1] for v in ids)
        assert sub==book['tables'][key]
        ruleid,rule=next((i,rule) for i,rule in enumerate(book['rules'])
                          if all((sub[abs(v)-1]=='+')==(v>0) for v in rule['required']))
        clause=[-ids[v-1] if v>0 else ids[-v-1] for v in rule['required']]
        assert not any((w[abs(v)-1]=='+')==(v>0) for v in clause)
        cases.append({'labels':labels,'table':key,'rule':ruleid,'blocking_clause':clause})
    assert len(cases)==hits
    if a.append:
        src,dst=a.append
        if src.resolve()==dst.resolve():raise ValueError('use a separate output file')
        from shutil import copyfileobj
        with src.open('rb') as fi,dst.open('wb') as fo:
            prefix,kind,nvar,nrows=fi.readline().split()
            assert (prefix,kind)==(b'p',b'cnf') and int(nvar)>=comb(n,3)
            unique=sorted({tuple(c['blocking_clause']) for c in cases})
            fo.write(f'p cnf {int(nvar)} {int(nrows)+len(unique)}\n'.encode());copyfileobj(fi,fo)
            for clause in unique:fo.write((' '.join(map(str,clause))+' 0\n').encode())
    report=dict(n=n,eight_subsets_tested=tested,violations=hits,cases=cases,
                sorted_signs_sha256=hashlib.sha256(w.encode()).hexdigest())
    text=json.dumps(report,indent=2)+'\n'
    if a.out:a.out.write_text(text)
    else:print(text,end='')
if __name__=='__main__':main()
