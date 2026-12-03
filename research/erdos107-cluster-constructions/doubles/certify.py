"""Generate trimmed LRAT certificates or verify bundled cores without any SAT solver."""
import argparse
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,hashlib,json,subprocess
from singular import FullFormula

HERE=Path(__file__).resolve().parent


def digest(obj):
    return hashlib.sha256(json.dumps(obj,separators=(',',':')).encode()).hexdigest()


def require_unsat(cmd):
    p=subprocess.run(list(map(str,cmd)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert p.returncode==20,(cmd,p.returncode,p.stdout[-1200:])
    return p.stdout


def archive(path,items):
    path.write_bytes(gzip.compress(json.dumps(items,separators=(',',':')).encode(),mtime=0))


def lrat(core,lines):
    """Replay positive RUP hints and deletions in a trimmed, text-mode LRAT proof."""
    db={i+1:row for i,row in enumerate(core)}
    empty=False
    last=len(core)
    for line in lines.splitlines():
        row=line.split()
        if row[1]=='d':
            assert row[-1]=='0'
            for raw in row[2:-1]: del db[int(raw)]
            continue
        ids=list(map(int,row))
        idx=ids[0]
        assert idx>last and ids[-1]==0
        last=idx
        sep=ids.index(0)
        new=ids[1:sep]
        assigned={-x for x in new}
        assert not any(-x in assigned for x in assigned)
        hints=ids[sep+1:-1]
        assert hints
        for pos,hint in enumerate(hints):
            assert hint>0
            old=db[hint]
            assert not any(l in assigned for l in old)
            rem=[l for l in old if -l not in assigned]
            if pos==len(hints)-1:
                assert not rem
            else:
                assert len(rem)==1
                assigned.add(rem[0])
        db[idx]=new
        empty|=not new
    assert empty


def generate(f,pts,card,solver,checker,folder):
    files=[folder/name for name in ('original.cnf','full.lrat','trim.lrat','core.cnf')]
    base,raw,proof,core=files
    f.write(base,card)
    require_unsat([solver,'--lrat',base,raw])
    assert b's VERIFIED' in require_unsat([checker,'-a',base,raw,proof,core])
    clauses=f.clauses+f.minimum_splits(card)
    # lrat-trim preserves the full input numbering. Keep the cited input rows and
    # renumber the additions. RUP replay never needs a deletion to be sound.
    steps=[]
    used=set()
    for raw_line in proof.read_text().splitlines():
        words=raw_line.split(maxsplit=2)
        if words[1]=='d': continue
        line=list(map(int,raw_line.split()))
        sep=line.index(0)
        assert line[-1]==0 and all(v>0 for v in line[sep+1:-1])
        used.update(n for n in line[sep+1:-1] if n<=len(clauses))
        steps.append((line[0],line[1:sep],line[sep+1:-1]))
    original=sorted(used)
    mapping={v:i+1 for i,v in enumerate(original)}
    remapped=[]
    for identifier,lits,hints in steps:
        row=[len(mapping)+1]+lits+[0]+[mapping[n] for n in hints]+[0]
        mapping[identifier]=row[0]
        remapped.append(' '.join(map(str,row)))
    return dict(points_sha256=digest(pts),split_count=card,variables=f.nv,
                clauses=len(clauses),core=[clauses[i-1] for i in original],
                proof='\n'.join(remapped)+'\n',polygon_counts=f.polygon_counts)


def verify(f,pts,row):
    assert row['points_sha256']==digest(pts)
    clauses=f.clauses+f.minimum_splits(row['split_count'])
    assert len(clauses)==row['clauses'] and f.nv==row['variables']
    basis={tuple(cl) for cl in clauses}
    assert all(tuple(cl) in basis for cl in row['core'])
    lrat(row['core'],row['proof'])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,default=HERE/'centers.json')
    p.add_argument('--archive',type=Path,default=HERE/'sharp-certificates.json.gz')
    p.add_argument('--selected',default='')
    p.add_argument('--splits',type=int,default=15)
    p.add_argument('--generate',action='store_true')
    p.add_argument('--solver',default='cadical')
    p.add_argument('--checker',default='lrat-trim')
    args=p.parse_args()
    items={} if args.generate else json.loads(gzip.decompress(args.archive.read_bytes()))
    selected=[r for r in json.loads(args.inputs.read_text()) if args.selected in r['name']]
    for row in selected:
        name,pts=row['name'],row['points']
        f=FullFormula(pts)
        if args.generate:
            with TemporaryDirectory() as folder:
                r=generate(f,pts,args.splits,args.solver,args.checker,Path(folder))
                verify(f,pts,r)
                items[name]=r
                archive(args.archive,items)
        else:
            assert items[name]['split_count']==args.splits
            verify(f,pts,items[name])
        print(name,'verified',len(items[name]['core']),'core clauses',flush=True)
    if not args.selected:
        assert set(items)=={r['name'] for r in selected}


if __name__=='__main__':
    main()
