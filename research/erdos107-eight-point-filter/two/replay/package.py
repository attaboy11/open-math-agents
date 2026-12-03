"""Build compact, reproducible geometry/LRAT bundles from certified discovery directories."""
import argparse
import io
import json
import tarfile
from pathlib import Path

from audit_subset import parse_dimacs, require, sha


def json_bytes(value):
    return (json.dumps(value,separators=(',',':'))+'\n').encode()


def package(case, dest, points_file):
    meta = json.loads((case/'result.json').read_text())
    require(meta['solver']=='UNSAT' and meta['points_sha256']==sha(points_file.read_bytes()), 'unverified inputs')
    for filename, marker in [('lrat-check.log','c VERIFIED'),('lrat-trim.log','s VERIFIED')]:
        require(marker in (case/filename).read_text().splitlines(), 'missing verification marker in '+filename)
    cnf = (case/'trim.cnf').read_bytes()
    proof = (case/'trim.lrat').read_bytes()
    _, rows = parse_dimacs(cnf)
    indexed = {row:i for i,row in enumerate(rows)}
    origins = {}
    with (case/'origin.jsonl').open() as f:
        for text in f:
            clause, reason = json.loads(text)
            key = tuple(sorted(clause))
            if key in indexed and indexed[key] not in origins:
                origins[indexed[key]] = reason
    meta = {k:meta[k] for k in ('deleted','points_sha256')}
    meta.update(cnf_sha256=sha(cnf),lrat_sha256=sha(proof))
    contents = {'meta.json':json_bytes(meta),'trim.cnf':cnf,'trim.lrat':proof,
                'origins.json':json_bytes(sorted(origins.items()))}
    dest.mkdir(exist_ok=True,parents=True)
    archive = dest/(case.name+'.tar.xz')
    temp = archive.with_suffix('.tmp')
    with tarfile.open(temp,'w:xz',preset=6) as tar:
        for name,data in contents.items():
            info = tarfile.TarInfo(name); info.size=len(data); info.mode=0o644
            tar.addfile(info,io.BytesIO(data))
    temp.replace(archive)
    return {'case':case.name,'bytes':archive.stat().st_size,'clauses':len(rows),'retained_origins':len(origins),'sha256':sha(archive.read_bytes())}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('cases',type=Path,nargs='+')
    ap.add_argument('--dest',type=Path,default=Path(__file__).resolve().parent/'cases')
    ap.add_argument('--points',type=Path,default=Path(__file__).resolve().parent/'compact.points')
    a=ap.parse_args()
    for case in a.cases:
        print(json.dumps(package(case,a.dest,a.points),sort_keys=True),flush=True)


if __name__=='__main__': main()
