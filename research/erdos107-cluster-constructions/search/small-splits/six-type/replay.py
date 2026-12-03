"""Verify the old six-center core's one-point extension certificate."""
from pathlib import Path
import subprocess,argparse,tempfile,gzip,hashlib,json
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__);p.add_argument('lrat_check',type=Path);p.add_argument('--cadical',type=Path)
a=p.parse_args()
def ok(cmd,code=0):
 r=subprocess.run(list(map(str,cmd)),capture_output=True,text=True);assert r.returncode==code,(r.stdout,r.stderr)
 return r.stdout+r.stderr
with tempfile.TemporaryDirectory() as tmp:
 w=Path(tmp);src=root.parent.parent;d=w/'case.cnf';trace=w/'trace.lrat';pts=root/'core.points'
 for item in ('encode','independent'):ok(['c++','-O3','-std=c++17',src/(item+'.cpp'),'-o',w/item])
 ok([w/'encode',pts,d]);geo=ok([w/'independent',pts,d]).split()
 packed=root/'trace.lrat.gz'
 if a.cadical:
  ok([a.cadical.resolve(),'-q','--no-binary','--lrat',d,trace],20)
  packed.write_bytes(gzip.compress(trace.read_bytes(),mtime=0))
 else:trace.write_bytes(gzip.decompress(packed.read_bytes()))
 assert 'c VERIFIED' in ok([a.lrat_check.resolve(),d,trace]).splitlines()
 print(json.dumps(dict(points_sha256=hashlib.sha256(pts.read_bytes()).hexdigest(),clauses=int(geo[3]),hexagons=int(geo[2]),old_six_subsets=int(geo[1]),cnf_sha256=hashlib.sha256(d.read_bytes()).hexdigest(),trace_sha256=hashlib.sha256(trace.read_bytes()).hexdigest(),status='verified UNSAT'),indent=2))
