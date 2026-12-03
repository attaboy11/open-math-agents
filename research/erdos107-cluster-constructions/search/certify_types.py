"""Certify single-point extensions for all realizations of each retained background."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from zipfile import ZipFile,ZIP_DEFLATED
import argparse,subprocess,json
root=Path(__file__).resolve().parent
def call(args,expected):
    r=subprocess.run([str(a) for a in args],capture_output=True,check=False)
    if r.returncode!=expected:raise RuntimeError((r.returncode,r.stdout[-120:],r.stderr[-120:]))
    return (r.stdout+r.stderr).decode()
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('checker',type=Path);parser.add_argument('--solver',type=Path)
    a=parser.parse_args();checker=a.checker.resolve();solver=a.solver.resolve() if a.solver else None
    rows=[]
    with TemporaryDirectory() as tmp:
        w=Path(tmp);enc=w/'encode';ind=w/'independent'
        for f,out in [('encode.cpp',enc),('independent.cpp',ind)]:call(['c++','-std=c++17','-O3',root/f,'-o',out],0)
        bundle=root/'proof-traces.zip'
        with ZipFile(bundle,'w' if solver else 'r',compression=ZIP_DEFLATED,compresslevel=6) as z:
            for case in json.loads((root/'results.json').read_text()):
                name=case['name'];P=root/f'core-{name}.points';cnf=w/'test.cnf';trace=w/'proof.lrat'
                call([enc,P,cnf],0);geometry=call([ind,P,cnf],0).split()
                assert int(geometry[1])==906192 and int(geometry[2])==case['hexagons']
                if solver:
                    call([solver,'-q','--lrat','--no-binary',cnf,trace],20)
                    z.write(trace,name+'.lrat')
                else:trace.write_bytes(z.read(name+'.lrat'))
                assert 'c VERIFIED' in call([checker,cnf,trace],0).splitlines()
                rows.append(dict(name=name,cnf_sha256=sha256(cnf.read_bytes()).hexdigest(),lrat_sha256=sha256(trace.read_bytes()).hexdigest(),clauses=int(geometry[3]),old_hexagons=int(geometry[2]),status='independently audited geometry and verified UNSAT'))
    output=json.dumps(rows,indent=2)+'\n'
    if solver:(root/'type-certificates.json').write_text(output)
    else:assert output==(root/'type-certificates.json').read_text()
    print('All',len(rows),'order-type extension certificates are verified.')
if __name__=='__main__': main()
