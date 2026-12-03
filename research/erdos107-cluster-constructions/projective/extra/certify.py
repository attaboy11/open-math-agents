"""Rebuild the 11 rational-coordinate encodings and independently verify their archived LRATs."""
import argparse
from hashlib import sha256
import subprocess
import gzip
import json
import tempfile
from zipfile import ZipFile
from pathlib import Path

here=Path(__file__).resolve().parent
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def run(args,expect=0):
    result=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode!=expect:
        raise RuntimeError(f'{args[0]} exited {result.returncode}, expected {expect}: {result.stdout}')
    return result.stdout
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cadical',help='regenerate certificates with this solver')
    parser.add_argument('--lrat-check',default='lrat-check')
    parser.add_argument('--baseline',action='store_true',help='verify the original 26 affine charts')
    args=parser.parse_args()
    if args.baseline and args.cadical:
        parser.error('the baseline uses archived original proofs')
    case_dir=here.parent if args.baseline else here
    rows=[]
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        for name,source in [('encode',here/'encode.cpp'),('audit',here.parent/'audit/independent_cnf.cpp')]:
            run(['c++','-O3','-std=c++17',source,'-lgmpxx','-lgmp','-o',work/name])
        for points in sorted((case_dir/'points').glob('*.points')):
            cnf=work/'chart.cnf'
            proof=work/'proof.lrat'
            compressed=here/'proofs'/(points.stem+'.lrat.gz')
            encoded=run([work/'encode',points,cnf]).strip()
            independent=run([work/'audit',points,cnf]).strip().split()
            if len(independent)!=4 or int(independent[1])!=906192:
                raise ValueError('incomplete independent enumeration: '+str(independent))
            if args.cadical:
                run([args.cadical,'-q','--lrat','--no-binary',cnf,proof],expect=20)
                compressed.write_bytes(gzip.compress(proof.read_bytes(),mtime=0))
            elif args.baseline:
                with ZipFile(here.parent/'baseline/proofs.zip') as archive:
                    proof.write_bytes(archive.read(points.stem+'.lrat'))
            else:
                proof.write_bytes(gzip.decompress(compressed.read_bytes()))
            checked=run([args.lrat_check,cnf,proof])
            if 'c VERIFIED' not in checked.splitlines():
                raise RuntimeError(checked)
            row=dict(name=points.stem,points_sha256=digest(points),cnf_sha256=digest(cnf),
                     proof_sha256=digest(proof),convex_hexagons=int(independent[2]),
                     clauses=int(independent[3]),verification='c VERIFIED')
            print(row,flush=True)
            rows.append(row)
        if len(rows)!=(26 if args.baseline else 11):raise ValueError('number of charts is wrong')
    receipt=(here.parent/'baseline' if args.baseline else here)/'receipt.json'
    if args.cadical:
        receipt.write_text(json.dumps(rows,indent=2)+'\n')
    elif rows != json.loads(receipt.read_text()):
        raise ValueError('replayed evidence differs from archive')
if __name__=='__main__':main()
