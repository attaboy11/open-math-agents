"""Check the archived orbit and short-clause certificates using only public inputs."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import zip_longest
import gzip
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from rules import HERE, encode, formula, reindex, source_guards
from verify import main as verify_tables

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--compiler',default='c++')
    ap.add_argument('--lrat-check',type=Path,help='verify all 4,462 archived LRAT certificates independently')
    args=ap.parse_args()
    with TemporaryDirectory() as temp:
        root=Path(temp)
        def compile_one(stem):
            out=root/stem
            subprocess.run([args.compiler,'-std=c++17','-O3',str(HERE/(stem+'.cpp')),'-o',out],check=True)
            return out
        tables=HERE/'tables.txt'
        projection_stats=root/'pure.log'
        proc=subprocess.run([compile_one('orbit'),projection_stats],input=(HERE/'source-signs.txt').read_bytes(),capture_output=True,check=True)
        assert proc.stdout==tables.read_bytes() and proc.stderr==(HERE/'enum.log').read_bytes()
        assert projection_stats.read_bytes()==(HERE/'pure.log').read_bytes()
        assert verify_tables()==json.loads((HERE/'orbit-summary.json').read_text())
        new=json.loads((HERE/'orbit-clauses.json').read_text())['rules']
        old=json.loads((HERE/'previous-clauses.json').read_text())['rules']
        required=''.join(' '.join(map(str,r['required']))+' 0\n' for r in old+new)
        packet=subprocess.run([compile_one('packet_cover'),tables],input=required,capture_output=True,text=True,check=True)
        assert packet.stdout==(HERE/'packet-cover.log').read_text()
        print(proc.stderr.decode().strip(),flush=True)
        print(packet.stdout.strip(),flush=True)
        if args.lrat_check:
            guards=source_guards(json.loads((HERE/'ringel-products.json').read_text()))
            cf=root/'formula.cnf';lf=root/'proof.lrat';n=0
            with gzip.open(HERE/'proofs.jsonl.gz','rt') as stream:
                for k,(rule,line) in enumerate(zip_longest(new,stream)):
                    assert rule is not None and line is not None
                    i,cs,ls,proof=json.loads(line)
                    assert i==k and sha256(proof.encode()).hexdigest()==ls
                    raw=encode(formula(reindex(guards,rule['permutation']))+[[v] for v in rule['required']])
                    assert sha256(raw).hexdigest()==cs
                    cf.write_bytes(raw);lf.write_text(proof)
                    result=subprocess.run([args.lrat_check,cf,lf],capture_output=True,text=True)
                    assert result.returncode==0 and 'c VERIFIED' in result.stdout.splitlines(),(i,result.stdout)
                    n+=1
            print('independently verified LRAT proofs',n,flush=True)
if __name__=='__main__':main()
