"""Replay the individually checked N=13 branches in the accompanying status file."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent

def main():
    ap=ArgumentParser()
    ap.add_argument('--checker',type=Path)
    ap.add_argument('--solver',type=Path)
    ap.add_argument('--proof-dir',type=Path)
    ap.add_argument('--temp-dir',type=Path)
    a=ap.parse_args()
    rows=json.loads((HERE/'status.json').read_bytes())['certified']
    with TemporaryDirectory(dir=a.temp_dir) as td:
        temp=Path(td)
        for source in ['small_thresholds.py','probe13.py','split13.py']:
            subprocess.run([sys.executable,HERE/source,temp],check=True)
        for name,entry in rows.items():
            cnf=temp/(name+'.cnf')
            assert sha256(cnf.read_bytes()).hexdigest()==entry['cnf_sha256']
            if a.checker:
                if a.proof_dir:
                    proof=a.proof_dir/entry['proof_name']
                    assert sha256(proof.read_bytes()).hexdigest()==entry['proof_sha256']
                else:
                    if not a.solver:ap.error('supply --solver or --proof-dir')
                    proof=temp/'fresh.blrat'
                    sol=subprocess.run([a.solver,'-q','--lrat',cnf,proof],capture_output=True)
                    assert sol.returncode==20 and b's UNSATISFIABLE' in sol.stdout
                check=subprocess.run([a.checker,cnf,proof],capture_output=True)
                assert check.returncode==20 and b's VERIFIED' in check.stdout
                print(name,'LRAT verified',flush=True)
            else:print(name,'formula digest verified')
if __name__=='__main__':main()
