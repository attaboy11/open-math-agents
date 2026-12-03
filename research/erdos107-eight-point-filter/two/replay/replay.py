"""Reconstruct and verify every input axiom of the selected compact LRAT packages."""
import argparse
import json
import os
import subprocess
import tarfile
import tempfile
from pathlib import Path

from audit_subset import audit, require, sha


def replay(path, points, work, encoder, verifier, checker, trim):
    members = ('meta.json','origins.json','trim.cnf','trim.lrat')
    with tarfile.open(path,'r:xz') as tf:
        require(sorted(tf.getnames())==sorted(members), 'unexpected archive contents')
        data={key:tf.extractfile(key).read() for key in members}
    meta = json.loads(data['meta.json'])
    cnf, proof = data['trim.cnf'], data['trim.lrat']
    require(sha(cnf)==meta['cnf_sha256'] and sha(proof)==meta['lrat_sha256'], 'proof input hash mismatch')
    counts = audit(points,meta,cnf,json.loads(data['origins.json']),work,encoder,verifier)
    cnf_file, proof_file = work/'trim.cnf',work/'trim.lrat'
    cnf_file.write_bytes(cnf); proof_file.write_bytes(proof)
    result = subprocess.run([checker,cnf_file,proof_file],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    require(result.returncode==0 and b'c VERIFIED' in result.stdout.splitlines(), 'lrat-check did not verify the compact pair')
    if trim:
        result = subprocess.run([trim,'--no-trim',cnf_file,proof_file],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        require(result.returncode==20 and b's VERIFIED' in result.stdout.splitlines(), 'lrat-trim did not verify the compact pair')
    return {'case':path.name,'deletions':meta['deleted'],**counts,'lrat_check':'VERIFIED',
            'lrat_trim':'VERIFIED' if trim else 'not run'}


def main():
    root=Path(__file__).resolve().parent
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('archives',nargs='*',type=Path)
    ap.add_argument('--points',type=Path,default=root/'compact.points')
    ap.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    ap.add_argument('--lrat-check',default=os.environ.get('LRAT_CHECK','lrat-check'))
    ap.add_argument('--lrat-trim',default=os.environ.get('LRAT_TRIM'))
    a=ap.parse_args()
    cases=a.archives or sorted((root/'cases').glob('*.tar.xz'))
    require(cases, 'no case packages specified or found')
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp); encoder=work/'encode'; verifier=work/'verify_foundation'
        for stem,exe in [('encode',encoder),('verify_foundation',verifier)]:
            subprocess.run([a.cxx,'-std=c++17','-O3',root/(stem+'.cpp'),'-o',exe],check=True)
        for path in cases:
            print(json.dumps(replay(path,a.points,work,encoder,verifier,a.lrat_check,a.lrat_trim),sort_keys=True),flush=True)


if __name__=='__main__': main()
