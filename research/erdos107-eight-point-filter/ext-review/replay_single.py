"""Verify the seven compact one-point certificates without a SAT solver."""
import argparse
from pathlib import Path
from hashlib import sha256
import subprocess
import tempfile
import zipfile
import json
from audit_partial import verify

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('lrat_check',type=Path)
    args=p.parse_args()
    checker=args.lrat_check.resolve();base=Path(__file__).resolve().parent
    source=base/'compact.points'
    assert sha256(source.read_bytes()).hexdigest()=='97bd48fd4bf84e38ce1e5273d08ccd8560276e64fcc17b72840c9bac8b72ffc2'
    points=source.read_text().splitlines()
    with tempfile.TemporaryDirectory() as t, zipfile.ZipFile(base/'single-certificates.zip') as z:
        w=Path(t)
        for drop in [10,11,12,13,14,15,32]:
            stem=f'd{drop}';name=w/stem
            for suffix in ['.cnf','.json','.lrat']:
                name.with_suffix(suffix).write_bytes(z.read(stem+suffix))
            old=w/'core.points';old.write_text(''.join(v+'\n' for i,v in enumerate(points) if i!=drop))
            cert=verify(name,old)
            run=subprocess.run([checker,name.with_suffix('.cnf'),name.with_suffix('.lrat')],capture_output=True,text=True,check=True)
            assert 'c VERIFIED' in run.stdout.splitlines()
            print(json.dumps(cert))
if __name__=='__main__':main()
