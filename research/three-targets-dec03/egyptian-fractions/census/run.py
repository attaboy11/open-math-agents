"""Regenerate and independently validate the census with no external Python modules."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent

def main():
    ap=ArgumentParser()
    ap.add_argument('--quick',action='store_true',help='run through 100 million rather than one billion')
    args=ap.parse_args()
    limit=100_000_000 if args.quick else 1_000_000_000
    receipt=HERE/('receipt.json' if args.quick else 'receipt-1b.json')
    with TemporaryDirectory() as td:
        root=Path(td)
        exe=root/'census';csv=root/'witnesses.csv'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
        with csv.open('w') as out:
            subprocess.run([str(exe),str(limit),'150','24'],stdout=out,check=True)
        out=subprocess.run([sys.executable,str(HERE/'verify.py'),'--limit',str(limit),'--csv',str(csv)],
                           stdout=subprocess.PIPE,check=True)
        assert out.stdout==receipt.read_bytes()
        if not args.quick:
            assert sha256(csv.read_bytes()).hexdigest()=='70b1b39e66a7ddd573af03ed275d12d66f692d7120f4f866a9a29c521b6d46c0'
        print(f'{limit}: complete independently verified census; receipt {sha256(out.stdout).hexdigest()}')
    rec=subprocess.run([sys.executable,str(HERE/'record.py')],stdout=subprocess.PIPE,check=True)
    assert rec.stdout==(HERE/'record.json').read_bytes()
    print('Exact record lower and upper verified.')

if __name__=='__main__':main()
