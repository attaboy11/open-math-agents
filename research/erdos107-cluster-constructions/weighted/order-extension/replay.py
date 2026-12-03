"""Verify the archived one-point exclusion from source, coordinates and LRAT proof."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile


def verify_digest(path, expected):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError(f'{path.name} digest mismatch: {actual}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lrat-check', default='lrat-check')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    data = json.loads((here / 'receipt.json').read_text())
    points = here.parent / 'weighted.points'
    verify_digest(points, data['input_sha256'])
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for name, digest in data['source_sha256'].items():
            source = here / name
            verify_digest(source, digest)
            subprocess.run(['c++', '-O3', '-std=c++17', source, '-o', work / source.stem], check=True)
        cnf = work / 'result.cnf'
        proof = work / 'proof.lrat'
        subprocess.run([work / 'encode', points, cnf], check=True)
        verify_digest(cnf, data['cnf_sha256'])
        subprocess.run([work / 'independent', points, cnf], check=True)
        proof.write_bytes(gzip.decompress((here / 'proof.lrat.gz').read_bytes()))
        verify_digest(proof, data['lrat_sha256'])
        result = subprocess.run([args.lrat_check, cnf, proof], text=True, stdout=subprocess.PIPE, check=True)
        print(result.stdout, end='')
        if 'c VERIFIED' not in result.stdout.splitlines():
            raise ValueError('LRAT checker produced no verified verdict')


if __name__ == '__main__':
    main()
