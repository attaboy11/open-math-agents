#!/usr/bin/env python3
"""Compile both Hanoi solvers; compare their exact distances with the saved results."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent


def run(args, cwd, capture=False):
    print('+', ' '.join(map(str, args)), flush=True)
    result = subprocess.run(list(map(str, args)), cwd=cwd, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    if capture:
        print(result.stdout, end='', flush=True)
    return result.stdout


def digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--disks', type=int, default=24, choices=range(20, 25))
    ap.add_argument('--base', type=int, default=20, choices=range(15, 21))
    ap.add_argument('--raw16', action='store_true', help='also visit all 4^16 ordinary configurations')
    ap.add_argument('--forward-only', action='store_true', help='skip the independent backward terminal-column check')
    ap.add_argument('--out', type=Path, help='keep the generated matrix checkpoint and binary distance vectors in this directory')
    args = ap.parse_args()
    if args.base > args.disks - 1:
        ap.error('the matrix base must be smaller than the number of disks')
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        work = args.out.resolve() if args.out else folder
        work.mkdir(parents=True, exist_ok=True)
        programs = ['compressed', 'lift', 'portal']
        if not args.forward_only:
            programs.append('backward')
        if args.raw16:
            programs.append('raw_layers')
        for name in programs:
            run([os.environ.get('CXX','c++'), '-std=c++20', '-O3', '-march=native',
                 '-Wall', '-Wextra', SOURCE/(name+'.cpp'), '-o', folder/name], work)
        run([sys.executable, SOURCE/'verify.py', folder/'portal'], work)
        run([folder/'portal', 8, '--validate-matrix'], work)
        if args.raw16:
            raw = work/'raw16.u32le'
            run([folder/'raw_layers', 16, raw], work)
            assert digest(raw) == 'c22aeb6ad1e10422c6cf1c6718dc513e148904db53dbab84d895c8155b446e78'

        expected = {row['disks']:row for row in json.loads((SOURCE/'results.json').read_text())}
        checkpoint = work/f'checkpoint-{args.base}.bin'
        run([folder/'compressed', args.base, '--save', checkpoint, '--vectors', work], work)
        output = run([folder/'lift', args.base, args.disks-1, work, checkpoint], work, True)
        seen = set()
        for line in output.splitlines():
            got = dict(re.findall(r'([A-Za-z_0-9]+)=([0-9.]+)',line))
            d = int(got['m']) + 1
            if d not in expected:
                continue
            row = expected[d]
            checksum = digest(work/f'lift-{d-1}.u32le')
            assert checksum == row['gate_vector_sha256'], (d,'forward gate-vector digest')
            for name,field in [('A1','adjacent'),('A2','opposite'),('A3','three_steps'),
                               ('sum','gate_distance_sum'),('adjacent_minimizers','adjacent_minimizers')]:
                assert int(got[name]) == row[field], (d,field)
            seen.add(d)
        requested = list(range(max(20, args.base+1), args.disks+1))
        assert seen == set(requested)
        if not args.forward_only:
            for d in requested:
                line = run([folder/'backward', args.base, d, 0, checkpoint], work, True)
                numbers = {int(k):int(v) for k,v in re.findall(r'clockwise=(\d+) exact_corner=(\d+)',line)}
                row = expected[d]
                assert numbers == {1:row['adjacent'],2:row['opposite'],3:row['three_steps']}, d
                if d+1 in expected:
                    assert digest(work/f'backward-gates-{d}.u32le') == expected[d+1]['gate_vector_sha256'], d
        run([sys.executable, SOURCE/'gate_insertion.py', work, '--last', args.disks-1], work)
        print(f'Checked all requested results through {args.disks} disks.', flush=True)


if __name__ == '__main__':
    main()
