"""Replay the geometric implications and the corresponding LRAT proof files."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent


def run(*cmd, marker=None):
    result = subprocess.run(cmd, check=True, capture_output=True, text=True)
    if marker and marker not in result.stdout.splitlines():
        raise RuntimeError(f"Missing checker verdict {marker}")


def replay(work, checker):
    src = ROOT/'src'
    encode, verify = work/'encode', work/'verify'
    for source, target in [('encode.cpp', encode), ('verify_geometry.cpp', verify)]:
        run('g++', '-O2', '-std=c++17', src/source, '-o', target)
    with zipfile.ZipFile(ROOT/'certificates.zip') as archive:
        for entry in archive.infolist():
            path = Path(entry.filename)
            if path.is_absolute() or '..' in path.parts:
                raise ValueError(path)
        archive.extractall(work)
    for entry in json.loads((ROOT/'receipts/geometry-receipt.json').read_text())['cases']:
        name = entry['case']
        points = ROOT/'points'/(name+'.points')
        cnf, trace = work/(name+'.cnf'), work/'one'/(name+'.lrat')
        run(encode, points, cnf)
        run(verify, points, cnf)
        for path, key in [(cnf,'cnf_sha256'), (trace,'lrat_sha256'), (points,'points_sha256')]:
            assert hashlib.sha256(path.read_bytes()).hexdigest() == entry[key]
        run(checker, cnf, trace, marker='c VERIFIED')
        run(checker, work/'compact'/(name+'.cnf'), work/'compact'/(name+'.lrat'), marker='c VERIFIED')
        print(f'{name} one-point and partial-sign certificates passed', flush=True)
    run(sys.executable, src/'verify_partial.py', work/'compact', ROOT/'points')
    for folder in sorted((work/'multiple').iterdir()):
        old = folder/'core.points'
        data = json.loads((folder/'result.json').read_text())
        drop = data['deleted'] if isinstance(data['deleted'], list) else [data['deleted']]
        reference = (ROOT/'points'/data['background']).read_text().splitlines()
        assert [v for i,v in enumerate(reference) if i not in drop] == old.read_text().splitlines()
        run(encode, old, folder/'one.cnf')
        run(verify, old, folder/'one.cnf')
        auditor = 'audit_multi.py' if (folder/'origin.jsonl').exists() else 'audit_joint.py'
        run(sys.executable, src/auditor, folder)
        run(checker, folder/'proof.cnf', folder/'proof.lrat', marker='c VERIFIED')
        print(f'{folder.name} geometric implications and refutation passed', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lrat_check', type=Path, help='path to compiled drat-trim lrat-check executable')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        replay(Path(d), args.lrat_check.resolve())
