"""Compile both exact integer checks and replay the validated seed family."""
import os
from pathlib import Path
import subprocess
import tempfile

src = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as workspace:
    out = Path(workspace)
    for module in ('charts', 'insert', 'double'):
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', '-Wall',
                        str(src/f'{module}.cpp'), '-o', str(out/module)], check=True)
    stage = subprocess.run([out/'charts'], text=True, capture_output=True, check=True)
    assert stage.stderr.strip() == 'charts 529 deletion charts 16401 clean 16'
    print(stage.stderr.strip(), flush=True)
    tally = {'flagged_sectors': 0, 'impossible': 0, 'cache': 0, 'exact_hex_scan': 0, 'uncovered': 0}
    for row in stage.stdout.splitlines():
        run = subprocess.run([out/'insert', *row.split()], text=True, capture_output=True, check=True)
        print(run.stdout.strip(), flush=True)
        words = run.stdout.split()
        if run.stderr or words[-2:] != ['uncovered', '0']:
            raise RuntimeError(f'incomplete coverage for {row}: {run.stderr}')
        for field in tally:
            tally[field] += int(words[words.index(field)+1])
    print('Totals', tally)

    for spec in (src/'double-scope.txt').read_text().splitlines():
        indices = spec.split()
        with (out/'cells').open('w') as saved:
            subprocess.run([out/'insert', '--two', *indices], stdout=saved,
                           stderr=subprocess.DEVNULL, check=True)
        run = subprocess.run([out/'double', *indices, out/'cells'], text=True, capture_output=True, check=True)
        if run.stderr or run.stdout.split()[-2:] != ['unresolved','0']:
            raise RuntimeError(f'incomplete two-point coverage for {spec}')
        print(run.stdout.strip(), flush=True)
