"""Compile the canonical imports and final A231364 target in a fresh workspace."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser()
p.add_argument('modules', nargs='*', default=['EightMillion'])
p.add_argument('--lean', default='lean')
p.add_argument('--plan', action='store_true')
args = p.parse_args()
base = Path(__file__).resolve().parent.parent
folders = [base, base/'packed-inverse', base/'packed-ranks', base/'euler-stream',
           base/'first-eight', base/'eight-million', base/'packed-alternative']
sources = {}
def visit(name):
    if name in sources or name.split('.')[0] in {'Mathlib', 'Lean', 'Std', 'Init'}:
        return
    rel = Path(*name.split('.')).with_suffix('.lean')
    hits = [folder/rel for folder in folders if (folder/rel).is_file()]
    if len(hits) != 1:
        raise SystemExit(f'Expected one source for {name}, found {hits}')
    src = hits[0]
    for raw in src.read_text().splitlines():
        if raw.strip().startswith('import '):
            for dep in raw.strip().split()[1:]:
                visit(dep)
    sources[name] = src
for module in args.modules:
    visit(module)
if args.plan:
    print('\n'.join(sources))
    raise SystemExit()
compiler = shutil.which(args.lean)
if not compiler or '4.33.1' not in subprocess.check_output([compiler, '--version'], text=True):
    raise SystemExit('Use the pinned Lean 4.33.1')
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = {**os.environ, 'LEAN_PATH': tmp+os.pathsep+os.environ['LEAN_PATH']}
    for name, src in sources.items():
        dest = Path(*name.split('.')).with_suffix('.lean')
        (root/dest.parent).mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, root/dest)
        print(name, flush=True)
        subprocess.run([compiler, '-j1', '-o', str(dest.with_suffix('.olean')), str(dest)],
                       cwd=root, env=env, check=True)
