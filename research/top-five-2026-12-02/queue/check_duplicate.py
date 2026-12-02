"""Read-only source audit for two registered Constant 14 reductions.

Run python check_duplicate.py --repo /path/to/open-math-agents in a clone
containing the pinned commit. Without --repo, raw source is read from GitHub.
This compares declarations and provenance. It does not run a new Lean proof.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.request import Request, urlopen

REPO = 'lefttosolve2/open-math-agents'
COMMIT = '47d9dbdb8670e61eaf60163514522cae5ed3f013'
SOURCE_PARENT = 'Constant14.c14_lower_bound_improved.R2'
TARGET_PARENT = 'Constant14.c14_lower_bound_improved.R1.H2.R1'
TARGET_ANCESTOR = 'Constant14.c14_lower_bound_improved.R1'
SOURCE_PROOF = 'proofs/' + SOURCE_PARENT + '.H2.lean'
NAMES = 'open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory'
IMPORT = 'import FormalConjectures.OptimizationConstants.«14»'
TARGET_IMPORT = 'import OMAReductions.R_Constant14_c14_lower_bound_improved_R1'
BODY = ('∀ M : Machine (Fin 2) (Fin 6),\n'
        '  M.IsHalting → Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)')
LINK = 'https://github.com/' + REPO + '/blob/' + COMMIT + '/'

def get_source(path, repo):
    if repo:
        return subprocess.check_output(['git', '-C', str(repo), 'show', COMMIT + ':' + path])
    url = 'https://raw.githubusercontent.com/' + REPO + '/' + COMMIT + '/' + path
    with urlopen(Request(url, headers={'User-Agent': 'constant14-source-audit'}), timeout=30) as r:
        return r.read()

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def rhs(source, name):
    match = re.search(r'^def ' + name + r' : Prop := ([\s\S]*?)(?=\n\s*\n|\Z)', source, re.M)
    require(match is not None, 'Missing declaration ' + name)
    return match.group(1)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path)
    repo = parser.parse_args().repo
    paths = ['reductions/' + n + '.lean' for n in (SOURCE_PARENT, TARGET_PARENT, TARGET_ANCESTOR)]
    paths.append(SOURCE_PROOF)
    contents = {p: get_source(p, repo) for p in paths}
    old, target, ancestor, proof = [contents[p].decode('utf-8') for p in paths]
    require(rhs(old, 'H2') == rhs(target, 'H1') == BODY, 'Declaration bodies differ')
    require(all(NAMES in s.splitlines() for s in (old, target)), 'Namespace opens differ')
    require(all(IMPORT in s.splitlines() for s in (old, ancestor)), 'Canonical imports differ')
    require(TARGET_IMPORT in target.splitlines(), 'Target is missing its ancestor import')
    require('theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2.H2 := by' in proof,
            'Proof targets a different declaration')
    print(json.dumps({
        'commit': COMMIT, 'sourceTarget': SOURCE_PARENT + '.H2', 'newTarget': TARGET_PARENT + '.H1',
        'identical_rhs': BODY, 'rhs_sha256': hashlib.sha256(BODY.encode()).hexdigest(),
        'source_pr': 'https://github.com/' + REPO + '/pull/38933',
        'source_author': 'Narden91',
        'files': {p: {'sha256': hashlib.sha256(contents[p]).hexdigest(), 'url': LINK + p} for p in paths}
    }, ensure_ascii=False, indent=2))

if __name__ == '__main__':
    main()
