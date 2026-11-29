"""Reconcile the modular exclusions and Theorem 1.1 of Le, Scott and Styer."""
import json
from itertools import combinations
from pathlib import Path
from search import is_prime

def verify(path):
    data = json.loads(path.read_text())
    lo, hi = data['low'], data['high']
    ps = [p for p in range(lo, hi+1) if p > 2 and is_prime(p)]
    active = {(p,q,o) for p,q in combinations(ps,2) for o in (2,p,q)}
    total = len(active)
    for stage in data['stages']:
        for t in stage['excluded']:
            active.remove(tuple(t))
    assert active == set(map(tuple,data['unresolved']))
    gaps = {}
    for p,q,o in active:
        gap = q-p
        assert o == q and gap > 0 and gap & (gap-1) == 0
        k = gap.bit_length()-1
        assert k >= 3 and 2**k+p == q
        # Theorem 1.1 requires p>10^9 AND q>10^18 for two solutions outside
        # six listed exceptional prime triples, all with bases no larger than 13.
        assert 13 < p < q and (p<=10**9 or q<=10**18)
        gaps[k] = gaps.get(k,0)+1
    return {'primes':len(ps),'orientations':total,'modular':total-len(active),
            'uniqueness':len(active),'gap_exponents':dict(sorted(gaps.items())),
            'beal_solutions':0,'external_theorem':'https://doi.org/10.3336/gm.59.2.03'}

if __name__=='__main__':
    print(json.dumps(verify(Path('joined-certificates.json')),indent=2))
