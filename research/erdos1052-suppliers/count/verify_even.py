"""Collision certificates for even binary exponents up to 354."""
from pathlib import Path
from primality import prove
import json

if not __debug__:
    raise RuntimeError('Run without -O')
data = json.loads(Path(__file__).with_name('even.json').read_text())
proved = prove(data['lucas'],data['ecpp'])
print('Primes including 2:',len(proved))
print('Lucas steps:',len(data['lucas']),'elliptic steps:',len(data['ecpp']))

def divides(d, source, x):
    return (pow(2, d, x) == x-1 if source == 0 else (1+source) % x == 0)

domain = set(range(2, 356, 2))
excluded = set()
for d, edges, p, u, v in data['exclusions']:
    assert d in domain
    labels = {0}
    for source, q in edges:
        assert source in labels and q > 3 and q in proved and divides(d, source, q)
        labels.add(q)
    assert u in labels and v in labels and p > 3 and p in proved
    assert divides(d, u, p) and divides(d, v, p)
    if u == v:
        assert divides(d, u, p*p)
    excluded.update(a for a in domain if a % (2*d) == d)
print('Collision bases:', len(data['exclusions']))
assert domain - excluded == {2,4,6,8,16}
assert set(range(18,356,2)) <= excluded
print('Excluded every even binary exponent from 18 through 354')
print('Other excluded even exponents:',sorted(a for a in excluded if a<18))
