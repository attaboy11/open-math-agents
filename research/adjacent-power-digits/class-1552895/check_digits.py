"""Independently verify the progression proof's witnesses from the published Lean table."""
from pathlib import Path
import hashlib
import json
import re

source = Path(__file__).with_name('Cert.lean').read_bytes()
body = source.decode().split('private def table', 1)[1].split('private def Good', 1)[0]
table = [(int(k), int(i)) for k, i in re.findall(r'\((\d+),\s*(\d+)\)', body)]
base = 1_552_895
modulus = 2_048_000
assert len(table) == 500
for j, (k, i) in enumerate(table):
    # n = 5*u, and shifting one subprogression increments u by this amount.
    n0 = base + modulus*j
    u0 = n0 // 5
    step = modulus*len(table)//5
    assert n0 == 5*u0 and step == 204_800_000
    assert 1 <= k <= 15 and i+1 <= 6*k
    assert 5**k * step % (10**(i+2)) == 0
    # String comparison independently checks genuine decimal positions,
    # including leading-boundary cases. The least n in the class exceeds 10^6.
    decimal = str(n0**k)
    assert i+1 < len(decimal) and decimal[-1-i] == decimal[-2-i]
    assert 10**(i+1) <= (10**6)**k <= base**k
print(json.dumps(dict(source_sha256=hashlib.sha256(source).hexdigest(),covered_progression_residue=base,
    modulus=modulus,checked_subprogressions=len(table),min_witness_power=min(k for k,i in table),
    max_witness_power=max(k for k,i in table),max_digit_position=max(i+1 for k,i in table),
    digits_indexed_from_units=0), indent=2))
