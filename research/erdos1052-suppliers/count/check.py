"""Verify small integer bounds for the distinct prime count. Run separately from count.cpp."""
from pathlib import Path
import json
from math import prod
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Enable assertions")
forced=json.loads(Path(__file__).resolve().parents[1].joinpath('odd','odd.json').read_text())['forced']
g=lambda n:Q(n+1,n)
for e,target in [(11,Q(8192,6561)),(13,Q(32768,19683)),(19,Q(8388608,4782969))]:
    C=forced[str(e)]
    assert g(3**e)*prod(g(p) for p in C)==target
    # With a even >= 356 the entire binary source divides the remaining product.
    # With odd a >= 1433, removal of up to three factors of three leaves more.
    assert 2**1433>27*2**356
    n=2**712*3**e*prod(C)
    assert n>10**230
    print('fixed exponent',e,'minimum digits',len(str(n)))
assert Q(1,2**356)+Q(1,3**239)<Q(1,2**354)
assert 2**356*3**239>108*2**722
assert 2**712*3**478>108*10**440
assert 2**2866*3**1528>54*10**1590
print('large case minimum digits',441)
print('registered case minimum digits',1591)
for remaining,cut in enumerate([0,350,350,174,86,41,19]):
    if not remaining:continue
    B=2**cut-1
    for j in range(remaining-1,1,-1): B=(j+1)*B**2
    assert B<2**350
    print('remaining',remaining,'cut',cut,'projected bits',B.bit_length())
