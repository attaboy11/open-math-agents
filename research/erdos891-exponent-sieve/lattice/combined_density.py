"""Combine the exponent-prime sieve at primes dividing 2520 with its independent tail."""
import json
from fractions import Fraction
from collections import Counter
from lattice import previous_filter, exponent_pairs, verify_original
from pathlib import Path

here = Path(__file__).resolve().parent
old_survivors, _ = previous_filter()
digest = verify_original(old_survivors)
local = Counter()
for u, v in old_survivors:
    assert u % 3 == 2 and v % 6 == 4
    divisors = tuple(p for p in (2, 3, 5, 7)
                     if any(a % p == b % p == 0 for a, b in exponent_pairs(u, v)))
    local[divisors] += 1
assert local == {(): 37312, (7,): 864}
tail = json.loads((here/'refined-density.json').read_text())
lo = Fraction(tail['removed_density_lower_rounded_down'])
hi = Fraction(tail['removed_density_upper_rounded_up'])
retained = Fraction(local[()], len(old_survivors))
def lower(x, digits=12):
    k = 10**digits
    floor = x.numerator*k // x.denominator
    return f'{floor//k}.{floor%k:0{digits}d}'
def upper(x, digits=12):
    k = 10**digits
    ceil = -((-x.numerator*k) // x.denominator)
    return f'{ceil//k}.{ceil%k:0{digits}d}'
result={'old_survivor_sha256': digest,
        'old_surviving_residue_pairs':len(old_survivors), 'fully_removed_by_prime_7':864,
        'remaining_old_residue_pairs':local[()], 'residual_proportion':str(retained),
        'fraction_of_old_survivors_eliminated_by_all_three_gcd_tests_lower':lower(1-retained*(1-lo)),
        'fraction_of_old_survivors_eliminated_by_all_three_gcd_tests_upper':upper(1-retained*(1-hi)),
        'certified_window_property_lower_density_over_all_exponent_pairs':
              lower(1-Fraction(local[()],2520**2)*(1-lo))}
print(json.dumps(result,indent=2))
