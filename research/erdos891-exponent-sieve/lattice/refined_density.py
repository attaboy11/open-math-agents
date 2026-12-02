"""Tighten the Euler-product density bound by factoring out the zeta(2) product."""
from fractions import Fraction
from math import isqrt, prod
import json

from density import fixed_decimal

B = 10**6
SCALE = 10**32


def main():
    sieve = bytearray([1]) * (B+1)
    for p in range(2, isqrt(B)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((B-p*p)//p + 1)
    lo = hi = SCALE
    for p in range(11, B+1):
        if sieve[p]:
            t = p*p
            num, den = t*t*(t-3), (t-1)**3
            assert 0 <= den-num and (den-num)*t*t <= 4*den
            lo = lo*num//den
            hi = (hi*num + den-1)//den
    ratio_low = Fraction(lo, SCALE)*(1-Fraction(4, 3*B**3))
    ratio_high = Fraction(hi, SCALE)

    z_lo = z_hi = 0
    for n in range(1, B+1):
        den = n*n
        z_lo += SCALE//den
        z_hi += (SCALE+den-1)//den
    tail = Fraction(2, 2*B+1)
    zeta_low = Fraction(z_lo, SCALE) + tail - Fraction(1, 9*B**3)
    zeta_high = Fraction(z_hi, SCALE) + tail

    correction = prod(1-Fraction(1, p*p) for p in (2, 3, 5, 7))
    assert correction == Fraction(768, 1225)
    lowest_loss = 1 - ratio_high/(correction*zeta_low)**3
    highest_loss = 1 - ratio_low/(correction*zeta_high)**3
    print(json.dumps({
        "cutoff": B, "fixed_point_scale": SCALE,
        "finite_ratio_numerator_interval": [lo, hi],
        "finite_zeta_numerator_interval": [z_lo, z_hi],
        "removed_density_lower_rounded_down": fixed_decimal(lowest_loss, 20),
        "removed_density_upper_rounded_up": fixed_decimal(highest_loss, 20)
    }, indent=2))

if __name__ == "__main__":
    main()
