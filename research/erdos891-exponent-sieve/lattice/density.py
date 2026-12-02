"""Certify the natural density for the three exponent mechanisms, using integer arithmetic."""
from fractions import Fraction
from math import gcd, isqrt
import json

CUTOFF = 4_000_000
SCALE = 10**28
WHEEL = 2 * 3 * 5 * 7 * 11 * 13


def fixed_decimal(bound, places, upper=False):
    scale = 10**places
    numerator = bound.numerator * scale
    if upper:
        numerator += bound.denominator - 1
    q = numerator // bound.denominator
    return f"{q//scale}.{q%scale:0{places}d}"


def main():
    sieve = bytearray([1]) * (CUTOFF + 1)
    for p in range(2, isqrt(CUTOFF) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((CUTOFF-p*p)//p + 1)
    lo = hi = SCALE
    count = 0
    for p in range(11, CUTOFF + 1):
        if sieve[p]:
            den = p*p
            num = den-3
            lo = lo*num//den
            hi = (hi*num + den-1)//den
            count += 1
    assert count == 283142 and lo <= hi

    # Every interval of WHEEL integers contains exactly phi(WHEEL) wheel units.
    # For k>=0, bound all the eligible terms in block k by (CUTOFF + k*WHEEL)^(-2).
    # Bound the sum over k by its first term plus the integral from 0 to infinity.
    phi = sum(gcd(WHEEL, i) == 1 for i in range(WHEEL))
    tail = 3*phi*(Fraction(1, CUTOFF**2) + Fraction(1, WHEEL*CUTOFF))
    assert tail <= Fraction(3, CUTOFF)
    lower = 1 - Fraction(hi, SCALE)
    upper = 1 - Fraction(lo, SCALE)*(1 - tail)
    print(json.dumps({
        "primes_11_through_cutoff": count,
        "cutoff": CUTOFF, "fixed_point_scale": SCALE,
        "partial_survival_lo_numerator": lo,
        "partial_survival_hi_numerator": hi,
        "tail_sum_upper_bound": str(tail),
        "removed_density_lower_rounded_down": fixed_decimal(lower, 12),
        "removed_density_upper_rounded_up": fixed_decimal(upper, 12)
    }, indent=2))

if __name__ == "__main__":
    main()
