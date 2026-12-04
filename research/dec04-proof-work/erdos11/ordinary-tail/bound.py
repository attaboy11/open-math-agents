"""Certify a finite reciprocal-order sum and analytic bounds by integer arithmetic."""
from array import array
from fractions import Fraction
from math import isqrt
import json

# An aligned endpoint makes the elementary fourfold-block tail bound exact.
J = 10
Y = 4**J
SCALE = 10**20


def factor_table(stop):
    factors = array("I", range(stop))
    for prime in range(2, isqrt(stop - 1) + 1):
        if factors[prime] != prime:
            continue
        for multiple in range(prime**2, stop, prime):
            if factors[multiple] == multiple:
                factors[multiple] = prime
    return factors


def prime_divisors(n, spf):
    while n != 1:
        q = spf[n]
        yield q
        while n % q == 0:
            n //= q


def order(p, spf):
    d = p - 1
    for q in prime_divisors(d, spf):
        while d % q == 0 and pow(2, d // q, p) == 1:
            d //= q
    assert pow(2, d, p) == 1
    assert all(pow(2, d // q, p) != 1 for q in prime_divisors(d, spf))
    return d


def outward(x, upper):
    scale = 10**12
    n = -(-x.numerator * scale // x.denominator) if upper else x.numerator * scale // x.denominator
    return f"{n // scale}.{n % scale:012}"


def main():
    spf = factor_table(Y)
    lower = 0
    count = 0
    exceptions = []
    known_extra = Fraction()
    square_orders = {}
    for p in range(3, Y, 2):
        if spf[p] != p:
            continue
        d = order(p, spf)
        lower += SCALE // (p * d)
        count += 1
        lifted = d * p
        if pow(2, p - 1, p*p) == 1:
            assert pow(2, d, p*p) == 1
            exceptions.append([p, d])
            known_extra += Fraction(p-1, p*d)
            lifted = d
        if p <= 8:
            square_orders[p] = lifted
    a_low = Fraction(lower, SCALE)
    a_high = Fraction(lower + count, SCALE)
    block_tail = (Fraction(2, J) + Fraction(1, 4)) * Fraction(2, 2**J)
    full_high = a_high + block_tail + known_extra
    residual_suffices = Fraction(2, 5) - full_high - Fraction(1, 2*Y)
    residual_necessary = Fraction(2, 5) - a_low - known_extra
    small = []
    for L in range(8, 64):
        total = sum((L+d-1)//d for p,d in square_orders.items() if p*p <= L)
        assert 5 * total <= 2 * L
        small.append((Fraction(total, L), L))
    assert full_high + Fraction(1, 16) < Fraction(2, 5)
    assert exceptions == [[1093,364],[3511,1755]]
    print(json.dumps({
        "exclusive_prime_cutoff": Y,
        "number_odd_primes": count,
        "known_wieferich_and_orders": exceptions,
        "ordinary_model_prefix_lower": outward(a_low, False),
        "ordinary_model_prefix_upper": outward(a_high, True),
        "ordinary_model_tail_upper_exact": str(block_tail),
        "ordinary_model_total_upper": outward(a_high + block_tail, True),
        "known_wieferich_excess_exact": str(known_extra),
        "full_sum_except_unknown_excess_upper": outward(full_high, True),
        "sufficient_unknown_wieferich_excess_max_rounded_down": outward(residual_suffices, False),
        "necessary_unknown_wieferich_excess_max_rounded_up": outward(residual_necessary, True),
        "first_range_checked_inclusive": [8,63],
        "max_ratio_first_range": str(max(small)[0]),
        "attained_first_range": [L for r,L in small if r == max(small)[0]],
        "unconditional_L_below_exclusive": Y**2,
    }, indent=2))


if __name__ == "__main__":
    main()
