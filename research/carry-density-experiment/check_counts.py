"""Exact checks of single-prime failures for the low-prime step of Erdős 396."""
from collections import defaultdict
from math import gcd, isqrt
from itertools import product


def primes_at_cutoff(total):
    # The formal cutoff is p^(floor(log2(floor(log2(total)))) + 2) <= total.
    log_total = total.bit_length() - 1
    depth = log_total.bit_length() + 1
    prime = 2
    while prime ** depth <= total:
        if all(prime % divisor for divisor in range(2, isqrt(prime) + 1)):
            yield prime
        prime += 1


def low_digit_count(bound, prime, modulus, residue):
    """Count 0 <= n <= bound with the named residue and no carry in 2*n."""
    if bound < 0:
        return 0
    digits = []
    while bound:
        bound, digit = divmod(bound, prime)
        digits.append(digit)
    counts = {(0, True): 1}
    for upper_digit in reversed(digits):
        next_counts = defaultdict(int)
        for (prefix_mod, tight), count in counts.items():
            top = min(prime // 2, upper_digit) if tight else prime // 2
            for digit in range(top + 1):
                key = ((prefix_mod * prime + digit) % modulus,
                       tight and digit == upper_digit)
                next_counts[key] += count
        counts = next_counts
    return sum(count for (value, _), count in counts.items() if value == residue)


def failure_counts(k, cutoff, dilation, length):
    """Return the counts for each eligible (prime, shift)."""
    assert k < cutoff and k + 1 < dilation and cutoff >= 2 and length > 0
    counts = {}
    for prime in primes_at_cutoff(dilation * length):
        if prime <= cutoff:
            continue
        assert gcd(prime, dilation) == 1
        for shift in range(k + 1):
            if prime <= 2 * shift:
                continue
            residue = -(shift + 1) * pow(prime, -1, dilation) % dilation
            bound = (dilation * length - shift - 1) // prime
            counts[prime, shift] = low_digit_count(bound, prime, dilation, residue)
    return counts


def fails_by_definition(t, prime, shift, dilation):
    n = dilation * (t + 1) - 1
    if n % prime != shift or prime <= 2 * shift:
        return False
    cofactor = (n - shift) // prime
    power = prime
    while power <= 2 * cofactor:
        if power <= 2 * (cofactor % power):
            return False
        power *= prime
    return True


def check_digit_cut():
    """Compare the full compatibility matrix with its four residue states."""
    prime, modulus, suffix_len, residue = 3, 4, 3, 1
    words = [sum(d * prime**j for j, d in enumerate(digits))
             for digits in product((0, 1), repeat=suffix_len)]
    multiplier = prime ** suffix_len
    rows = [tuple(int((prefix * multiplier + suffix) % modulus == residue)
                  for suffix in words) for prefix in words]
    required_residues = [(residue - prefix * multiplier) % modulus for prefix in words]
    assert rows == [tuple(int(suffix % modulus == needed) for suffix in words)
                    for needed in required_residues]
    # All four row types occur and have disjoint, nonempty supports. Hence the
    # eight-by-eight matrix has rank four over any field.
    types = set(rows)
    assert len(types) == modulus and all(any(row) for row in types)
    for column in zip(*types):
        assert sum(column) == 1
    return len(words), len(types)


if __name__ == '__main__':
    dimension, rank = check_digit_cut()
    print(f'{dimension}-by-{dimension} digit cut: rank {rank} over every field')
    for length in (256, 4096, 65536, 10**12):
        counts = failure_counts(1, 2, 4, length)
        upper = sum(counts.values())
        if length < 10**12:
            sets = {key: {t for t in range(length) if fails_by_definition(t, *key, 4)}
                    for key in counts}
            assert all(counts[key] == len(sets[key]) for key in counts)
            union = set().union(*sets.values())
            print(f'T={length}: sum of counts={upper}, distinct exceptions={len(union)}')
        else:
            print(f'T={length}: sum of counts={upper}, union fraction at most {upper / length:.8%}')
