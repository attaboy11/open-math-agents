"""Check Beal's condition in von Känel and Matschke's bounded-radical table.

Usage: python3 check_sunit.py PATH_TO_DOWNLOADED_TABLE
The checker needs only Python's standard library. It checks the original bytes.
"""
import collections
import functools
import hashlib
import json
import math
import re
import sys
from pathlib import Path

URL = ("https://bmatschke.github.io/solving-classical-diophantine-equations/"
       "s-unit-equation/solutions_uptoRadical_10000000.txt")
SHA256 = "c28a87a2015c987d6665647117094cab4e9072a7d23301c5d89f892d3d2b2fb3"
RADICAL_BOUND = 10_000_000
ROW_COUNT = 432_408
ROW = re.compile(rb"(\d+): (\d+) \+ (\d+) = (\d+) \([0-9.]+\)")


def primes_through(limit):
    return [n for n in range(2, limit + 1)
            if all(n % q for q in range(2, math.isqrt(n) + 1))]


@functools.cache
def candidate_exponents(bits):
    # An integer exponent >=3 is divisible by an odd prime or by 4.
    return sorted({4, *[p for p in primes_through(bits - 1) if p != 2]})


def exact_power(number, exponent):
    # Binary search a positive integer root; no floating point arithmetic.
    lo = 2
    hi = 1 << ((number.bit_length() + exponent - 1) // exponent)
    while lo <= hi:
        mid = (lo + hi) // 2
        value = mid ** exponent
        if value == number:
            return True
        if value < number:
            lo = mid + 1
        else:
            hi = mid - 1
    return False


@functools.cache
def power_by_roots(number):
    if number == 1:
        return True
    return any(exact_power(number, k) for k in candidate_exponents(number.bit_length()))


def factor_radical(radical, small_primes):
    factors = []
    rest = radical
    for p in small_primes:
        if p * p > rest:
            break
        if rest % p == 0:
            factors.append(p)
            rest //= p
            if rest % p == 0:
                raise ValueError(f"non-squarefree radical {radical}")
    if rest > 1:
        factors.append(rest)
    return factors


def exponent_profile(number, factors):
    rest = number
    valuations = []
    for p in factors:
        if rest % p == 0:
            exponent = 0
            while rest % p == 0:
                rest //= p
                exponent += 1
            valuations.append((p, exponent))
    if rest != 1:
        raise ValueError(f"incomplete radical at {number}")
    return valuations


def check(path):
    content = path.read_bytes()
    actual_hash = hashlib.sha256(content).hexdigest()
    if actual_hash != SHA256:
        raise ValueError(f"unexpected input SHA256 {actual_hash}")
    counts = collections.Counter()
    prime_base_histograms = {31: collections.Counter(), 97: collections.Counter()}
    positions = collections.Counter()
    hits = []
    seen = set()
    trial_primes = primes_through(math.isqrt(RADICAL_BOUND))
    previous_radical = 0
    factors = []
    for line in content.splitlines():
        if line.startswith(b"#"):
            continue
        m = ROW.fullmatch(line)
        if not m:
            raise ValueError(f"unrecognized record {line!r}")
        radical, a, b, c = map(int, m.groups())
        if not (0 < a <= b < c and a + b == c and math.gcd(a, b) == 1
                and previous_radical <= radical <= RADICAL_BOUND):
            raise ValueError(f"invalid normalized row {line!r}")
        if (a, b) in seen:
            raise ValueError(f"duplicate row {line!r}")
        seen.add((a, b))
        if radical != previous_radical:
            factors = factor_radical(radical, trial_primes)
            previous_radical = radical
        values = (a, b, c)
        root_results = tuple(power_by_roots(v) for v in values)
        profiles = [exponent_profile(v, factors) for v in values]
        actual_radical = math.prod(p for profile in profiles for p, _ in profile)
        if actual_radical != radical:
            raise ValueError(f"wrong radical at {line!r}")
        gcd_results = tuple(v == 1 or math.gcd(*(e for _, e in profile)) >= 3
                            for v, profile in zip(values, profiles))
        if root_results != gcd_results:
            raise ValueError(f"power tests disagree at {line!r}")
        counts[sum(root_results)] += 1
        for i, flag in enumerate(root_results):
            positions[i] += flag
        if all(root_results):
            hits.append((a, b, c))
        if all(len(profile) == 1 for profile in profiles):
            max_prime = max(profile[0][0] for profile in profiles)
            min_exp = min(profile[0][1] for profile in profiles)
            for limit, hist in prime_base_histograms.items():
                if max_prime <= limit:
                    hist[min_exp] += 1
    if len(seen) != ROW_COUNT:
        raise ValueError(f"unexpected row count {len(seen)}")
    return {
        "source_sha256": actual_hash,
        "source_bytes": len(content),
        "radical_bound": RADICAL_BOUND,
        "normalized_rows": len(seen),
        "distinct_integer_values_checked": power_by_roots.cache_info().currsize,
        "positions_checked_by_both_methods": 3 * len(seen),
        "powers_by_position_a_b_c": [positions[i] for i in range(3)],
        "row_counts_by_number_of_terms_that_are_powers": dict(sorted(counts.items())),
        "all_three_are_powers": hits,
        "prime_base_cases_by_minimum_exponent":
            {limit: dict(sorted(hist.items())) for limit, hist in prime_base_histograms.items()},
    }


if __name__ == "__main__":
    print(json.dumps(check(Path(sys.argv[1])), indent=2))
