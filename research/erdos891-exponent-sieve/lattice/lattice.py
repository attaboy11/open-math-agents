"""Replay the published sieve and count exponent-gcd exclusions over every surviving class."""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

PERIOD = 2520
VALUE_PRIME_LIMIT = 200000
EXPONENT_PRIMES = (11, 13, 17)
FORMS = ("s", "M/2", "M/3")
HERE = Path(__file__).resolve().parent


def previous_filter():
    """Independent Python translation of prior_cover.cpp at the published parameters."""
    prime = bytearray([1]) * (VALUE_PRIME_LIMIT + 1)
    for p in range(2, isqrt(VALUE_PRIME_LIMIT) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(1 + (VALUE_PRIME_LIMIT - p*p) // p)
    pairs = [(u, v, False) for u in range(2, PERIOD, 3) for v in range(1, PERIOD, 3)]
    trace = {}
    for p in range(7, VALUE_PRIME_LIMIT + 1):
        if not prime[p] or pow(4, PERIOD, p) != 1 or pow(9, PERIOD, p) != 1:
            continue
        four = [pow(4, u, p) for u in range(PERIOD)]
        nine = [3 * pow(9, v, p) % p for v in range(PERIOD)]
        remaining = []
        for u, v, seen in pairs:
            s = four[u] * nine[v] % p
            m = s * s % p
            if s in (1, p - 1) or m in (2, p - 2, 3):
                continue
            extra = m == p - 1
            if not (extra and seen):
                remaining.append((u, v, seen or extra))
        if len(remaining) != len(pairs):
            trace[p] = len(remaining)
        pairs = remaining
    return [(u, v) for u, v, _ in pairs], trace


def verify_original(pairs):
    """Instrument the prior C++ only to emit its ordered output after the sieve finishes."""
    original = (HERE / "prior_cover.cpp").read_bytes()
    assert sha256(original).hexdigest() == "fc8f0c2661651088c03a83c6451b04d2793fbf4786d6f9a25bb991d5352bde24"
    marker = b'    std::cout<<"remaining "<<candidates.size()'
    assert original.count(marker) == 1
    report = b'    for(auto t:candidates)std::cerr<<t.u<<" "<<t.v<<"\\n";\n'
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        source = temp / "cover.cpp"
        source.write_bytes(original.replace(marker, report + marker))
        exe = temp / "cover"
        subprocess.run(["c++", "-O2", "-std=c++17", str(source), "-o", str(exe)], check=True)
        run = subprocess.run([str(exe), str(PERIOD), str(VALUE_PRIME_LIMIT)], capture_output=True, check=True)
    assert run.stderr == b"".join(f"{u} {v}\n".encode() for u, v in pairs)
    return sha256(run.stderr).hexdigest()


def exponent_pairs(u, v):
    return ((2*u, 2*v+1), (4*u-1, 4*v+2), (4*u, 4*v+1))


def excluded_form(u, v, p):
    return tuple(i for i, (a, b) in enumerate(exponent_pairs(u, v)) if a % p == b % p == 0)


def expected_residues(p):
    half, quarter = pow(2, -1, p), pow(4, -1, p)
    return ((0, -half % p), (quarter, -half % p), (0, -quarter % p))


@cache
def lifts_at_prime(u, v, p):
    """Enumerate a transversal of the p² lifts over one prior residue, reduced modulo p."""
    outcomes = Counter(excluded_form(u + PERIOD*i, v + PERIOD*j, p)
                       for i, j in product(range(p), repeat=2))
    assert outcomes == {(): p*p - 3, (0,): 1, (1,): 1, (2,): 1}
    return outcomes[()]


def main():
    survivors, trace = previous_filter()
    assert len(survivors) == 38176
    digest = verify_original(survivors)
    for p in EXPONENT_PRIMES:
        assert gcd(PERIOD, p) == 1
        marked = {i: (u, v) for u, v in product(range(p), repeat=2) for i in excluded_form(u, v, p)}
        assert tuple(marked[i] for i in range(3)) == expected_residues(p)
    # CRT on coefficients i,j gives independent residues for each of these primes.
    modulus = prod(EXPONENT_PRIMES)
    for p in EXPONENT_PRIMES:
        assert gcd(p, modulus // p) == 1
    for u, v in survivors:
        keep = prod(lifts_at_prime(u%p, v%p, p) for p in EXPONENT_PRIMES)
        assert keep == prod(p*p - 3 for p in EXPONENT_PRIMES)
    fraction = Fraction(modulus**2 - keep, modulus**2)
    assert fraction == Fraction(2151, 41327)

    examples = {}
    for u, v in survivors:
        if min(u, v) <= 512 or v % 6 != 4:
            continue
        for i in excluded_form(u, v, 11):
            if FORMS[i] in examples:
                continue
            a, b = exponent_pairs(u, v)[i]
            # x = 2^(a/11)*3^(b/11). x-1 is a proper divisor of x^11-1.
            x = 2**(a//11) * 3**(b//11)
            candidate = 2**a * 3**b - 1
            assert 1 < x - 1 < candidate and candidate % (x - 1) == 0
            examples[FORMS[i]] = {"u": u, "v": v, "a/11": a//11, "b/11": b//11}
    assert sorted(examples) == sorted(FORMS)
    print(json.dumps({
        "old_period": PERIOD, "old_candidate_pairs": (PERIOD//3)**2,
        "old_value_prime_cutoff": VALUE_PRIME_LIMIT, "old_decreasing_rows": trace,
        "old_surviving_pairs": len(survivors), "old_pairs_sha256": digest,
        "forms_in_order": FORMS, "excluded_residues_uv": {p: expected_residues(p) for p in EXPONENT_PRIMES},
        "lifts_per_old_pair": modulus**2, "remaining_lifts_per_old_pair": keep,
        "eliminated_lifts_per_old_pair": modulus**2 - keep,
        "conditional_eliminated_fraction": str(fraction),
        "examples_outside_512_box": examples
    }, indent=2))

if __name__ == "__main__":
    main()
