"""Reproduce all six finite z=23 searches from Erdős 1052 reduction PR 80607."""

from collections import Counter
from dataclasses import dataclass, field
from functools import lru_cache

REPEATED_PRIME = 23
COMMON = frozenset((7, 13, 103, 367, 733, 823, 4231, 8191, 8461))

# Each row gives the two additional mandatory primes, their possible terminal
# extensions, and the expected state count and maximum depth (root depth 1).
CASES = (
    (16381, 194671, (1685503, 3113647, 4315903), 6209, 61),
    (16381, 524287, (775513,), 2220, 55),
    (16921, 131071, (4826071, 4845823, 12058531), 9163, 70),
    (16921, 135367, (4315903,), 1388, 62),
    (16921, 194671, (524287, 775513, 1048447), 524, 54),
    (16921, 262111, (524221, 524287), 222, 48),
)
TERMINALS = {
    (p, q, r): COMMON | {p, q, r}
    for p, q, extensions, _, _ in CASES
    for r in extensions
}

@dataclass
class SearchResult:
    states: int = 0
    max_depth: int = 0
    terminal_hits: Counter = field(default_factory=Counter)


@lru_cache(maxsize=500_000)
def certified_composite(value):
    """Use the same small-divisor and Fermat compositeness filters as Lean."""
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if prime < value and value % prime == 0:
            return True
    if value >= 2**64:
        return False
    return pow(2, value - 1, value) != 1 or (
        value > 3 and pow(3, value - 1, value) != 1
    )


def window_candidates(open_primes, lower):
    """Generate 2^i * 23^j * d - 1 in the window for eligible subset products d."""
    products = [1]
    for prime in open_primes:
        products += [prime * d for d in products if prime * d <= lower]

    result = set()
    power = 1
    while power <= lower:
        for divisor in products:
            odd_part = power * divisor
            if odd_part <= lower:
                shift = (lower // odd_part).bit_length()
                value = odd_part * (2**shift) - 1
                if value + 1 < 2 * lower:
                    result.add(value)
        power *= REPEATED_PRIME
    return sorted(result)


def below_target(open_count, shifted_product, prime_product, lower):
    """Integer form of the published lowOkA bound on the completion weight."""
    if lower < 5:
        return False
    z = REPEATED_PRIME
    j, power = 0, 1
    while power <= lower:
        j += 1
        power *= z
    left = (
        (2**64 + 1) * (z**32 + 1) * shifted_product
        * (lower + 1)**(open_count + j) * power
    )
    right = (
        2 * 2**64 * z**32 * prime_product
        * (lower - 1)**open_count * (lower - 3)**j * (power - 3)
    )
    return left < right


def search(required_primes):
    result = SearchResult()

    def visit(present, absent, lower, open_primes, shifted_product, prime_product,
              candidates, depth):
        result.states += 1
        result.max_depth = max(depth, result.max_depth)
        if shifted_product >= 2 * prime_product:
            return
        if below_target(len(open_primes), shifted_product, prime_product, lower):
            return
        if absent & required_primes:
            return
        for triple, terminal in TERMINALS.items():
            if terminal <= present:
                result.terminal_hits[triple] += 1
                return

        for index, value in enumerate(candidates):
            if value in present or value in absent or certified_composite(value):
                continue
            # Inclusion may close open primes dividing the new successor.
            next_open = tuple(q for q in open_primes if (value + 1) % q)
            if value != 5 and all((q + 1) % value for q in present):
                next_open = (value,) + next_open
            visit(present | {value}, absent, value, next_open,
                  shifted_product * (value + 1), prime_product * value,
                  window_candidates(next_open, value), depth + 1)
            visit(present, absent | {value}, lower, open_primes,
                  shifted_product, prime_product, candidates[index+1:], depth + 1)
            return

        next_lower = 2 * lower - 1
        visit(present, absent, next_lower, open_primes, shifted_product, prime_product,
              window_candidates(open_primes, next_lower), depth + 1)

    visit({3, 5}, {23, 16927}, 3, (), 24, 15, window_candidates((), 3), 1)
    return result


def main():
    total = 0
    hits = Counter()
    for p, q, extensions, expected_states, expected_depth in CASES:
        result = search(COMMON | {p, q})
        expected_hits = Counter({(p, q, r): 1 for r in extensions})
        assert (result.states, result.max_depth) == (expected_states, expected_depth)
        assert result.terminal_hits == expected_hits
        total += result.states
        hits.update(result.terminal_hits)
        print(f'{p}, {q}: {result.states} states, depth {result.max_depth}, '
              f'terminal extensions {", ".join(map(str, sorted(extensions)))}')

    assert total == 19726 and hits == Counter({triple: 1 for triple in TERMINALS})
    print(f'{total} states; all {len(hits)} terminal sets reached once.')


if __name__ == '__main__':
    main()
