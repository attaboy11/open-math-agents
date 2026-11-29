"""Independently check decimal digit-power orbits for OEIS A226135.

The finite envelope is the set of all sums of five digit-pair contributions.
Zero is available, so this includes shorter sums. A trailing single digit d
is already represented by d**1. Python uses 0**0 = 1, as does Lean.
"""

from collections import Counter


POWERS = {a**b for a in range(10) for b in range(10)}
PAIR = [a**b for a in range(10) for b in range(10)]
ODD_LENGTH = ((100, 1_000), (10_000, 100_000), (1_000_000, 10_000_000),
              (100_000_000, 1_000_000_000))


def digit_map(n):
    if n < 10:
        return n
    total = 0
    if any(lo <= n < hi for lo, hi in ODD_LENGTH):
        n, total = divmod(n, 10)
    while n:
        n, pair = divmod(n, 100)
        total += PAIR[pair]
    return total


def main():
    assert set(range(10)) <= POWERS and len(POWERS) == 61
    sums = {0}
    for _ in range(5):
        sums = {old + new for old in sums for new in POWERS}
    assert len(sums) == 3_659_763 and max(sums) < 10**10
    drops = Counter()
    for original in sums:
        current = digit_map(original)
        steps = 1
        while current >= original and current >= 10:
            assert steps < 22, (original, current)
            current = digit_map(current)
            steps += 1
        drops[steps] += 1
    assert max(drops) == 22 and drops[1] == 3_144_982
    print(f"{len(sums):,} distinct sums. Maximum first-drop length {max(drops)}.")
    current = sums
    for steps in range(1, 35):
        current = {digit_map(x) for x in current}
        if max(current) < 10:
            break
    assert steps == 34 and current == set(range(10))
    print(f"Every sum reaches a decimal digit within {steps} applications.")


if __name__ == "__main__":
    main()
