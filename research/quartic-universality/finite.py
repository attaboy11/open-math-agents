"""Check exact coverage of Jagy's 16-variable quartic form by truncated sumsets."""

import argparse
import hashlib
import json
import math


def represented_through(bound):
    mask = (1 << (bound + 1)) - 1
    sums = 1
    counts = []
    for weight in (1, 5, 25, 125):
        shifts = [weight * a ** 4 for a in range(1, math.isqrt(math.isqrt(bound // weight)) + 1)]
        for _ in range(4):
            extended = sums
            for shift in shifts:
                extended |= (sums << shift) & mask
            sums = extended
        counts.append(sums.bit_count())
    missing = mask ^ sums
    return dict(bound=bound, represented=counts[-1], block_counts=counts,
                first_missing=(missing & -missing).bit_length() - 1 if missing else None,
                little_endian_sha256=hashlib.sha256(sums.to_bytes((bound + 8) // 8, 'little')).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, nargs="?", default=25_000_000)
    args = parser.parse_args()
    if args.bound < 0:
        parser.error("The bound must be nonnegative.")
    print(json.dumps(represented_through(args.bound), indent=2))
