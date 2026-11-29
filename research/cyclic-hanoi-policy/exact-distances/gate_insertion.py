#!/usr/bin/env python3
"""Check the finite insertion rule for all minimizing mixed Hanoi gate words."""
import argparse
from array import array
from pathlib import Path
import sys


def minimizing_words(path, disks):
    distances = array('I')
    if distances.itemsize != 4:
        raise RuntimeError('32-bit unsigned array required')
    with path.open('rb') as file:
        distances.fromfile(file, 1 << disks)
        if file.read(1):
            raise ValueError(f'unexpected trailing data in {path}')
    if sys.byteorder != 'little':
        distances.byteswap()
    best = None
    winners = set()
    mask = len(distances)-1
    for word in range(len(distances)//2):
        complement = mask ^ word
        cost = distances[word] + 1 + distances[complement]
        if best is None or cost < best:
            best = cost
            winners.clear()
        if cost == best:
            winners.update((word,complement))
    return best, winners


def insert_fourth_disk(word):
    fourth_bit = (word >> 3) & 1
    return (word & 7) | ((1-fourth_bit) << 3) | ((word >> 3) << 4)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('directories', nargs='+', type=Path)
parser.add_argument('--first', type=int, default=12)
parser.add_argument('--last', type=int, default=23)
args = parser.parse_args()
previous = None
for disks in range(args.first,args.last+1):
    files = [folder/f'{prefix}-{disks}.u32le' for folder in args.directories
             for prefix in ('lift','gate-base','gate-vector','backward-gates')]
    vector = next((path for path in files if path.is_file()), None)
    if vector is None:
        raise SystemExit(f'No {disks}-disk vector found')
    cost, winners = minimizing_words(vector,disks)
    assert len(winners) == 40, disks
    if previous is not None:
        assert winners == {insert_fourth_disk(word) for word in previous}, disks
    print(f'{disks} small disks, {len(winners)} minimizing words, adjacent distance {cost}')
    previous = winners
print(f'Exact set equality passed for every transition from {args.first} to {args.last} small disks.')
