"""Unrestricted ordered triple signs with endpoint cup/cap propagation."""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json


@dataclass
class Encoding:
    n: int
    k: int
    path: Path
    packet_mode: str = "all"

    def __post_init__(self):
        if self.packet_mode not in ('all', 'four'):
            raise ValueError('packet mode must be all or four')
        vertices = range(self.n)
        self.signs = {t: i for i, t in enumerate(combinations(vertices, 3), 1)}
        self.next_id = len(self.signs)
        self.chains = {}
        self.endpoints = {}
        self.counts = Counter()

    def fresh(self, cache, key):
        if key not in cache:
            self.next_id += 1
            cache[key] = self.next_id
        return cache[key]

    def chain(self, sign, a, b, c, length):
        if length == 3:
            return sign * self.signs[a, b, c]
        return self.fresh(self.chains, (sign, a, b, c, length))

    def endpoint(self, sign, a, c, length):
        return self.fresh(self.endpoints, (sign, a, c, length))

    def clauses(self):
        n, k = self.n, self.k
        for a, x, b, c in combinations(range(n), 4):
            packet = (self.signs[a,x,b], self.signs[a,x,c], self.signs[a,b,c], self.signs[x,b,c])
            # An increasing four-packet contains no alternating subsequence of length three.
            if self.packet_mode == 'four':
                # Changes from the first sign cannot revert at the next position.
                x0, x1, x2, x3 = packet
                triples = ((x0, x1, x2), (x0, x2, x3))
            else:
                triples = combinations(packet, 3)
            for p, q, r in triples:
                yield 'packet', (-p, q, -r)
                yield 'packet', (p, -q, r)
            for sign in (1, -1):
                turn = sign * self.signs[x,b,c]
                # A chain ending x,b uses at most x-a+2 vertices.
                for length in range(3, min(k-1, x-a+2) + 1):
                    previous = self.chain(sign, a, x, b, length)
                    if length + 1 == k:
                        yield 'forbid_full_chain', (-previous, -turn)
                    else:
                        yield 'extend_chain', (-previous, -turn, self.chain(sign, a, b, c, length+1))
        for a, b, c in combinations(range(n), 3):
            for sign in (1, -1):
                for length in range(3, min(k-1, b-a+2) + 1):
                    yield 'record_endpoints', (-self.chain(sign, a, b, c, length),
                                               self.endpoint(sign, a, c, length))
        for a, c in combinations(range(n), 2):
            if c-a+1 < k:
                continue
            for lower in range(3, k):
                upper = k+2-lower
                if 3 <= upper < k:
                    yield 'forbid_shared_endpoints', (-self.endpoint(1,a,c,lower),
                                                      -self.endpoint(-1,a,c,upper))

    def write(self):
        # Reserve a fixed-width header and patch counts in place without keeping a second CNF.
        with self.path.open('w+') as out:
            out.write(' ' * 79 + '\n')
            for name, clause in self.clauses():
                out.write(' '.join(map(str, clause)) + ' 0\n')
                self.counts[name] += 1
            out.seek(0)
            out.write(f'p cnf {self.next_id} {sum(self.counts.values())}'.ljust(79))
        return dict(n=self.n, k=self.k, packet_mode=self.packet_mode, signs=len(self.signs), fixed_signs=0, variables=self.next_id,
                    clauses=dict(self.counts), total_clauses=sum(self.counts.values()), bytes=self.path.stat().st_size)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int)
    parser.add_argument('k', type=int)
    parser.add_argument('cnf', type=Path)
    parser.add_argument('--packet-mode', choices=('all', 'four'), default='all')
    args = parser.parse_args()
    if not 4 <= args.k <= args.n:
        parser.error('require 4 <= k <= n')
    print(json.dumps(Encoding(args.n, args.k, args.cnf, args.packet_mode).write(), indent=2))
