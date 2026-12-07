"""Exact rank-32 mass census by compressing every nonempty run of ones."""
from collections import Counter
from functools import reduce
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, lcm, prod
from pathlib import Path
import hashlib
import json
import sys

def compositions(total, length):
    for cuts in combinations(range(1, total), length - 1):
        boundaries = (0, *cuts, total)
        yield tuple(v-u for u, v in zip(boundaries, boundaries[1:]))

def histogram(data):
    n, length, scale = 32, 23, 7257600
    extra = n - length
    published = Counter()
    for line in (data / 'rank32.groups.tsv').read_text().splitlines():
        count, weight, *ids = map(int, line.split())
        published[(weight, *ids)] += count
    ids = {}
    for line in (data / 'rank32.ratios.tsv').read_text().splitlines():
        i, num, den = map(int, line.split())
        ids[Fraction(num, den)] = i
    # No pair has sum exceeding extra+2. All scores share a denominator.
    d = lcm(*(comb(a+b, a) for a in range(1, extra+2) for b in range(1, extra+3-a)))
    def cost(a, b):
        return d // comb(a+b, a) if a and b else 0
    scores = {}
    def code(score):
        if score not in scores:
            scores[score] = ids[Fraction(d, score)]
        return scores[score]
    out = Counter()
    skeletons = 0
    for r in range(1, extra+1):
        units = length-r
        for increments in compositions(extra, r):
            nonunits = tuple(x+1 for x in increments)
            weight = scale // prod(map(factorial, nonunits))
            for flags in range(1, 1 << (r+1)):
                q = flags.bit_count()
                if q > units: continue
                skeletons += 1
                repetitions = comb(units-1, q-1)
                # Leave one 1 in each occupied gap; all the deleted adjacent
                # (1,1) pairs contribute the same additive score.
                parts = []
                for j, value in enumerate(nonunits):
                    if flags >> j & 1: parts.append(1)
                    parts.append(value)
                if flags >> r & 1: parts.append(1)
                coarse = (units-q)*cost(1, 1) + sum(cost(a,b) for a,b in zip(parts, parts[1:]))
                pads = [0, *parts, 0]
                neighbor_codes = []
                for a,b,c in zip(pads,pads[1:],pads[2:]):
                    for x in range(1,b):
                        y = b-x
                        # Splitting b changes just the two pairs incident to b.
                        score = coarse-cost(a,b)-cost(b,c)+cost(a,x)+cost(x,y)+cost(y,c)
                        neighbor_codes.append(code(score))
                assert len(neighbor_codes)==extra
                out[weight, *sorted(neighbor_codes)] += repetitions
    assert out == published, (out - published, published - out)
    assert out.total() == comb(n-1, length-1)
    digest = hashlib.sha256()
    for key, count in sorted(out.items()):
        digest.update((' '.join(map(str,(count,*key)))+'\n').encode())
    return dict(n=n, coarse_parts=length, skeletons=skeletons, coarse_profiles=out.total(),
                weight_and_ratio_classes=len(out), ratio_codes=len(scores),
                canonical_histogram_sha256=digest.hexdigest(), agrees_with_all_published_classes=True)

if __name__=='__main__':
    print(json.dumps(histogram(Path(sys.argv[1])),indent=2))
