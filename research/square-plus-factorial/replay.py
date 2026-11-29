"""Exhaustively enumerate potential quadruples for specified second factorial indices."""

import argparse
import json
import math
from pathlib import Path

from certify import check, require


def divisors_upto(factors, ceiling):
    items = tuple((int(p), exponent) for p, exponent in factors.items())

    def generate(index, value):
        if index == len(items):
            yield value
            return
        prime, exponent = items[index]
        for _ in range(exponent + 1):
            if value > ceiling:
                break
            yield from generate(index + 1, value)
            value *= prime

    return generate(0, 1)


def search(first, last, cert):
    check(cert)
    require(cert["first"] <= first <= last <= cert["last"],
            "The requested indices lie outside the factor certificate.")
    factorials = [math.factorial(k) for k in range(2 * last + 1)]
    for j in range(first, last + 1):
        pairs = 0
        square_tests = 0
        triples = set()
        quads = set()
        for i in range(1, j):
            difference = factorials[j] - factorials[i]
            if difference % 4 == 2:
                continue
            value = difference if difference % 2 else difference // 4
            factors = cert["rows"][f"{i},{j}"]
            start_pairs = pairs
            for a in divisors_upto(factors, math.isqrt(value)):
                b = value // a
                y = (b - a) // 2 if difference % 2 else b - a
                n = y * y + factorials[j]
                pairs += 1
                later_indices = 0
                for k in range(j + 1, 2 * j):
                    candidate_square = n - factorials[k]
                    if candidate_square < 0:
                        break
                    square_tests += 1
                    if math.isqrt(candidate_square) ** 2 == candidate_square:
                        later_indices += 1
                if later_indices >= 1:
                    triples.add(n)
                if later_indices >= 2:
                    quads.add(n)
            tau = math.prod(exponent + 1 for exponent in factors.values())
            require(pairs - start_pairs == (tau + 1) // 2, f"Divisor count mismatch at {i},{j}")
        yield dict(j=j, pairs=pairs, square_tests=square_tests,
                   triples=sorted(triples), quads=sorted(quads))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--certificate", type=Path,
                        default=Path(__file__).with_name("factors-all.json"))
    parser.add_argument("--expected", type=Path,
                        default=Path(__file__).with_name("results.json"))
    args = parser.parse_args()
    with args.certificate.open() as input_file:
        certificate = json.load(input_file)
    with args.expected.open() as input_file:
        expected = {row["j"]: row for row in json.load(input_file)["rows"]}
    for row in search(args.first, args.last, certificate):
        require(row == expected[row["j"]], f"Row mismatch for j={row['j']}")
        print(json.dumps(row), flush=True)
