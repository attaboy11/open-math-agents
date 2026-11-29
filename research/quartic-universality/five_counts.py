"""Check the exact number of ordered residue representations at 5 through modulus 625."""

from collections import Counter
from math import comb


def counts(modulus):
    totals = [1] + [0] * (modulus - 1)
    for weight in (1, 5, 25, 125):
        residues = Counter((weight * x ** 4) % modulus for x in range(modulus))
        for _ in range(4):
            updated = [0] * modulus
            for r, multiplicity in residues.items():
                for i, ways in enumerate(totals):
                    updated[(i + r) % modulus] += multiplicity * ways
            totals = updated
    return totals


if __name__ == "__main__":
    previous = [1]
    for exponent in range(1, 5):
        q = 5 ** exponent
        actual = counts(q)
        for n, count in enumerate(actual):
            r = n % 5
            if r:
                expected = comb(4, r) * 4 ** r * 5 ** (12 + 15 * (exponent - 1))
            else:
                expected = 5 ** 12 * previous[n // 5]
            if count != expected:
                raise ValueError(f"Count mismatch at {q=}, {n=}")
        if sum(actual) != q ** 16:
            raise ValueError("Total does not equal the number of ordered inputs")
        previous = actual
        print(f"All {q} residues have their predicted representation counts.")
