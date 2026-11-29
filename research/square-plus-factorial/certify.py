"""Verify the integer factorizations and Lucas primality witnesses used by replay.py."""

import argparse
from functools import lru_cache
import json
import math
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(cert):
    """Verify primality recursively, then compare each factor product with its input."""
    @lru_cache(maxsize=None)
    def prime(p):
        require(p >= 2, "Invalid prime factor")
        if p < 65536:
            require(all(p % t for t in range(2, math.isqrt(p) + 1)),
                    f"Trial division rejected {p}")
            return
        witness, factors = cert["primes"][str(p)]
        validate_product(factors, p - 1)
        require(pow(witness, p - 1, p) == 1, f"Invalid Fermat witness for {p}")
        for q in map(int, factors):
            require(q < p, "Invalid recursive factor")
            prime(q)
            residue = pow(witness, (p - 1) // q, p)
            require(math.gcd(residue - 1, p) == 1, f"Invalid order witness for {p}")

    def validate_product(factors, expected):
        for p, exponent in factors.items():
            require(int(p) >= 2 and isinstance(exponent, int) and exponent > 0,
                    "Invalid prime power")
        product = math.prod(int(p) ** exponent for p, exponent in factors.items())
        require(product == expected, f"Factorization does not multiply to {expected}")

    used = 0
    for j in range(cert["first"], cert["last"] + 1):
        for i in range(1, j):
            difference = math.factorial(j) - math.factorial(i)
            if difference % 4 == 2:
                continue
            value = difference if difference % 2 else difference // 4
            factors = cert["rows"][f"{i},{j}"]
            validate_product(factors, value)
            for p in map(int, factors):
                prime(p)
            used += 1
    return used, len(cert["primes"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path,
                        default=Path(__file__).with_name("factors-all.json"), nargs="?")
    args = parser.parse_args()
    with args.certificate.open() as input_file:
        certificate = json.load(input_file)
    pairs, primes = check(certificate)
    print(f"Verified {pairs} factorial-difference factorizations and {primes} primality certificates.")
