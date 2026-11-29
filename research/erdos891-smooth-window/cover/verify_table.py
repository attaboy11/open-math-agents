#!/usr/bin/env python3
"""Replay Box512.lean with Python integers. Run python3 verify_table.py [path]."""
import argparse
import ast
from collections import Counter
from pathlib import Path
import re


def verify(path):
    source = path.read_text(encoding="utf-8")
    row_pattern = r"^private def row(\d+) : List \(Nat × Nat\) := (\[.*\])$"
    rows = re.findall(row_pattern, source, re.MULTILINE)
    checks = re.findall(r"^private theorem chk(\d+) : checkRow (\d+) 0 row(\d+) = true", source, re.MULTILINE)
    us, vs = range(2, 513, 3), range(4, 513, 6)
    if [int(i) for i, _ in rows] != list(range(len(us))):
        raise ValueError("missing, duplicate or out-of-order row")
    if [tuple(map(int, check)) for check in checks] != [(i, u, i) for i, u in enumerate(us)]:
        raise ValueError("row numbering disagrees with its Lean checkRow input")

    # At each exponent pair in the full box, compare H2's two residue tests
    # against the rectangular index set used by the Lean table.
    modulus = 91 * 17
    fours = [pow(pow(2, u, modulus), 4, modulus) for u in range(513)]
    nines = [pow(pow(3, v, modulus), 4, modulus) for v in range(513)]
    for u in range(1, 513):
        for v in range(513):
            residue = 9 * fours[u] * nines[v] % modulus
            if (residue % 91 == 74 and residue % 17 in (8, 9)) != (u in us and v in vs):
                raise ValueError(f"residue disagreement at {(u, v)}")

    hits = Counter()
    divisors = set()
    for u, (_, literal) in zip(us, rows):
        row = ast.literal_eval(literal)
        if len(row) != len(vs):
            raise ValueError(f"row at u={u} has {len(row)} entries")
        for v, witness in zip(vs, row):
            index, divisor = witness
            # Evaluate the five terms as written in the proposed H2.
            s = 2 ** (2 * u) * 3 ** (2 * v + 1)
            m = 9 * (2 ** u * 3 ** v) ** 4
            neighbors = (s - 1, s + 1, m // 2 - 1, m // 2 + 1, m // 3 - 1)
            if s * s != m or not 0 <= index < len(neighbors):
                raise ValueError(f"invalid input at {(u, v)}")
            n = neighbors[index]
            if not (1 < divisor < n and n % divisor == 0):
                raise ValueError(f"invalid proper divisor at {(u, v)}: {witness}")
            hits[index] += 1
            divisors.add(divisor)
    print(f"{len(us)} rows × {len(vs)} columns = {sum(hits.values())} proper divisors verified")
    print(f"u = {us[0]}, {us[1]}, …, {us[-1]}; v = {vs[0]}, {vs[1]}, …, {vs[-1]}")
    print(f"Neighbor frequencies: {[hits[i] for i in range(5)]}")
    print(f"{len(divisors)} distinct divisor values, ranging from {min(divisors)} to {max(divisors)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", default=Path(__file__).with_name("Box512.lean"))
    verify(parser.parse_args().source)
