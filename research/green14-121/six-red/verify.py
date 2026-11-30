"""Verify the six-red patterns and compare propagation on all six-red endpoint seeds."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BOARD = 218


def base_clauses():
    clauses = []
    for length, sign in [(3, -1), (15, 1)]:
        for step in range(1, 1 + (BOARD - 1) // (length - 1)):
            for start in range(BOARD - (length - 1) * step):
                clauses.append(tuple(sign * (start + step * i + 1) for i in range(length)))
    clauses.extend([(-i - 1,) for i in range(108, 121)])
    clauses.extend([(122,), (-218,)])
    return clauses


def write_formula(path, clauses):
    with path.open("w") as file:
        print("p cnf", BOARD, len(clauses), file=file)
        for clause in clauses:
            print(*clause, 0, file=file)


def extra_clauses(rows):
    extra = set()
    for start, step, *red in rows:
        blue = {start + index * step for index in range(15)}
        forced = set()
        for a, b in combinations(red, 2):
            forced.update([2 * a - b, 2 * b - a])
            if (a + b) % 2 == 0:
                forced.add((a + b) // 2)
        assert len(set(red)) == 6 and set(red).isdisjoint(forced) and blue <= forced
        span = max(blue | set(red))
        for scale in range(1, (BOARD - 1) // span + 1):
            for origin in range(BOARD - span * scale):
                extra.add(tuple(-(origin + scale * x + 1) for x in red))
    return sorted(extra)


def main():
    templates = (HERE / "short-63-6.tsv").read_bytes()
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        for name in ("short", "blockers"):
            subprocess.run(["c++", "-O3", "-std=c++20", str(HERE / (name + ".cpp")),
                            "-o", str(tmp / name)], check=True)
        for size, expected in [(5, b""), (6, templates)]:
            result = subprocess.run([str(tmp / "short"), "63", str(size)], stdout=subprocess.PIPE, check=True)
            assert result.stdout == expected
        base = base_clauses()
        extra = extra_clauses([list(map(int, line.split())) for line in templates.splitlines()])
        widths = Counter(sum(literal != -122 for literal in clause) for clause in extra
                         if not any(108 <= -literal - 1 <= 120 or literal == -218 for literal in clause))
        assert len(extra) == 7954 and widths == {5: 130, 6: 4852}
        print(f"{len(extra)} clauses, unsatisfied widths after gap units {dict(widths)}", flush=True)
        write_formula(tmp / "base.cnf", base)
        assert sha256((tmp / "base.cnf").read_bytes()).hexdigest() == "22ba841dd5c97f3e99559088ea94bd2aa821ec816585645d3fe6e7ba1f03e495"
        write_formula(tmp / "strengthened.cnf", base + extra)
        subprocess.run([str(tmp / "blockers"), str(tmp / "base.cnf"), str(tmp / "strengthened.cnf"),
                        str(tmp / "result.tsv")], check=True)
        assert sha256((tmp / "result.tsv").read_bytes()).hexdigest() == "9a7b405fdfd54e597b62ac17dbc972b70fc90ca0529bbac756a750ec5af500ec"


if __name__ == "__main__":
    main()
