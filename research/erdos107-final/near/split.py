"""Find optimal infinitesimal splits of the named planar seeds exactly."""

import argparse
from functools import cmp_to_key
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def halves(ray):
    x, y = ray
    return int(y < 0 or (y == 0 and x < 0))


def compare(a, b):
    if halves(a) != halves(b):
        return halves(a) - halves(b)
    cross = a[0] * b[1] - a[1] * b[0]
    return (cross < 0) - (cross > 0)


def search(binary, obj):
    height = obj["heights"]
    rows = subprocess.check_output(
        [binary], text=True, input=" ".join(map(str, height)) + "\n"
    ).splitlines()
    tallies = [[] for _ in height]
    for l in rows[1:]:
        p, a, b, count = map(int, l.split())
        tallies[p].append((a, b, count))
    best = None
    minima = []
    count_sectors = 0
    for p, y in enumerate(height):
        rays = []
        for j, t in enumerate(height):
            if j == p:
                continue
            x, z = j - p, t - y
            g = gcd(x, z)
            rays.extend([(x // g, z // g), (-x // g, -z // g)])
        rays.sort(key=cmp_to_key(compare))
        minimum = None
        for lo, hi in zip(rays, rays[1:] + rays[:1]):
            assert lo[0] * hi[1] > lo[1] * hi[0]
            dx, dy = lo[0] + hi[0], lo[1] + hi[1]
            g = gcd(dx, dy)
            dx //= g
            dy //= g
            left = [(j - p) * dy - (yy - y) * dx > 0 for j, yy in enumerate(height)]
            # The inward-facing edge from a to p reverses the p-to-a sign.
            # Exactly one incident edge is visible iff these two radial signs agree.
            total = sum(cnt for a, b, cnt in tallies[p] if left[a] == left[b])
            minimum = total if minimum is None else min(total, minimum)
            count_sectors += 1
            if best is None or total < best["heptagons"]:
                # All pair-lines missing p retain their old nonzero sign.
                denom = 1 + max(
                    abs((b - a) * dy - (height[b] - height[a]) * dx)
                    for a, b in combinations(range(32), 2)
                )
                best = dict(
                    name=obj["name"],
                    heights=height,
                    pivot=p,
                    direction=[dx, dy],
                    point=[p * denom + dx, y * denom + dy, denom],
                    heptagons=total,
                )
        minima.append(minimum)
    return best, dict(
        name=obj["name"],
        heptagons=best["heptagons"],
        hexagons=int(rows[0]),
        sectors=count_sectors,
        pivot_minima=minima,
        pivot=best["pivot"],
        direction=best["direction"],
        point=best["point"],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path)
    args = parser.parse_args()
    records = []
    best = None
    with tempfile.TemporaryDirectory() as t:
        binary = str(Path(t) / "neighbors")
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-fsanitize=undefined",
                str(HERE / "neighbors.cpp"),
                "-o",
                binary,
            ],
            check=True,
        )
        for path in args.inputs:
            for seed in json.loads(path.read_text())["seeds"]:
                candidate, record = search(binary, seed)
                records.append(record)
                print(
                    record["name"], record["heptagons"], candidate["pivot"], flush=True
                )
                if best is None or candidate["heptagons"] < best["heptagons"]:
                    best = candidate
                    (HERE / "best.json").write_text(json.dumps(best, indent=2) + "\n")
    (HERE / "split-receipt.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    main()
