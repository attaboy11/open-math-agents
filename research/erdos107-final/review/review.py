"""Replay the fixed affine chart and compare all old heptagon-free deletions."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("seeds", type=Path)
parser.add_argument("--original", type=Path, required=True)
parser.add_argument("--alternate", type=Path, required=True)
parser.add_argument("--output", type=Path, default=root / "receipt.json")
args = parser.parse_args()

def execute(binary, heights):
    run = subprocess.run([root / binary], input=" ".join(map(str, heights)) + "\n",
                         text=True, capture_output=True, check=True)
    return run.stdout.strip()

def counts(heights):
    return [list(map(int, line.split())) for line in execute("fingerprints", heights).splitlines()]

original = [int(v) for v in args.original.read_text().split()]
alternate = json.loads(args.alternate.read_text())
olds = {name: counts(heights) for name, heights in (("original", original), ("alternate", alternate))}
report = {"seeds_sha256": hashlib.sha256(args.seeds.read_bytes()).hexdigest(),
          "four_five_six_seven_counts_after_deletion": olds, "seeds": []}
for seed in json.loads(args.seeds.read_text())["seeds"]:
    name, heights = seed["name"], seed["heights"]
    assert len(heights) == 32
    [row] = counts(heights)
    assert row[0] == -1 and row[4] == 0
    matches = [(variant, old[0]) for variant, rows in olds.items() for old in rows[1:] if old[1:] == row[1:]]
    print(name, row, "matching old deletions", matches, flush=True)
    result = {"name": name, "convex_counts_4_to_7": row[1:], "old_matches": matches,
              "sectors": execute("fixed_chart", heights)}
    print(result["sectors"], flush=True)
    report['seeds'].append(result)
args.output.write_text(json.dumps(report, indent=2) + "\n")
