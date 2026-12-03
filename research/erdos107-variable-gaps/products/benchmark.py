"""Reconstruct, hash or benchmark the two 33-point DIMACS inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

from baseline import Encoding
from compress import append

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "baseline": "37190f8589721c7ba174d7d29e1fe51486c02d219bf2d12ce1f2987e79287ea4",
    "filtered": "0cd2c0fe8c4817652b050288851f034d85c3cc9f693e27484a644a651d81763a",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def prepare(directory):
    directory.mkdir(parents=True, exist_ok=True)
    baseline = directory / "baseline.cnf"
    filtered = directory / "filtered.cnf"
    Encoding(33, 7, baseline, "four").write()
    append(baseline, filtered, 33, json.loads((HERE / "small-clauses.json").read_text()))
    for name, formula in (("baseline", baseline), ("filtered", filtered)):
        checksum = digest(formula)
        if checksum != EXPECTED[name]:
            raise ValueError(f"{name} formula SHA-256 mismatch: {checksum}")
        print(f"{name} {checksum} {formula}", flush=True)
    return baseline, filtered


def trial(solver, cnf, budget, log, timeout):
    start = time.monotonic()
    proc = subprocess.run([solver, "--seed=107", "-c", str(budget), str(cnf)],
                          capture_output=True, text=True, timeout=timeout)
    seconds = time.monotonic() - start
    log.write_text(proc.stdout + proc.stderr)
    outcomes = {0: "unknown", 10: "sat", 20: "unsat"}
    if proc.returncode not in outcomes:
        raise RuntimeError(f"CaDiCaL exited with status {proc.returncode}; see {log}")
    counts = {}
    for field in ("conflicts", "decisions", "propagations"):
        match = re.search(r"^c\s+" + field + r":\s+(\d+)", proc.stdout, re.MULTILINE)
        if match:
            counts[field] = int(match.group(1))
    with cnf.open() as stream:
        header = stream.readline().strip()
    return dict(result=outcomes[proc.returncode], wall_seconds=round(seconds, 3),
                sha256=digest(cnf), header=header, **counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", nargs="?", help="CaDiCaL executable on PATH or a path to it")
    parser.add_argument("baseline", nargs="?", type=Path)
    parser.add_argument("filtered", nargs="?", type=Path)
    parser.add_argument("--prepare", type=Path, metavar="DIR",
                        help="generate both published inputs and verify their archived hashes")
    parser.add_argument("--budget", type=int, default=50000)
    parser.add_argument("--timeout", type=float, default=None, help="optional wall-time limit per process")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.prepare:
        if args.baseline or args.filtered:
            parser.error("--prepare supplies both inputs")
        baseline, filtered = prepare(args.prepare)
        if not args.solver:
            return
    elif args.solver and args.baseline and args.filtered:
        baseline, filtered = args.baseline, args.filtered
    else:
        parser.error("use --prepare DIR, or supply SOLVER BASELINE FILTERED")
    if args.budget < 1:
        parser.error("the conflict budget must be positive")
    output = args.out or (args.prepare or Path(".")) / "bench.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    data = {"conflict_budget": args.budget, "seed": 107,
            "version": subprocess.check_output([args.solver, "--version"], text=True).strip()}
    for name, formula in (("baseline", baseline), ("filtered", filtered)):
        data[name] = trial(args.solver, formula, args.budget,
                           output.parent / (name + ".solver.log"), args.timeout)
        print(name, data[name], flush=True)
    output.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
