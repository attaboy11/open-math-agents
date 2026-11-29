#!/usr/bin/env python3
"""Generate or verify cyclic four-peg Hanoi finite certificates using Python 3."""
import argparse
from collections import deque
import json
from pathlib import Path


def generate(n):
    """Run one forward BFS from the all-zero tower, for all three destinations."""
    size = 4 ** n
    distance = [-1] * size
    previous = [None] * size
    queue = deque([0])
    distance[0] = 0
    while queue:
        state = queue.popleft()
        tops = [n] * 4
        for disk in range(n):
            peg = (state >> (2 * disk)) & 3
            if tops[peg] == n:
                tops[peg] = disk
        for peg, disk in enumerate(tops):
            target = (peg + 1) % 4
            if disk >= tops[target]:
                continue
            after = state + ((target - peg) << (2 * disk))
            if distance[after] == -1:
                distance[after] = distance[state] + 1
                previous[after] = state, disk
                queue.append(after)
    paths = {}
    for target in (1, 2, 3):
        state = target * (size - 1) // 3
        states = [state]
        moves = []
        while state:
            state, disk = previous[state]
            moves.append(disk)
            states.append(state)
        paths[str(target)] = {"states": states[::-1], "disks": moves[::-1]}
    return {"n": n, "distance_by_state": distance, "paths_to_peg": paths}


def moves_by_disk(state, n):
    """Translate the registry Step condition directly, disk by disk."""
    pegs = [(state // 4 ** d) % 4 for d in range(n)]
    for d, source in enumerate(pegs):
        target = (source + 1) % 4
        if all(p not in (source, target) for p in pegs[:d]):
            successor = pegs.copy()
            successor[d] = target
            yield d, sum(p * 4 ** k for k, p in enumerate(successor))


def verify(certificate):
    n = certificate["n"]
    distance = certificate["distance_by_state"]
    size = 4 ** n
    if len(distance) != size or distance[0] != 0 or any(type(d) is not int or d <= 0 for d in distance[1:]):
        raise ValueError(f"malformed distance table for n={n}")
    predecessors = {0}
    edges = 0
    for state, d in enumerate(distance):
        for _, after in moves_by_disk(state, n):
            edges += 1
            if distance[after] > d + 1:
                raise ValueError(f"edge inequality fails for n={n}, {state} -> {after}")
            if distance[after] == d + 1:
                predecessors.add(after)
    if len(predecessors) != size:
        raise ValueError(f"missing tight predecessor for n={n}")
    if set(certificate["paths_to_peg"]) != {"1", "2", "3"}:
        raise ValueError(f"incorrect destination set for n={n}")
    for target, path in certificate["paths_to_peg"].items():
        states, disks = path["states"], path["disks"]
        final = int(target) * (size - 1) // 3
        if states[0] != 0 or states[-1] != final or len(disks) != distance[final] or len(states) != len(disks) + 1:
            raise ValueError(f"incorrect endpoints or length for n={n}, peg {target}")
        for start, disk, end in zip(states, disks, states[1:]):
            if (disk, end) not in moves_by_disk(start, n):
                raise ValueError(f"illegal move for n={n}: disk {disk}, {start} -> {end}")
    return edges


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="replace the certificate using a fresh BFS")
    parser.add_argument("file", nargs="?", type=Path, default=Path(__file__).with_name("distances-and-paths.json"))
    args = parser.parse_args()
    if args.generate:
        cases = [generate(n) for n in (5, 6, 7)]
        for case in cases:
            verify(case)
        args.file.write_text(json.dumps(cases, separators=(",", ":")) + "\n")
    cases = json.loads(args.file.read_text())
    if [case["n"] for case in cases] != [5, 6, 7]:
        raise ValueError("expected n=5,6,7")
    for case in cases:
        edges = verify(case)
        lengths = [len(p["disks"]) for p in case["paths_to_peg"].values()]
        print(f'n={case["n"]}: {len(case["distance_by_state"])} states, {edges} directed edges, distances {lengths}')
