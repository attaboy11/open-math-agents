"""Cross-check the gate-elimination executable against a direct Python state graph."""
from collections import deque
from itertools import combinations, product
from pathlib import Path
import re
import subprocess
import sys

binary = Path(sys.argv[1]).resolve()
requests = []
expected = []
for n in range(3, 8):
    size = 4 ** n
    distances = [-1] * size
    distances[0] = 0
    queued = deque([0])
    while queued:
        state = queued.popleft()
        top = [None] * 4
        pegs = [(state >> (2 * disk)) & 3 for disk in range(n)]
        for disk, peg in enumerate(pegs):
            if top[peg] is None:
                top[peg] = disk
        for peg, disk in enumerate(top):
            destination = (peg + 1) % 4
            if disk is None or (top[destination] is not None and top[destination] < disk):
                continue
            following = state + (destination - peg) * 4**disk
            if distances[following] < 0:
                distances[following] = distances[state] + 1
                queued.append(following)
    if n <= 6:
        targets = range(size)
    else:
        targets = sorted({
            sum(x * 4**j for j, x in enumerate(pegs))
            for pair in combinations(range(4), 2) for pegs in product(pair, repeat=n)
        })
    if n > 3:
        batch = subprocess.run([str(binary), '3', '--all-gates', str(n), '--rows'],
                               text=True, capture_output=True, check=True)
        found = [int(cost) for _, cost in re.findall(r'^gate (\d+) (\d+)$', batch.stdout, re.M)]
        reference = [distances[sum((2+((mask >> j) & 1))*4**j for j in range(n))]
                     for mask in range(2**n)]
        assert found == reference
    for state in targets:
        requests.append(''.join(str((state >> (2*i)) & 3) for i in range(n)))
        expected.append(distances[state])
actual = subprocess.run([str(binary), '3'], input='\n'.join(requests)+'\n', text=True,
                        capture_output=True, check=True)
answers = list(map(int, re.findall(r' distance=(\d+)', actual.stdout)))
assert answers == expected
print(f'{len(answers)} directed corner distances agree with independent full BFS.')
print('All configurations at n=3,4,5,6; every configuration using at most two pegs at n=7.')
print('Every batch-output gate distance at n=4..7 independently matched.')
