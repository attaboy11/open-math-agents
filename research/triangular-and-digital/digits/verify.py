"""Standalone witness check. Uses only Python 3's standard library."""
import json
from math import comb
from pathlib import Path

N = 2_048_000
M = N * 50_000
EXPECTED_REMAINDER = {1552895: set(),
                      464895: {15536, 20536, 40536, 45536},
                      1488895: {18723, 24973, 26473, 32473, 43723, 44973}}

def check(condition, tag):
    if not condition:
        raise ValueError(tag)

def baseline(base):
    # Every power difference for n=x+Mt factors as
    # 5^k ((x/5 + (M/5)t)^k - (x/5)^k), a multiple of 5^k (M/5).
    tests = []
    for k in range(1,16):
        a = 5**k * (M//5)
        r = 0
        while a%10 == 0:
            a //= 10
            r += 1
        tests.append((k,r))
    result = set()
    for j in range(50000):
        x = base + N*j
        check(x%5 == 0, x)
        for k,r in tests:
            s = str(x**k)[::-1][:r]
            if any(a == b for a,b in zip(s,s[1:])):
                break
        else:
            result.add(j)
    return result

def verify():
    old = {base:baseline(base) for base in EXPECTED_REMAINDER}
    print('Previous suffix test', {b:sorted(js) for b,js in old.items()})
    check(sum(map(len,old.values()))==22, old)
    covered = {}
    rows = json.loads(Path(__file__).with_name('witnesses.json').read_text())
    for row in rows:
        check(len(row) == 6 and all(type(v) is int for v in row), row)
        base,j,t,step,k,i = row
        check(j in old[base] and step in (1,10,100,1000) and 0 <= t < step, row)
        check(1 <= k <= 15 and 0 <= i <= 200, row)
        x = base + N*j + M*t
        m = M*step
        y = x**k
        p = 10**i
        check(y >= 10*p and (y//p)%10 == (y//(10*p))%10, row)
        # Check every nonconstant coefficient of (x+mT)^k, independently
        # of the generator's valuation estimate.
        for h in range(1,k+1):
            coeff = comb(k,h)*x**(k-h)*m**h
            check(coeff%(100*p) == 0, (row,h))
        seen = covered.setdefault((base,j),set())
        for r in range(t,1000,step):
            check(r not in seen, (row,r))
            seen.add(r)
    for (b,j),seen in covered.items():
        check(seen == set(range(1000)), (b,j))
        old[b].remove(j)
    check(old == EXPECTED_REMAINDER, old)
    print(len(rows),'witness rows cover',len(covered),'complete classes')
    print('Remaining', {b:sorted(js) for b,js in old.items()})
    print('PASS: 149990/150000 progressions covered for all nonnegative quotients')

if __name__ == '__main__':
    verify()
