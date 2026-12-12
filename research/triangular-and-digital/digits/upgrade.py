"""Generate finite witness rows for 12 entire A217157 quotient classes."""
import json
from pathlib import Path

N = 2048000
M = N * 50000
CLOSED = {464895: [8036, 28036, 33036],
          1488895: [1473, 7473, 11723, 16723, 19973, 36723, 37473, 38973, 49973]}

def val(x, p):
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c

def visit(base, j, t=0, step=1):
    x = base + N*j + M*t
    m = M*step
    for k in range(1, 16):
        precision = min(val(m, 2)+val(k, 2), val(m, 5)+k-1+val(k, 5))
        digits = str(x**k)[::-1][:precision]
        for i in range(len(digits)-1):
            if digits[i] == digits[i+1]:
                yield [base, j, t, step, k, i]
                return
    if step >= 1000:
        raise ValueError((base, j, t, step))
    for b in range(10):
        yield from visit(base, j, t+step*b, step*10)

if __name__ == '__main__':
    rows = [row for base, js in CLOSED.items() for j in js for row in visit(base, j)]
    Path(__file__).with_name('witnesses.json').write_text(
        '[\n' + ',\n'.join(map(str, rows)) + '\n]\n')
    print(len(rows), 'rows')
