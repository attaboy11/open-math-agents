"""Independent unpruned audit of the augmented path through k=6."""
from itertools import product

def measure(d):
    y = [0]
    for v in d:
        y.extend([y[-1] + v if v else None, y[-1] + 2*v])
    n = len(y)
    types = set()
    for i, a in enumerate(y):
        if a is None:
            continue
        for j in range(i+2, n, 2):
            m = (i+j)//2
            if y[j] is not None and y[m] is not None and a+y[j] == 2*y[m]:
                types.add((m-i, y[m]-a))
    return types

if __name__ == '__main__':
    for k in range(1, 7):
        n = 2*k+1
        predicted = {(0,)*n}
        for a in range(1, k+1):
            p = (1,)*a + (-1,)*(k-a)
            predicted.add(p+(0,)+p)
            predicted.add((1,)*a+(0,)*(n-2*a)+(1,)*a)
        tested = 0
        found = 0
        for d in product([0, 1, -1], repeat=n):
            if next((v for v in d if v), 1) < 0:
                continue
            tested += 1
            count = len(measure(d))
            if count <= k:
                assert count == k
                predicted.remove(d)
                found += 1
        assert not predicted and tested == (3**n+1)//2
        print(k, tested, found, flush=True)
