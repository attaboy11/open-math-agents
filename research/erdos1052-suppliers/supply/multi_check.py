"""Independent replay for v2(e)=1 or 2, given seeds1 and seeds2.
Use python3 multi_check.py in the directory containing those files.
An optional argument specifies their common directory.
"""
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
import sys
from prefix_check import subsets, admissible

if not __debug__:
    raise RuntimeError("Run without optimization")

CAP = 1 << 116
allowed = lru_cache(maxsize=200000)(admissible)

def run(folder, mode):
    spent = 5 if mode == 1 else 41
    stack = []
    for line in (folder/("seeds"+str(mode))).read_text().splitlines():
        seed = tuple(map(int,line.split()))
        assert sorted(set(seed)) == list(seed)
        assert spent in seed and max(seed) <= 1000
        assert sum(p%3 == 2 for p in seed) == 5
        num = prod(p+1 for p in seed)
        den = 2*prod(seed)
        # An included prime is still free if no prefix successor uses it
        # and the reserved root is different.
        front = tuple(p for p in seed if num%p != 0 and p != spent)
        assert num%spent != 0
        stack.append((1000,front,num,den))
    rows = len(stack)
    calls = tested = largest = maxfront = 0
    hist = Counter()
    while stack:
        last,front,num,den = stack.pop()
        calls += 1
        if num >= den:
            continue
        hist[last.bit_length()] += 1
        maxfront = max(maxfront,len(front))
        lo = max(last+2,1+den//(den-num))
        hi = ((2*len(front)+8)*den)//(den-num)
        largest = max(largest,hi)
        assert hi < CAP
        for y,unused in subsets(front,hi):
            X = y << max(1, ((lo-1)//y).bit_length())
            while X <= hi:
                assert X >= lo
                q = X-1
                if q%3 == 1:
                    tested += 1
                    if allowed(q):
                        stack.append((q,unused+(q,),num*X,den*q))
                X *= 2
    print("mode",mode,"rows",rows,"nodes",calls,"tested",tested,"max width",maxfront,"max upper",largest)
    print("upper bit length",largest.bit_length(),"largest accepted prefix bit length",max(hist))
    print(sorted(hist.items()))
    return rows,calls

if __name__ == "__main__":
    folder = Path(sys.argv[1]) if len(sys.argv)>1 else Path(".")
    assert run(folder,2) == (25,78505)
    assert run(folder,1) == (174,2445375)
