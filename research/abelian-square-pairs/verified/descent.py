"""Small obstructions to induction on the ternary path.
Count every retained progression before and after deleting two symbols.
The alphabet is . (mixed), + and - (the two equal pairs).
"""
from collections import Counter
from itertools import combinations
from augmented_direct import measure

def count(s):
    return len(measure(tuple({'.':0,'+':1,'-':-1}[x] for x in s)))

for word in ['.+.-.-.+.+.-.', '++.+.....+.+..++..+']:
    n = len(word)
    base = count(word)
    hist = Counter(count(word[:i]+word[i+1:j]+word[j+1:])
                   for i,j in combinations(range(n),2))
    print(word, n, base, sorted(hist.items()))
    assert sum(hist.values()) == n*(n-1)//2
    assert min(hist) >= base > n//2
