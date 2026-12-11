"""Independent arithmetic illustrations for the conditional index r = 1433."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

r = 1433
limit = max(m for m in range(r + 1) if 2*m <= r and (r-2*m+5)**2 >= 3*r+1)
survivors = []
for m in range(3, limit+1, 2):
    if any(m % d == 0 for d in range(2, isqrt(m)+1)):
        continue
    n = 2**m-1
    if pow(3, n-1, n) == 1:
        survivors.append(m)
assert limit == 686
assert survivors == [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607]
assert 2*521+607 > r
print("Highest binary successor valuation allowed by the precision bound", limit)
print("Mersenne exponent candidates surviving the Fermat test", survivors)
print("521 and 607 cannot coexist. At most",len(survivors)-1,"Mersenne leaves.")
