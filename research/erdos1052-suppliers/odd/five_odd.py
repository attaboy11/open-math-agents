"""Optional consequence of verify_odd.py, assuming a>=9 and <=5 suppliers."""
from fractions import Fraction as Q
from math import prod, isqrt
from verify_odd import data

def g(p):
    return Q(p+1,p)

def B(p):
    return Q(p+1,p-1)

def C(p):
    return Q(2*(p+1),2*p-1)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

assert all(prime(q) for q in (87211, 21803, 79, 19))
assert (2**27+1) % (87211*19) == 87212 % 21803 == 21804 % 79 == 0
assert 20 % 5 == 80 % 5 == 0
assert (2**9+1)%19 == 0

# When a shortest step is skipped, bound everything after it
# by the single factor of the skipped vertex.
for p, t in [(5,4), (19,2), (37,2), (11,4), (31,2)]:
    assert B((t+6)*p-1) <= g(t*p-1)
for p in (73,43,61,127):
    assert not prime(2*p-1)
H5 = g(5)*g(19)*g(37)*g(73)*B(8*73-1)
H11 = g(11)*g(43)*B(8*43-1)
assert H5 == Q(128,97) and H11 == Q(64,57)
P = g(31)*g(61)*B(8*61-1)*g(127)*B(8*127-1)/(1-Q(8,3*(2**13-2)))
assert [2**j-1 for j in range(3,13,2) if prime(2**j-1)] == [7,31,127]
assert [p for p in range(5,30) if prime(p) and p%3==2] == [5,11,17,23,29]
forced = data['forced']
assert {p for p in forced['11'] if p%3==2} == {17,83}
assert {p for p in forced['13'] if p%3==2} == {5,17,617}
assert all(7 in row for row in forced.values())
F = {int(e): g(2**9)*g(3**int(e))*prod(map(g,S))*P for e,S in forced.items()}

def check(case, value):
    assert value < 2
    print(case, value)

check("11, no 5", F[11]*C(11)*C(23)*C(29))
check("11, has 5 but no 11", F[11]*H5*C(23)*C(29))
check("11, 5 and 11, binary valuation at 3 equals 3", F[11]*g(5)*g(19)*H11*C(53))
check("11, 5 and 11, binary valuation at 3 at most 2", F[11]*H5*H11*C(161))
check("13, no 11", F[13]*C(23)*C(29))
check("13, 11 present", F[13]*H11*C(485))
check("19, no supplier slots", F[19])
