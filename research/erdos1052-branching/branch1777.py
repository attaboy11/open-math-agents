"""Erdős 1052 H3, exact arithmetic checks for the direct 1777 obstruction.
Every prime over 3 in either seed belongs to S. Two distinct primes in S
with successors divisible by 7 force 49 on the left and at most one 7
on the right of the product equation.

If 1777 divides 2^a+1, a is 37 modulo 74. Thus 2^37+1 divides 2^a+1.
If 1777 divides 3^e+1, e is 444 modulo 888, an odd multiple of 12.
Thus 3^12+1 divides 3^e+1. In each case the second supplier below is
forced as well. This does not preclude 1777 appearing deeper in the tree.
"""
from math import isqrt
def prime(p):
    return p >= 2 and all(p % i for i in range(2,isqrt(p)+1))
def order(b,p):
    return next(i for i in range(1,p) if pow(b,i,p)==1)
if not __debug__:
    raise RuntimeError('Run without -O')
assert all(prime(p) for p in (7,31,127,433,1777,6481,25781083))
assert 433+1 == 2*7*31 and order(2,433)==72 and order(3,433)==27
assert 1777+1 == 2*7*127
assert 2**37+1 == 3*1777*25781083 and 3**12+1 == 2*41*6481
assert order(2,1777)==74 and pow(2,37,1777)==1776
assert order(3,1777)==888 and pow(3,444,1777)==1776
assert 444==12*37 and 888==12*74
for p in (1777,25781083,6481):
    assert (p+1)%7==0
    print(p,'+ 1 = 7 *',(p+1)//7)
print('All arithmetic checks passed.')
