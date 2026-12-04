"""Check dyadic constants and the exact extremal small-L quotient, independently."""
from array import array
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sympy

X=4**12
K=6_700_000_000_000_000
small=1500**2
D=10**15
weight=320651532371215
ordinary_tail = (Fraction(2,12) + Fraction(1,4)) * Fraction(2,2**12)
assert ordinary_tail == Fraction(5,24576)
low=Fraction(weight,D)+Fraction(1,3000)
high=Fraction(weight,D)+ordinary_tail+Fraction(1,2*(X+1))
assert low < Fraction(321,1000) and high < Fraction(321,1000)
# Events are multiples of the order plus one from the point when the prime
# enters. Use ceil(L/r) = 1+#positive multiples of r below L.
delta=array('i',[0])*small
for p in sympy.primerange(3,1500):
    r=int(sympy.n_order(2,p*p))
    delta[p*p]+=1+(p*p-1)//r
    for t in range(((p*p-1)//r+1)*r,small-1,r):
        delta[t+1]+=1
S,top_i,top_s=0,8,0
for i,d in enumerate(delta):
    S+=d
    if i>=8 and S*top_i>top_s*i: top_i,top_s=i,S
assert top_s*1000<=top_i*321
exact=sum((top_i+int(sympy.n_order(2,p*p))-1)//int(sympy.n_order(2,p*p)) for p in sympy.primerange(3,isqrt(top_i)+1))
assert exact==top_s
print(json.dumps({'cutoff':X,'published_prime_bound_strict':K,'small_L_maximum':[top_s,top_i],'raw_small_contributions_at_maximum':exact,'moderate_bound':str(low),'large_bound':str(high),'dyadic_tail':str(ordinary_tail),'prefix_end_inclusive':(X+1)**2-1,'published_end_exclusive':K*K},indent=2))
