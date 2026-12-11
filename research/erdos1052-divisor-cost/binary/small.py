"""Eliminate the odd exponents from 5 to 23 using the valuation of 2."""
from fractions import Fraction
from math import prod

def check_small(factors):
    def v2(n):
        return (n & -n).bit_length()-1
    def ratio(n):
        return Fraction(n+1,n)
    def weight(primes):
        return prod(ratio(p) for p in primes)
    worst=0
    for a in range(5,24,2):
        # Every member of F is already supplied on the left by the
        # binary seed or the successor of a member of F.
        pending=list(factors(2**a+1))
        F=set()
        while pending:
            p=pending.pop()
            if p>3 and p not in F:
                F.add(p)
                pending.extend(factors(p+1))
        # Split on the presence of 7 and 23 outside F. Both have
        # successor valuation 3. Other unforced primes cost at least 1.
        special={7,23}-F
        best=0
        for pick in [set(),{7},{23},{7,23}]:
            if not pick<=special:continue
            fixed=F|pick
            slots=a-sum(v2(p+1) for p in fixed)
            if slots<0:continue
            first=[]
            q=5
            while len(first)<slots:
                if (q not in F|special and factors(q)==(q,) and
                    all((q+1)%p for p in F)):
                    first.append(q)
                q+=2
            upper=ratio(2**a)*ratio(3**8)*weight(fixed)*weight(first)
            best=max(best,upper)
        assert 0<best<2
        worst=max(worst,best)
    print('Odd a = 5..23, normalized product at most',worst,'< 2')
