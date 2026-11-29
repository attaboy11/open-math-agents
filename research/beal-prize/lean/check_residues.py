#!/usr/bin/env python3
"""Exponent-complete Beal modular checks, including nonunit preperiods. No dependencies."""
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, lcm


def powers(base, modulus, start=3):
    """Residues from exponents start,start+1,... through the first repeated member."""
    if modulus < 1 or start < 0:
        raise ValueError("positive modulus and nonnegative first exponent required")
    first = {}
    r = pow(base, start, modulus)
    n = start
    while r not in first:
        first[r] = n
        r = r * base % modulus
        n += 1
    return first, first[r]-start, n-first[r]


def check_mod(a, b, c, *moduli, start=3):
    """Return an actual modular witness or None if the product excludes all exponents."""
    M = lcm(*moduli)
    A = powers(a, M, start)[0]
    B = powers(b, M, start)[0]
    C = powers(c, M, start)[0]
    for ra, x in A.items():
        for rb, y in B.items():
            rc = (ra+rb) % M
            if rc in C:
                z = C[rc]
                assert all((pow(a,x,m)+pow(b,y,m)-pow(c,z,m))%m==0 for m in moduli)
                return x,y,z
    return None


def prime_factors(n):
    factors=[]
    p=2
    while p*p<=n:
        if n%p==0:
            factors.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:factors.append(n)
    return factors


def is_squarefree(n):
    return all(n%(p*p) for p in prime_factors(n))


def audit():
    # The ternary state repeats once for each individual base. The joint search
    # compares compatible residues modulo the common least common multiple.
    for a in range(2,7):
        for m in range(1,65):
            orbit, prefix, period=powers(a,m)
            brute=[pow(a,i,m) for i in range(3,3+3*m+1)]
            assert set(orbit)==set(brute)
            assert 0<=prefix and period>0
            assert brute[prefix:prefix+period]==brute[prefix+period:prefix+2*period]
    assert powers(2,32)==({8:3,16:4,0:5},2,1)
    assert check_mod(2,5,7,8) is not None and check_mod(2,5,7,7) is not None
    assert check_mod(2,5,7,8,7) is None
    print("At bases (2,5,7), modulus 8 witness",check_mod(2,5,7,8),
          "and modulus 7 witness",check_mod(2,5,7,7),
          "cannot coexist; modulus 56 excludes every exponent triple at least 3.")
    # Representative prime and composite denominators from q = 7 mod 8.
    for q in [7,15,23,31,39,47,55,63,71,79,87,95,103,111,119,127]:
        assert check_mod(2,q-2,q,8,q) is None
    moduli=[m for m in range(1,201) if is_squarefree(m)]
    period=lcm(*(p-1 for m in moduli for p in prime_factors(m)))
    E=1+period
    for m in moduli:
        for a in range(0,65):
            assert pow(a,E,m)==a%m
    # A false real Beal solution would also cause the checker to reject valid
    # residue sets. This scaled Fermat-type identity provides an exact control.
    # 3^3 + 6^3 = 3^5. It fails the primitive-base condition as intended.
    assert 3**3+6**3==3**5
    for m in range(1,257):
        assert check_mod(3,6,3,m) is not None
    print("Passed 320 complete-orbit comparisons, 16 family representatives,",
          len(moduli),"simultaneous squarefree modulus tests, and 256 positive controls.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("arguments",nargs="*",type=int,metavar="N",help="A B C m [m ...]")
    args=parser.parse_args().arguments
    if args:
        if len(args)<4:parser.error("supply A B C and at least one modulus")
        a,b,c,*ms=args
        proof=check_mod(a,b,c,*ms)
        print("Every exponent triple x,y,z ≥ 3 excluded." if proof is None else f"Congruence witness (x,y,z) = {proof}.")
    else:
        audit()
