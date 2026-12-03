"""Small proof of the exact minimum cost at the unique worst-case input."""
import json
from math import isqrt

P = 363_652_249


def all_divisors(n):
    factors = []
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            factors.append(i)
            if n//i != i:
                factors.append(n//i)
    return sorted(factors)


def main():
    assert all_divisors(P) == [1, P] and P % 120 == 49
    assert all(q % 4 != 3 for t in (P+1, P+4) for q in all_divisors(t))
    counts = [0,0]
    for m in range(1,55):
        left = all_divisors(4*m*P + 1)
        right = all_divisors(4*m + 1)
        found = []
        for c in range(1,isqrt(m)+1):
            if m % (c*c):
                continue
            d = m//(c*c)
            for q in left:
                if (q+1) % (4*c*d) == 0:
                    a=(q+1)//(4*c*d)
                    assert 4*a*c*d-1 == q and (c*P+a) % q == 0
                    found.append(('left',a,c,d))
            for s in right:
                if (P+s) % (4*c*d) == 0:
                    k=(4*m+1)//s
                    found.append(('right',c,d,k,s))
            if m<54:
                counts[0]+=1
                counts[1]+=len(left)+len(right)
        if m<54:
            assert found==[]
        else:
            assert ('left',1,3,6) in found
            print(json.dumps({'p':P,'minimum_cost':m,'every_smaller_raw_shape_checked':counts[0],
                              'divisor_comparisons_below_minimum':counts[1],'all_witnesses_at_minimum':found,
                              'exact_division':f'3p+1 = 71 * {(3*P+1)//71}'},indent=2))

if __name__=='__main__':main()
