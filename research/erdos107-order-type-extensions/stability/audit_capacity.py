"""Check the arithmetic and equality cases for the one-error profile argument."""
from functools import cache
from math import comb
from audit_one_exception import capacity

P=cache(capacity)
def check(maximum):
    checked=0
    for m in range(3,maximum+1):
        for a in range(2,m+1):
            for b in range(2,m+1):
                parent=P(m,a,b)
                for c in range(1,a):
                    for d in range(1,min(b,m-c+2)):
                        if c+d<=m:
                            children=P(m,c,b)+P(m,a,d)
                            assert children<=parent
                            if children==parent and a+b>=m+2:
                                assert c+b>=m+1 and a+d>=m+1 and c+d==m
                        elif min(c,d)>=2:
                            assert c+d==m+1
                            assert P(m,c-1,b)+P(m,a,d-1)==parent-comb(m-1,c-1)
                        checked+=1
    return checked
if __name__=='__main__':print(check(42))
