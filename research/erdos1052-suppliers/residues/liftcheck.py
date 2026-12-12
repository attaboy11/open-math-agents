from math import gcd, prod, isqrt, lcm
from fractions import Fraction

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def trace(m,b,n):
    x,y=2,b
    for bit in bin(m)[2:]:
        if bit=='0':
            x,y=(x*x-2)%n,(x*y-b)%n
        else:
            x,y=(x*y-b)%n,(y*y-2)%n
    return x

def powerproof(n):
    assert n%2 and (n+1)%3**73==0 and (3**73-1)**2>n
    b=next(b for b in range(3,100) if trace(n+1,b,n)==2 and gcd(trace((n+1)//3,b,n)-2,n)==1)
    print('trace witness',b,'for',n)

def prove(n):
    if n<10**7:
        assert n>1 and all(n%j for j in range(2,isqrt(n)+1))
        return
    factors=cert[n]
    assert prod(factors)==n-1
    for r in set(factors):prove(r)
    b=next(b for b in range(2,200) if pow(b,n-1,n)==1 and all(gcd(pow(b,(n-1)//r,n)-1,n)==1 for r in set(factors)))
    print('Lucas witness',b,'for',n)

cert={35184036545023: [2, 3, 59, 3529, 28163767], 28163767: [2, 3, 1471, 3191], 2017593391637798911: [2, 3, 3, 3, 3, 5, 13, 29, 22817, 289566779], 289566779: [2, 193, 750173], 2305843009213693951: [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]}

x=(2**17-1)*(2**19-1)*2**9-1
q=7*x*2**13-1
p=2**61-1
u,v=4*3**73*q-1,4*3**73*p-1
small=[7,2**17-1,2**19-1,x,q]
for r in small+[p]:prove(r)
for n in [u,v]:powerproof(n)
a=lcm((u-1)//2,(v-1)//2)
assert a%2 and a%3 and u%24==v%24==11
assert u!=v and (v-u)%(2**15*3**74*5*13*37)==0
assert len(set(small+[p,u,v]))==8
for n in [u,v]:
    assert pow(2,a,n)==n-1 and pow(2,a,n*n)!=n*n-1
for r in small+[p]:
    assert r%8==7 and pow(2,a,r)!=r-1
for group in [small+[u],[p,v]]:
    gain=prod(Fraction(r+1,r) for r in group)
    assert gain==Fraction(2**63*3**73,group[-1])
    print('root',group[-1],'Mersenne leaves',sum((r & (r+1))==0 for r in group))
print('common odd exponent',a)
print('root difference',v-u)

# Any common exponent must be divisible by 35.
for n,factor in [(u,7),(v,5)]:
    assert (n-1)%factor==0 and pow(2,(n-1)//factor,n)!=1
assert a%35==0 and 2**5+1==3*11 and 2**7+1==3*43 and 44%11==0
print('all common exponents force an 11 collision')
