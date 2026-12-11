"""Independent primality checks with Python integers and the standard library.

Lucas witnesses prove that the multiplicative order modulo every prime
divisor of n equals n−1. For an elliptic step, every prime divisor l of
n inherits a nonsingular curve with point Q=sP of exact prime order q.
If n were composite, take l<=sqrt(n). Hasse gives q<=(n^(1/4)+1)^2,
contradicting the checked bound. Modular inversions must all succeed,
so that each curve operation is valid simultaneously over every F_l.
"""
from math import prod,gcd
if not __debug__:
    raise RuntimeError('Run without -O so arithmetic assertions are active')

def check_curve(n,q,s,a,xy):
    assert n>3 and gcd(n,6)==1 and s>0
    # q > (n^(1/4)+1)^2, using integer arithmetic twice.
    assert (q-1)**2>n and ((q-1)**2+n)**2>4*(q+1)**2*n
    x,y=xy
    b=(y*y-x**3-a*x)%n
    assert gcd(4*a**3+27*b*b,n)==1
    def add(P,R):
        if P is None:return R
        if R is None:return P
        x,y=P
        u,v=R
        if x==u:
            if (y+v)%n==0:return None
            assert y==v
            m=(3*x*x+a)*pow(2*y,-1,n)%n
        else:
            m=(y-v)*pow(x-u,-1,n)%n
        w=(m*m-x-u)%n
        return w,(m*(x-w)-y)%n
    def mul(k,P):
        R=None
        for bit in bin(k)[2:]:
            R=add(R,R)
            if bit=='1':R=add(R,P)
        return R
    Q=mul(s,(x%n,y%n))
    assert Q is not None and mul(q,Q) is None

def prove(lucas,ecpp):
    lucas={int(k):v for k,v in lucas.items()}
    ecpp={int(k):v for k,v in ecpp.items()}
    assert not lucas.keys() & ecpp.keys()
    proved={2}
    for n in sorted(lucas.keys()|ecpp.keys()):
        if n in lucas:
            b,fs=lucas[n]
            assert n>2 and len({p for p,k in fs})==len(fs)
            assert all(p in proved and k>=1 for p,k in fs)
            assert prod(p**k for p,k in fs)==n-1
            assert pow(b,n-1,n)==1
            assert all(gcd(pow(b,(n-1)//p,n)-1,n)==1 for p,k in fs)
        else:
            q,s,a,xy=ecpp[n]
            assert q in proved
            check_curve(n,q,s,a,xy)
        proved.add(n)
    return proved
