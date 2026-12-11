"""Integer witnesses bounding the number of cyclotomic packets for H3.
No theorem prover, solver, factor catalogue or numerical library is required.
Run with python TipPrices.py. See ORDER-PACKETS.md for the argument.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Run without optimization.')

def possible(x):
    """Every prime passes by Fermat. Pseudoprimes only weaken pruning."""
    if x < 5 or x % 2 == 0 or x % 3 == 0:
        return False
    return all(x == b or pow(b, x-1, x) == 1 for b in (2,3,5,7,11))

def tips(I,J):
    return [(p,j) for i in range(1,I+1) for j in range(J+1) if possible(p:=(1<<i)*3**j-1)]

def ceilings(B,h):
    """For every total cost t with 1≤t<B, enclose the inverse deficit."""
    z=1
    x=Q(1,1<<h)
    U=x**3/(1-x*x)
    dmin=(1-U)/(1+x)
    dmax=(1+x)/(1-U)
    costs=[]
    for t in range(1,B):
        z*=3
        m=z.bit_length()-1
        # 2^m/3^t lies between 1/2 and 1.
        assert z*dmax.denominator > (1<<m)*dmax.numerator
        assert z*dmin.denominator < (2<<m)*dmin.numerator
        lo=1-dmax*Q(1<<m,z)
        hi=1-dmin*Q(1<<m,z)
        assert 0<lo<=hi<1
        costs.append((t,lo,hi))
    return costs

def inc(p):
    r=next((r for r in range(1,5) if possible(2*r*p-1)),5)
    return min(Q(2,p+1),Q(1,p+1)+Q(1,p*r))

def verify(B,h,weights):
    R=ceilings(B,h)
    m=len(weights)
    I,J=25,17
    A=sorted(tips(I,J))
    D={p:inc(p) for p,j in A}
    T=Q(3,1<<I)+Q(1,3**J)+sum(D[p] for p,j in A[m:])
    T0=A[:m]
    for t,lo,hi in R:
        acts=[(i,p,j) for i,(p,j) in enumerate(T0) if (p+1)*hi>=1 and j<=t and weights[i]<B-t]
        rem=[T]
        for i,p,j in acts[::-1]:rem.append(rem[-1]+D[p])
        rem=rem[::-1]
        if rem[0]<lo:continue
        def step(i,left,f,d,mask,c):
            if c>=B-t or d+rem[i]<lo or f<1-hi:return
            if d+T>=lo:
                raise AssertionError((B,h,t,mask,c))
            if i==len(acts):return
            idx,p,j=acts[i]
            if left>=j:
                step(i+1,left-j,f*Q(p,p+1),d+D[p],mask+(idx,),c+weights[idx])
            step(i+1,left,f,d,mask,c)
        step(0,t,Q(1),Q(0),(),0)


    return sum(weights)

PRICES = {
    (53, 11): [49, 49, 51, 46, 21, 46, 29, 29, 41, 41, 41, 26, 16, 11, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0],
    (53, 17): [49, 49, 51, 46, 29, 43, 29, 29, 18, 38, 35, 24, 9, 9, 6, 4, 4, 4, 2, 0, 2, 0, 2, 0],
    (359, 11): [355, 355, 357, 352, 311, 323, 335, 335, 347, 230, 147, 200, 253, 306, 306, 267, 236, 250, 82, 69, 49, 36, 49, 28, 19, 16, 13, 11, 5, 3, 2, 2, 2, 1, 1],
    (665, 11): [661, 661, 663, 658, 617, 629, 641, 641, 653, 400, 453, 506, 559, 612, 612, 504, 420, 456, 249, 186, 132, 93, 132, 75, 51, 42, 36, 30, 15, 12, 6, 6, 6, 3, 3],
    (665, 17): [661, 661, 663, 658, 617, 629, 641, 641, 600, 400, 453, 506, 465, 289, 611, 341, 306, 306, 187, 139, 99, 70, 99, 56, 38, 32, 26, 22, 10, 7, 4, 4, 4, 2, 2],
    (359, 17): [355, 355, 357, 352, 311, 323, 335, 335, 294, 172, 147, 200, 216, 200, 306, 200, 176, 187, 73, 55, 39, 28, 39, 22, 15, 13, 11, 9, 4, 3, 2, 2, 2, 1, 1],
    (53, 9): [49, 49, 51, 46, 26, 46, 29, 29, 41, 41, 41, 28, 18, 11, 4, 4, 0, 4, 0, 0, 4, 0, 4, 0],
    (106, 17): [102, 102, 104, 99, 58, 70, 82, 82, 41, 65, 65, 41, 29, 29, 53, 34, 29, 32, 15, 11, 8, 6, 8, 5, 3, 3, 2, 2, 1, 1],
}

if __name__=='__main__':
    for (B,h),v in PRICES.items():
        assert all(type(w) is int and w >= 0 for w in v)
        W=verify(B,h,v)
        print(f'B={B}, b at least {h}, total weight {W}')
    print('All price inequalities verified.')

if __name__=='__main__':
    from math import isqrt
    for p in (4051,1013,87211,21803,79,19,4363953127297,13,5):
        assert p>3 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
    assert (1+2**25)%4051==0 and 4052%1013==0 and 1014%169==0
    assert (1+2**27)%87211==0 and 87212%21803==0 and 21804%79==0
    assert (1+2**27)%19==0 and 80%5==20%5==0
    assert (1+2**49)%4363953127297==0 and 4363953127298%(19**2)==0
    print('Checked the 25, 27 and 49 obstructions.')
