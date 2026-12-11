from math import prod, isqrt
from fractions import Fraction as Q
def closure(a,e):
    todo=[2**a+1,3**e+1]
    S=set()
    while todo:
        x=todo.pop()
        while x%2==0:x//=2
        while x%3==0:x//=3
        while x>1:
            q=next((k for k in range(5,isqrt(x)+1,2) if x%k==0),x)
            if q in S:return None
            todo.append(q+1)
            x//=q
            S.add(q)
    return sorted(S)

def main():
    wins=[]
    for a in range(1,24):
        for e in (1,3,5,7):
            S=closure(a,e)
            if S is not None and (2**a+1)*(3**e+1)*prod(p+1 for p in S)==2**(a+1)*3**e*prod(S):
                wins.append((a,e,S,2**a*3**e*prod(S)))
    assert wins==[(1,1,[],6),(2,1,[5],60),(6,1,[5,7,13],87360)]
    print("solutions through a=23",wins)
    assert all(all(p%i for i in range(2,isqrt(p)+1)) for p in (5,17,257,65537,31,61,23,137,547,25781083,920753))
    assert pow(2,111,25781083)==25781082 and 25781084%920753==0 and 920754%289==0
    print("a=111 excluded")
    for x,y in [(Q(8,7)*Q(140,138)*Q(32,31)*Q(62,61)*Q(244,242)*Q(256,253)*Q(192,191),Q(5,4)),(Q(416,414)*Q(128,127)*Q(1016,1014)*Q(3072,3071),Q(65,64)),(Q(824,822)*Q(3072,3071),Q(515,512))]:
        assert x<y/(1+Q(1,2**14))
        print(x,'<',y/(1+Q(1,2**14)))
if __name__=='__main__':main()
