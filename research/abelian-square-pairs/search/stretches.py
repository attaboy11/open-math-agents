"""Check the seven-run construction, including every claimed factor and its signature."""
from itertools import product
from collections import Counter
def solve(a,b,c,d,e,f,g):
    assert c<=e
    w='D'*a+'C'*b+'D'*c+'C'*d+'D'*e+'C'*f+'D'*g
    seen=set()
    def claim(v):
        assert v in w,(w,v)
        L=len(v)//2
        assert len(v)%2==0 or v[L]=='D'
        assert v[:L].count('C')==v[-L:].count('C')
        seen.add((v.count('C')//2,v.count('D')))
    M=max(a,c,e,g)
    S,L,B=sorted((b,d,f))
    for i in range(1,M+1):claim('D'*i)
    for i in range(1,1+B//2):claim('C'*(2*i))
    r,s=min(b,d),min(d,f)
    for x in range(1,L+1):
        if x<=r: claim('C'*x+'D'*c+'C'*x)
        elif x<=s: claim('C'*x+'D'*e+'C'*x)
        else: claim('C'*(x-d)+'D'*c+'C'*d+'D'*e+'C'*x)
    for p in range(1,1+min(a,c)):
        v='C'*r+'D'*c+'C'*r
        claim('D'*p+v if b<=d else v+'D'*p)
    for p in range(1,1+min(c,g)):
        v='C'*s+'D'*e+'C'*s
        claim('D'*p+v if d<=f else v+'D'*p)
    case='long'
    if d<f:
        x=min(b+d,f)
        v='C'*(x-d)+'D'*c+'C'*d+'D'*e+'C'*x
        for p in range(min(a,g,e-c)+1):claim(v+'D'*p if x==f else 'D'*p+v)
    else:
        case='short'
        v='C'*f+'D'*e+'C'*f
        for p in range(1,1+min(e,g)):claim(v+'D'*p)
        W=max(min(c,max(a,g)),min(e,g))
        if 2*M+2*W==a+c+e+g and S==L:
            if d==f:
                case='tie_right'
                for p in range(c+1):
                    for q in range(min(e,g)+1):claim('D'*p+v+'D'*q)
            elif c<e:
                case='tie_short'
                claim(v+'D'*g)
            else:
                case='tie_equal'
                u,v=d%2,0
                if (d+1)//2==b:
                    u,v=1,1+d%2
                    case='tie_adjust'
                claim('C'*u+'D'*c+'C'*d+'D'*c+'C'*v)
    assert 2*len(seen)>=len(w),(w,seen)
    return case
if __name__=='__main__':
    cases=Counter(solve(*z) for z in product(range(1,7),repeat=7) if z[2]<=z[4])
    print(sum(cases.values()),sorted(cases.items()))
