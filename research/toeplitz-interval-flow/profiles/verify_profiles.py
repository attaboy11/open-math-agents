"""Deterministically reconstruct selected interval sums modulo distinct primes.
Each side is bounded by n*(n-1)!*(n-1)**(n-1). The C++ evaluator uses the
prefix/complement subset recurrence with independently mirrored suffix rows."""
import hashlib,json,math,pathlib,subprocess,sys
from fractions import Fraction
import tempfile
base=pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    exe=str(pathlib.Path(tmp)/'verify')
    subprocess.check_call(['c++','-O3','-std=c++20',str(base/'selected-crt.cpp'),'-o',exe])
    for entry in json.loads((base/'profiles.json').read_text()):
        n,r,d,l,h,f=(entry[k] for k in ('n','r','d','l','h','f'))
        assert f[0]==0 and sorted(f)==list(range(n)) and f[d]==r and f[d+1]<r and all(f[j]==j for j in range(r+1,n)) and 1<=d<r<n<=2*d and 0<=l<=h<n-d-1
        bound=n*math.factorial(n-1)*(n-1)**(n-1)
        mod=1;lr=[0,0];res=[]
        # 31-bit primes found by full trial division.
        p=2**31+1
        while mod<=bound:
            p-=2
            if any(p%q==0 for q in range(3,math.isqrt(p)+1,2)):continue
            vals=list(map(int,subprocess.check_output([exe,*map(str,(n,d,l,h,p)),*map(str,f)],text=True).split()))
            for i,x in enumerate(vals):lr[i]+=mod*(((x-lr[i])*pow(mod,-1,p))%p)
            res.append([p,*vals]);mod*=p
        assert 0<lr[0]<=bound and 0<lr[1]<=bound
        assert lr == [int(entry['one_sided_far']),int(entry['one_sided_near'])]
        print(n,lr,float(Fraction(*lr)),flush=True)
