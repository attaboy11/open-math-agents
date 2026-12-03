"""Count guarded primes meeting the unrestricted t=3 shift criterion."""
import json
from math import isqrt
from verify import guard_primes,sieve

def main():
    bound=1_000_000_000
    _,_,good=guard_primes(bound)
    size=(bound-49)//120+1
    sieved=bytearray(size)
    # (p+3)/4 = 30j+13 ≡1 (mod 3). If a 2-mod-3 prime divides it, at least
    # two occur counting multiplicities, so the least is no larger than the sqrt.
    for q in sieve(isqrt((bound+3)//4)):
        if q%3!=2 or 30%q==0:continue
        j=-13*pow(30,-1,q)%q
        sieved[j::q]=bytes([1])*len(range(j,size,q))
    hits=sum(sieved[(p-49)//120] for p in good)
    print(json.dumps({'cutoff':bound,'guarded_primes':len(good),'positive_t3_divisor_criterion':hits},indent=2))

if __name__=='__main__':main()
