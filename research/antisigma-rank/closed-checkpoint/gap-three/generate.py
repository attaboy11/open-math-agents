"""Generate certified gap-three exclusion batches for all possible square roots."""
from argparse import ArgumentParser
from pathlib import Path
from math import isqrt, factorial, prod

LIMIT = 29886160
ROOTS = 5467
def factors(x):
    pf=[]
    i=2
    while i*i<=x:
        while x%i==0:
            pf.append(i); x//=i
        i += 1 if i==2 else 2
    if x>1:pf.append(x)
    return pf

def literal(xs):
    return '['+','.join(map(str,xs))+']'

def module(first,width):
    pairs=[]; primes=set(); used=0
    for t in range(first,first+width):
        for n in (t*t,2*t*t,max(0,t*t-3),max(0,2*t*t-3)):
            if 0<n<=LIMIT and (n+3)%6==0:
                x,y=factors(n),factors(n+3)
                primes.update(x); primes.update(y)
                used+=1
            else:x,y=[],[]
            pairs.append((x,y))
    bs=[prod(p for p in primes if low<p<=high) for low,high in [(9,81),(81,5625),(5625,30250000)]]
    # Use independent witnesses for each endpoint and each table slot.
    data='#['+','.join('('+literal(x)+','+literal(y)+')' for x,y in pairs)+']'
    code=f"""import GapThree
namespace AntisigmaSearch.SparseGap.B{first}
set_option maxRecDepth 18000
set_option maxHeartbeats 0
private def rows : Array (List ℕ × List ℕ) := {data}
private def buckets : FactorBuckets := ⟨{hex(bs[0])},{hex(bs[1])},{hex(bs[2])}⟩
"""
    for br,fac,name in zip(bs,[9,75,5500],['small','mid','big']):
        just=('by decide +kernel' if br==1 else 'coprime_of_inverse (w := '+hex(pow(factorial(fac),-1,br))+') (by decide +kernel)')
        code+=f'private theorem h{fac} : Nat.Coprime (Nat.factorial {fac}) buckets.{name} := {just}\n'
    code+=f"""
private theorem data_valid : ∀ (t : Fin {width}) (j : Fin 4),
    let n := start ({first}+t.val) j.val
    let r := rows[4*t.val+j.val]!
    usable n = true → rowOK buckets n r.1 r.2 = true := by decide +kernel

theorem excludes : NoGap {first} {width} := by
  intro t j
  dsimp only
  intro positive
  have hs := data_valid t j positive
  have hp := positive
  simp only [usable, decide_eq_true_eq] at hp
  exact row_sound hp.1 h9 h75 h5500 hs
#print axioms excludes
end AntisigmaSearch.SparseGap.B{first}
"""
    return code,used

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('dest',type=Path);p.add_argument('--width',type=int,default=256);args=p.parse_args()
    args.dest.mkdir(exist_ok=True,parents=True)
    total=0
    for first in range(0,ROOTS,args.width):
        width=min(args.width,ROOTS-first)
        code,used=module(first,width);total+=used
        (args.dest/f'Squares{first}.lean').write_text(code)
    print('Generated',total,'applicable witnesses (before de-duplication of starts).')
