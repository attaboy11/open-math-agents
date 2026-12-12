import math
from pathlib import Path
def witness(p):
 for d in range(2,math.isqrt(p)+1):
  if p%d==0:return d
 n=p-1;f=[]
 for q in range(2, math.isqrt(n)+1):
  if n%q==0:
   f.append(q)
   while not n%q:n//=q
 if n>1:f.append(n)
 for k in range(2,20):
  g=k*(k+1)//2
  if g<p and all(pow(g,(p-1)//q,p)!=1 for q in f):
   assert k<=18 or p==10391
   return k
 raise ValueError(p)
def block(a,m):
 ws=','.join(str(witness(a+2*j)) for j in range(m))
 return f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block{a} (u : Fin {m}) (hp : Nat.Prime ({a} + 2*u.val)) :
    Found ({a} + 2*u.val) 18 := by
  let ws : Array ℕ := #[{ws}]
  have cert : ∀ i : Fin {m}, test ({a}+2*i.val) (ws[i.val]!) 18 = true := by decide
  exact sound hp (cert u)
"""
if __name__=='__main__':
 Path('Trial.lean').write_text(Path('Upper.lean').read_text()+block(5,32)+block(10201,32)+'\nend TriangularBound\n')
