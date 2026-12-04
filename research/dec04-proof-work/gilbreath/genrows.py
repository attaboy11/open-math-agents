"""Select the least-cost verified cone covering for the fixed row-97 prefix."""
from pathlib import Path
from itertools import pairwise
import json

def prime_prefix(m):
    flags=bytearray(b'\x01')*(m+1)
    flags[:2]=b'\x00\x00'
    for p in range(2,int(m**0.5)+1):
        if flags[p]:flags[p*p::p]=b'\x00'*len(flags[p*p::p])
    return [p for p in range(m+1) if flags[p]]

primes=prime_prefix(180503)
assert len(primes)==16384
rows=[[2]+primes[1::2]]
for r in range(1,98):rows.append([abs(a-b) for a,b in pairwise(rows[-1])])
assert len(rows[97])==8096
bad=[[0] for r in rows]
for line,prefix in zip(rows,bad):
    for x in line:prefix.append(prefix[-1]+int(x>2))

def cone(base,end):
    for r in range(1,98):
        if bad[r][end+98-r]==bad[r][base+1]:return r
    raise AssertionError((base,end))

N=8095
points=list(range(0,N,32))+[N]
memo={N:(0,None)}
for b in reversed(points[:-1]):
    choices=[]
    for e in points:
        if not b<e<=b+512:continue
        r=cone(b,e)
        # Number of adjacent differences plus the overhead of a separate block.
        work=r*(e-b+97)-r*(r+1)//2+3500
        choices.append((work+memo[e][0],(e,r)))
    memo[b]=min(choices)
cert=[];b=0
while b!=N:
    e,r=memo[b][1];cert.append((b,e,r));b=e
print('Blocks:',len(cert),'Maximum rank:',max(r for _,_,r in cert),'operations:',sum(r*(e-b+97)-r*(r+1)//2 for b,e,r in cert))
checkpoint={'primes':len(primes),'lastPrime':primes[-1],'rank':97,'tailCounts':{str(x):rows[97][1:].count(x) for x in sorted(set(rows[97][1:]))},'cones':cert}
Path('cone-checkpoints.json').write_text(json.dumps(checkpoint,indent=2)+'\n')
start='''import Rows
namespace GilbreathRows
open OMA.S_oeis_a358692 GilbreathPrimes

'''
s=start
for i,(b,e,r) in enumerate(cert):
    s+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c{i} : blockGood {b} {e-b} {r} = true := by decide +kernel
'''
appendix='''private theorem use_block (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i)
    {lo sz r j : ℕ} (ht : lo+sz ≤ 8095) (hr1 : 0<r) (hr2 : r ≤ 97)
    (h : blockGood lo sz r = true) (hlo : lo ≤ j) (hhi : j < lo+sz) : g 97 (j+1) ≤ 2 := by
  have hx := blockGood_sound nth ht hr1 hr2 h (j-lo) (by omega)
  rwa [Nat.add_sub_of_le hlo] at hx

theorem checked (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i) :
    ∀ j : ℕ, j < 8192-97 → g 97 (j+1) ≤ 2 := by
  intro j hj
'''
def tree(a,b,indent):
    pad=' '*indent
    if a+1==b:
        return pad+f'exact use_block nth (by decide) (by decide) (by decide) c{a} (by omega) (by omega)\n'
    m=(a+b)//2
    return (pad+f'by_cases h{m} : j < {cert[m][0]}\n'+pad+'· '+tree(a,m,indent+2).lstrip(' ')+pad+'· '+tree(m,b,indent+2).lstrip(' '))
Path('ConeTable.lean').write_text(s+'\n'+appendix+tree(0,len(cert),2)+'\nend GilbreathRows\n')
