"""Render a strictly checked nine-pivot certificate into an independent Lean theorem."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
cert = json.loads((here.parent / 'best.json').read_text())
source = json.loads((here.parent / 'sources/ringel.json').read_text())
chi = {tuple(x[:3]): x[3] for x in source['triples']}
assert cert['n'] == 9 and len(chi) == 84
assert list(chi) == list(combinations(range(9),3))
assert [chi[t] for t in chi] == json.loads((here.parent/'ringel-input.json').read_text())['signs']

def product(coef, t, u):
    sign = coef * (-1)**(sum(a>b for a,b in combinations(t,2)) + sum(a>b for a,b in combinations(u,2)))
    left, right = sorted((tuple(sorted(t)),tuple(sorted(u))))
    return sign,left,right

def cut(row):
    tag,p,a,b,c,d,_group,_index = row['why']
    assert tag == 'plucker' and row['weight'] == 1
    terms=[product(1,(p,a,b),(p,c,d)),product(-1,(p,a,c),(p,b,d)),product(1,(p,a,d),(p,b,c))]
    left,right=[[tuple(t) for t in row[key]] for key in ('less','greater')]
    low, = [x for x in terms if list(x[1:])==left]
    big, = [x for x in terms if list(x[1:])==right]
    third, = [x for x in terms if x!=low and x!=big]
    assert low[0]*chi[low[1]]*chi[low[2]] == third[0]*chi[third[1]]*chi[third[2]]
    return low,third,big

rows=[cut(r) for r in cert['terms']]
assert len(rows)==9
assert Counter(t for low,_,_ in rows for t in low[1:])==Counter(t for _,_,hi in rows for t in hi[1:])

def b(t): return '(bracket p '+' '.join(map(str,t))+')'
def signed(coef,t): return ('(-'+b(t)+')') if coef==-1 else b(t)
def prod(term):
    s,l,r=term
    return f'({signed(s,l)} * {b(r)})'
def key(t):return ''.join(map(str,t))
def logpair(term):return f'logPair {b(term[1])} {b(term[2])}'
def positive_or_negative_product(s1,pr1,s2,pr2):
    name={(1,1):'mul_pos',(-1,-1):'mul_pos_of_neg_of_neg',(-1,1):'mul_neg_of_neg_of_pos',(1,-1):'mul_neg_of_pos_of_neg'}[s1,s2]
    return s1*s2, f'({name} {pr1} {pr2})'
def signproof(term):
    s,t,u=term
    left='h'+key(t)
    if s<0:
        left='(neg_pos.mpr '+left+')' if chi[t]<0 else '(neg_neg_of_pos '+left+')'
    return positive_or_negative_product(s*chi[t],left,chi[u],'h'+key(u))

out=['''import Plucker

namespace GapProducts.Ringel

/-- Signed double area on the input points. There are no distinctness or ordering assumptions. -/
def bracket (p : Fin 9 → ℝ × ℝ) (i j k : Fin 9) : ℝ := area (p i) (p j) (p k)

/-- The nine quartic guards selected by the certificate. Each asserts that the
first two signed summands in its particular pivot equation have the same sign. -/
def ProductGuard (p : Fin 9 → ℝ × ℝ) : Prop :=''']
out+=['  '+' ∧\n  '.join('0 < '+prod(lo)+' * '+prod(other) for lo,other,_ in rows)]
out+=['','/-- The nine comparisons sum to a strict inequality from a number to itself. -/','theorem impossible_of_productGuard (p : Fin 9 → ℝ × ℝ) (h : ProductGuard p) : False := by',
      '  obtain ⟨'+', '.join(f'g{i}' for i in range(1,10))+'⟩ := h']
for i,(lo,other,hi) in enumerate(rows,1):
    # We use the canonical positive/negative product ordering in the stored guard.
    out += [f'  have row{i} : {logpair(lo)} < {logpair(hi)} := by',
            f'    have eqn : {prod(lo)} + {prod(other)} + {prod(hi)} = 0 := by',
            '      unfold bracket area','      ring',
            f'    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g{i}).1']
out+=['  unfold logPair at '+ ' '.join(f'row{i}' for i in range(1,10)),
      '  linarith only ['+', '.join(f'row{i}' for i in range(1,10))+']','']
negative=[t for t in chi if chi[t]<0]
out+=['/-- Negatively oriented triples from the published Ringel table, in sorted order. -/',
      'def negativeTriples : List (Nat × Nat × Nat) :=','  ['+', '.join('('+', '.join(map(str,t))+')' for t in negative)+']','',
      '/-- Agreement on all 84 increasing triples, with positive area counterclockwise. -/',
      'def Realizes (p : Fin 9 → ℝ × ℝ) : Prop :=',
      '  ∀ i j k : Fin 9, i < j → j < k →',
      '    if (i.val, j.val, k.val) ∈ negativeTriples then bracket p i j k < 0 else 0 < bracket p i j k','',
      'theorem productGuard_of_realizes (p : Fin 9 → ℝ × ℝ) (h : Realizes p) : ProductGuard p := by']
used=sorted({t for lo,other,_ in rows for term in (lo,other) for t in term[1:]})
for t in used:
    out+=['  have h'+key(t)+' : '+(f'0 < {b(t)}' if chi[t]>0 else f'{b(t)} < 0')+' :=',
          '    h '+' '.join(map(str,t))+' (by decide) (by decide)']
pr=[]
for lo,other,_ in rows:
    sig,proof=positive_or_negative_product(*signproof(lo),*signproof(other))
    assert sig==1
    pr.append(proof)
out+=['  exact ⟨'+',\n    '.join(pr)+'⟩','','/-- The full 84-sign table cannot be realized by nine real affine planar points. -/',
      'theorem not_realizable (p : Fin 9 → ℝ × ℝ) : ¬ Realizes p :=',
      '  fun h => impossible_of_productGuard p (productGuard_of_realizes p h)','','end GapProducts.Ringel']
(here/'Ringel.lean').write_text('\n'.join(out)+'\n')
print('9 comparisons,',len(used),'signed triangle hypotheses for guard construction')
