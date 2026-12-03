from pathlib import Path
from collections import defaultdict
import json
d=json.loads(Path('strongest-blockers.json').read_text());P=d['points']
parts=['''import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace AngularCovers

def sameSide (a b : ℝ) : Prop := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

private theorem failSide {a b : ℝ} (h : ¬sameSide a b) :
    (a ≤ 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b ≤ 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inl ⟨ha.le, le_of_not_gt (fun hb => h (Or.inr ⟨ha, hb⟩))⟩
  · by_cases hb : 0 ≤ b
    · exact Or.inl ⟨ha.le, hb⟩
    · exact Or.inr ⟨ha.ge, le_of_not_ge hb⟩
  · exact Or.inr ⟨ha.le, le_of_not_gt (fun hb => h (Or.inl ⟨ha, hb⟩))⟩
''']
def rat(c):return f'({c} : ℝ)'
for r in d['required_singletons']:
 i=r['center']; left=[]
 for h in r['hexagons']:
  j=h.index(i);expr=[]
  for a in (h[j-1],h[(j+1)%6]):
   dx,dy=P[a][0]-P[i][0],P[a][1]-P[i][1]
   expr.append(f'({rat(dy)}*u-{rat(dx)}*v)')
  left.append('sameSide '+' '.join(expr))
 n=len(left)
 parts.append(f'/-- The two neighbors in each listed convex hexagon at source label {d["source_labels"][i]}. -/\ntheorem center_{i} (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :\n    '+' ∨\n    '.join(left)+''' := by
  by_contra h
  simp only [not_or] at h
  rcases h with ⟨'''+','.join(f'h{i}' for i in range(n))+'''⟩
'''+' <;>\n'.join(f'  rcases failSide h{m} with ⟨a{m}, b{m}⟩ | ⟨a{m}, b{m}⟩' for m in range(n))+'''
  all_goals
    rcases hn with hu | hv
    · rcases lt_or_gt_of_ne hu with hd | hd <;> linarith
    · rcases lt_or_gt_of_ne hv with hd | hd <;> linarith
''')
parts.append('end AngularCovers\n'+'\n'.join(f'#print axioms AngularCovers.center_{r["center"]}'for r in d['required_singletons'])+'\n')
Path('AngularCovers.lean').write_text('\n'.join(parts))
