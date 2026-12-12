from pathlib import Path
from gen import witness
src = Path('Upper.lean').read_text()+"""
private def Window (a b : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p%2=1 → a ≤ p → p < b → Found p 18

private theorem merge {a b c : ℕ} (l : Window a b) (r : Window b c) : Window a c := by
  intro p hp ho hl hr
  by_cases h : p < b
  · exact l p hp ho hl h
  · exact r p hp ho (Nat.le_of_not_gt h) hr

"""
def make(a,b):
 global src
 n=(b-a)//2
 if n>64:
  c=a+2*(n//2)
  return f'(merge {make(a,c)} {make(c,b)})'
 ws=','.join(str(witness(a+2*j)) for j in range(n))
 src+=f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window{a} : Window {a} {b} := by
  let ws : Array ℕ := #[{ws}]
  have cert : ∀ i : Fin {n}, test ({a}+2*i.val) (ws[i.val]!) 18 = true := by decide +kernel
  intro p hp ho hl hr
  let i : Fin {n} := ⟨(p-{a})/2,by omega⟩
  have eq : {a}+2*i.val=p := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  exact sound hp h
"""
 return 'window'+str(a)
tree=make(5,10391)
src+="""
theorem upper (p : ℕ) (hp : Nat.Prime p) (lo : 3 < p) (hi : p < 10391) :
    Found p 18 := by
  have cert : Window 5 10391 :=
    """ + tree + """
  have ho : p%2=1 := by
    by_contra h
    have d : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rcases hp.eq_one_or_self_of_dvd _ d with e|e <;> omega
  exact cert p hp ho (by omega) hi

theorem lastPrime : Found 10391 19 :=
  sound (k := 19) (by norm_num) (by decide +kernel)

-- The exact statement registered as H1 of #162991.
theorem registered :
  ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ 3000 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p := by
  intro p hp lo hi
  obtain ⟨k, hk, _, hlt, hprim⟩ := upper p hp lo (by omega)
  exact ⟨k, hk, hlt, hprim⟩

end TriangularBound
"""
Path('Range.lean').write_text(src)
