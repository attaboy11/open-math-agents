import Semantics

namespace EgyptianCertificates.Record

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p_prime : p.Prime := by
  norm_num [p]

theorem residue : p % 24 = 1 ∧ p % 5 ≠ 1 := by decide

private def clean (n : ℕ) : Bool :=
  (List.range (n.sqrt+1)).all fun x =>
    decide (¬x∣n ∨ (x%4 ≠ 3 ∧ (n/x)%4 ≠ 3))

private theorem clean_sound {n : ℕ} (hn : 0<n) (chk : clean n = true)
    {q : ℕ} (hq : q%4 = 3) (hdiv : q ∣ n) : False := by
  obtain ⟨r,hr⟩ := hdiv
  have smaller (x y : ℕ) (hn' : n=x*y) (hl : x≤y) : x%4 ≠ 3 ∧ y%4 ≠ 3 := by
    have xp : 0<x := by by_contra! h; simp [show x=0 by omega] at hn'; omega
    have hsq : x ≤ n.sqrt := Nat.le_sqrt.mpr (hn' ▸ Nat.mul_le_mul_left x hl)
    have hmem : x ∈ List.range (n.sqrt+1) := List.mem_range.mpr (by omega)
    have h := of_decide_eq_true ((List.all_eq_true.mp chk) x hmem)
    have hu := h.resolve_left (not_not_intro (show x ∣ n from ⟨y,hn'⟩))
    simpa [hn',Nat.mul_div_cancel_left _ xp] using hu
  rcases le_total q r with hh|hh
  · exact (smaller q r hr hh).1 hq
  · exact (smaller r q (hr.trans (Nat.mul_comm _ _)) hh).2 hq

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem clean_one : clean (p+1) = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem clean_four : clean (p+4) = true := by decide +kernel

theorem divisor_hypothesis (q : ℕ) (hq : q%4=3) : ¬q∣p+1 ∧ ¬q∣p+4 :=
  ⟨clean_sound (by decide) clean_one hq, clean_sound (by decide) clean_four hq⟩

end EgyptianCertificates.Record
#print axioms EgyptianCertificates.Record.p_prime
#print axioms EgyptianCertificates.Record.divisor_hypothesis
