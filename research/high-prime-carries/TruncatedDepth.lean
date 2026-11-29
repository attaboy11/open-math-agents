import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization

namespace HighCarryDensity

/-- Above X^(1/D), carries in the cofactor of any y ≤ X can only have depth <D. -/
theorem finite_carry_depth {X y p D : ℕ} (hp : 2 ≤ p) (hy : y ≤ X) (large : X < p^D) :
    (∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((y/p) % p^j)) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j < D ∧ p^j ≤ 2*((y/p) % p^j) := by
  constructor
  · rintro ⟨j,hj,carry⟩
    refine ⟨j,hj,?_,carry⟩
    by_contra! h
    have power := Nat.pow_le_pow_right (by omega : 0<p) h
    have scale := Nat.mul_le_mul_right (y/p) hp
    have maxRes := Nat.mod_le (y/p) (p^j)
    have div := Nat.mul_div_le y p
    omega
  · rintro ⟨j,hj,_,carry⟩
    exact ⟨j,hj,carry⟩

/-- A prime dividing the index divides its central binomial coefficient only if its
    cofactor has a doubling carry. The first step is the finite Kummer witness
    argument used by @futurum-dev for Erdős #396. We then strip the final zero digit. -/
theorem cofactor_carry_of_dvd {y p : ℕ} (hp : p.Prime) (div : p ∣ y)
    (binom : p ∣ y.centralBinom) :
    ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((y/p) % p^j) := by
  have val := Nat.factorization_choose' (p:=p) (n:=y) (k:=y)
    (b:=Nat.log p (y+y)+1) hp (by omega)
  have positive := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero y) binom
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, val] at positive
  obtain ⟨d,hd⟩ := Finset.card_pos.mp positive
  obtain ⟨range, carry⟩ := Finset.mem_filter.mp hd
  obtain ⟨one, _⟩ := Finset.mem_Ico.mp range
  cases d with
  | zero => omega
  | succ j =>
    have eqy : p*(y/p)=y := Nat.mul_div_cancel' div
    have residue : y % p^(j+1) = p*((y/p)%p^j) := by
      conv => lhs; lhs; rw [← eqy]
      rw [Nat.pow_succ, Nat.mul_comm (p^j) p, Nat.mul_mod_mul_left]
    rw [residue, Nat.pow_succ, Nat.mul_comm (p^j) p, ← Nat.mul_add] at carry
    have hx := Nat.le_of_mul_le_mul_left carry hp.pos
    have hj : 1 ≤ j := by
      cases j with
      | zero => simp [Nat.mod_one] at hx
      | succ j => omega
    exact ⟨j,hj,by omega⟩

end HighCarryDensity
