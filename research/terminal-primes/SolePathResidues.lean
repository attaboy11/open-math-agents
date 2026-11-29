import Std

namespace SolePathResidues

/-- Cost of a chain edge between odd primes greater than three. -/
def weight (x y : Nat) : Nat :=
  if x % 3 = 2 then 6 else if y % 3 = 2 then 4 else 2

/-- Congruences force any cofactor in x + 1 = m y to pay this cost. -/
theorem cofactor_bound {x y m : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0) (h : x + 1 = m * y) :
    weight x y ≤ m := by
  have cap : weight x y ≤ 6 := by unfold weight; split <;> (try split) <;> decide
  by_cases large : 6 ≤ m
  · exact Nat.le_trans cap large
  have small : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases small with h0 | h1 | h2 | h3 | h4 | h5 <;>
    subst m <;> unfold weight <;> split <;> (try split) <;> omega

theorem edge_bound {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hx3 : x % 3 ≠ 0) (hy3 : y % 3 ≠ 0) (hd : y ∣ x + 1) :
    weight x y * (y - 1) ≤ x - 1 := by
  obtain ⟨m, hm⟩ := hd
  have h : x + 1 = m * y := hm.trans (Nat.mul_comm y m)
  have hw := cofactor_bound hx hy hx3 hy3 h
  have h2 : 2 ≤ weight x y := by unfold weight; split <;> (try split) <;> decide
  have hpos : 0 < y := by omega
  have decomp : m * y = m * (y - 1) + m := by
    conv => lhs; rw [show y = (y - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have := Nat.mul_le_mul_right (y-1) hw
  omega

/-- The third index is the product of the successive cofactor lower bounds. -/
inductive Path : Nat → Nat → Nat → Prop where
  | nil (t : Nat) : Path t t 1
  | snoc {t x y w : Nat} : Path t x w →
      x % 2 = 1 → y % 2 = 1 → x % 3 ≠ 0 → y % 3 ≠ 0 → y ∣ x + 1 →
      Path t y (w * weight x y)

theorem path_bound {t q w : Nat} (chain : Path t q w) : w * (q - 1) ≤ t - 1 := by
  induction chain with
  | nil => simp
  | snoc path hx hy hx3 hy3 hd ih =>
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (edge_bound hx hy hx3 hy3 hd)) ih

/-- A fork at the end of the path must also pay for both odd children. -/
theorem fork_bound {a t q w p r : Nat} (chain : Path t q w) (seed : t ≤ 2^a + 1)
    (fork : 2 * (p * r) ∣ q + 1) :
    w * (2 * (p*r) - 2) ≤ 2^a := by
  have hb := path_bound chain
  have hd := Nat.le_of_dvd (Nat.zero_lt_succ q) fork
  have hh : 2*(p*r)-2 ≤ q-1 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left w hh) (Nat.le_trans hb (by simpa using Nat.sub_le_sub_right seed 1))

end SolePathResidues
