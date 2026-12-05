import Mathlib.Data.Nat.Prime.Factorial

/-! The prime-divisibility step of Erdős and Obláth's factorial-difference argument (§6, 1937). -/

namespace SquarePlusFactorial

/-- If a prime occurs exactly once in one factor of a square, it divides the other factor. -/
theorem prime_dvd_other_of_square {p a b x : ℕ} (hp : p.Prime) (hpa : p ∣ a)
    (hp2a : ¬ p^2 ∣ a) (hs : a*b = x^2) : p ∣ b := by
  obtain ⟨c, rfl⟩ := hpa
  have hpx : p ∣ x := hp.dvd_of_dvd_pow (hs ▸ dvd_mul_of_dvd_left (dvd_mul_right p c) b)
  obtain ⟨y, rfl⟩ := hpx
  have hcancel : p*(c*b) = p*(p*(y*y)) := by
    simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs
  have hpc : p ∣ c*b := ⟨y*y, Nat.eq_of_mul_eq_mul_left hp.pos hcancel⟩
  apply (hp.dvd_mul.mp hpc).resolve_left
  rintro ⟨k, rfl⟩
  exact hp2a ⟨k, by rw [pow_two, Nat.mul_assoc]⟩

/-- Applied to a factorial difference, every prime occurring once in i! divides Q−1. -/
theorem prime_dvd_quotient_sub_one {p i Q x : ℕ} (hp : p.Prime) (hpi : p ∣ i.factorial)
    (hp2i : ¬ p^2 ∣ i.factorial) (hs : i.factorial*(Q-1) = x^2) : p ∣ Q-1 :=
  prime_dvd_other_of_square hp hpi hp2i hs

end SquarePlusFactorial
