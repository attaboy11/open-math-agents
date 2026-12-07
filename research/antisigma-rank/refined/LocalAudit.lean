import RankedCensus

namespace AntisigmaCensus
open OMA.S_oeis_a231364 Finset ArithmeticFunction

/-- Factor once and sum the geometric series over each prime power. -/
def factorSigma (n : ℕ) : ℕ :=
  let fs := n.primeFactorsList
  ∏ p ∈ fs.toFinset, ∑ j∈range (fs.count p + 1), p^j

theorem factorSigma_eq {n : ℕ} (hn : 0 < n) : factorSigma n = sigma 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp only [factorSigma,Nat.primeFactorsList_count_eq,mul_one]
  rfl

def evalA (n : ℕ) : ℕ := (n+1)*n/2 - factorSigma n

theorem evalA_eq {n : ℕ} (hn : 0 < n) : evalA n = antisigma n := by
  unfold evalA
  rw [factorSigma_eq hn,← ant_sigma hn]
  omega

/-- Post-check of a contiguous list of `width` possible higher mates at one index. -/
def ordinates (width n : ℕ) : Bool :=
  let a := evalA n
  (List.range' (n+1) width).all fun m =>
    (a != evalA m) || (decide (n ∈ hits) && decide (m ∈ hits))

theorem band_sound {width n m : ℕ} (hn : 0 < n) (hl : n < m) (hh : m ≤ n + width)
    (check : ordinates width n = true) (mate : antisigma m = antisigma n) :
    n∈hits ∧ m∈hits := by
  have hmem : m ∈ List.range' (n+1) width := by
    apply List.mem_range'_1.mpr
    omega
  have H := List.all_eq_true.mp check m hmem
  have em : evalA n = evalA m := (evalA_eq hn).trans (mate.symm.trans (evalA_eq (by omega)).symm)
  simpa [em] using H

/-- A short-circuiting balanced walk of a contiguous block. -/
def block (width start : ℕ) : ℕ → Bool
  | 0 => ordinates width start
  | h+1 => block width start h && block width (start+2^h) h

theorem block_sound (w a h n : ℕ) (ha : a≤n) (hb : n<a+2^h)
    (ok : block w a h = true) : ordinates w n = true := by
  induction h generalizing a with
  | zero =>
    have he : a=n := by simp at hb; omega
    subst n
    exact ok
  | succ h ih =>
    simp only [block,Bool.and_eq_true] at ok
    rw [pow_succ] at hb
    by_cases hmid : n<a+2^h
    · exact ih a ha hmid ok.1
    · exact ih (a+2^h) (by omega) (by omega) ok.2

#print axioms factorSigma_eq
#print axioms block_sound
end AntisigmaCensus
