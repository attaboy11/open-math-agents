import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! A simultaneous divisibility condition for the pure binary terminal branch of Erdős 1052.
Quadratic reciprocity and Euler's criterion are supplied by Mathlib. -/

namespace TerminalOddSeed

/-- A prime congruent to 7 modulo 12 divides 3^(p/2) + 1, with an odd exponent. -/
theorem half_exponent {p : ℕ} (hp : p.Prime) (h : p % 12 = 7) :
    Odd (p / 2) ∧ (3 : ZMod p) ^ (p / 2) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 = 3 := by omega
  have h3 : p % 3 = 1 := by omega
  have hint : (p : ℤ) % 3 = 1 := by exact_mod_cast h3
  have hsmall : legendreSym 3 p = 1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    norm_num [hint, legendreSym.at_one]
  have hsym := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) (by decide) h4
  rw [hsmall, Nat.cast_ofNat] at hsym
  refine ⟨⟨p / 4, by omega⟩, ?_⟩
  have he := legendreSym.eq_pow p (3 : ℤ)
  rw [hsym] at he
  simpa using he.symm

/-- For every finite collection of the primes above, the same odd exponent works. -/
private theorem common (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ p % 12 = 7) :
    ∃ e : ℕ, Odd e ∧ ∀ p ∈ S, (3 : ZMod p)^e = -1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨e,he,ha⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    obtain ⟨hb,hc⟩ := hs p (Finset.mem_insert_self p S)
    obtain ⟨hodd,hpow⟩ := half_exponent hb hc
    refine ⟨e*(p/2), he.mul hodd, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · rw [Nat.mul_comm, pow_mul, hpow, he.neg_one_pow]
    · rw [pow_mul, ha q hq, hodd.neg_one_pow]

theorem arbitrarily_large_common_seed (S : Finset ℕ) (L : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 12 = 7) :
    ∃ e : ℕ, L < e ∧ Odd e ∧ ∀ p ∈ S, p ∣ 3^e+1 := by
  obtain ⟨e,he,ha⟩ := common S hs
  have h : Odd (2*L+1) := ⟨L,rfl⟩
  have hpos : 1 ≤ e := by obtain ⟨k,hk⟩ := he; omega
  refine ⟨e*(2*L+1), ?_, he.mul h, ?_⟩
  · have hb := Nat.mul_le_mul_right (2*L+1) hpos
    omega
  · intro p hp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [pow_mul, ha p hp, h.neg_one_pow, neg_add_cancel]

theorem mersenne_residue {p k : ℕ} (hp : p.Prime) (hgt : 3 < p)
    (heq : p+1=2^k) : p % 12 = 7 := by
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at heq <;> omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add] at heq
  have h4 : (p+1)%4=0 := by rw [heq]; simp
  have h3p : ¬3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with eq|eq <;> omega
  have h3succ : ¬3 ∣ p+1 := by
    rw [heq, ←pow_add]
    intro hd
    have hbad := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
    omega
  omega

theorem mersenne_common_seed (S : Finset ℕ) (L : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p+1=2^k) :
    ∃ e : ℕ, L < e ∧ Odd e ∧ ∀ p ∈ S, p ∣ 3^e+1 := by
  apply arbitrarily_large_common_seed S L
  intro p hp
  obtain ⟨hpr,hgt,k,hk⟩ := hs p hp
  exact ⟨hpr,mersenne_residue hpr hgt hk⟩

end TerminalOddSeed

namespace TerminalOddSeed

def MersennePrimes : Set ℕ := {p | p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p+1 = 2^k}

open scoped Classical in
noncomputable def seedPrimes (e : ℕ) : Finset ℕ :=
  (3^e+1).primeFactors.filter (fun p => p ∈ MersennePrimes)

/-- After discarding the unitary-perfect-number hypotheses, a uniform bound on the
pure binary prime divisors of odd ternary seeds is equivalent to finiteness of
the Mersenne primes above three. The cutoff on e can be arbitrarily large. -/
theorem uniform_seed_bound_iff (L : ℕ) :
    (∃ B : ℕ, ∀ e : ℕ, L < e → Odd e → (seedPrimes e).card ≤ B) ↔
      MersennePrimes.Finite := by
  classical
  constructor
  · rintro ⟨B,hB⟩
    by_contra h
    have hinf : MersennePrimes.Infinite := h
    obtain ⟨S,hS,hcard⟩ := hinf.exists_subset_card_eq (B+1)
    have hall : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p+1=2^k :=
      fun p hp => hS hp
    obtain ⟨e,he,hodd,hdiv⟩ := mersenne_common_seed S L hall
    have hsub : S ⊆ seedPrimes e := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨(hall p hp).1, hdiv p hp, by positivity⟩, hS hp⟩
    have hle := Finset.card_le_card hsub
    have hb := hB e he hodd
    omega
  · intro h
    refine ⟨h.toFinset.card, fun e _ _ => Finset.card_le_card ?_⟩
    intro p hp
    exact h.mem_toFinset.mpr (Finset.mem_filter.mp hp).2

end TerminalOddSeed
