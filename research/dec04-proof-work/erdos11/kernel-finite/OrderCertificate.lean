import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-! Binary powering and verifiable multiplicative-order certificates for the exponent sieve. -/
namespace SmallSieve
open Finset

def fastPow {M : Type*} [Monoid M] (a : M) (e : ℕ) : M :=
  if _h : e = 0 then 1 else
    let x := fastPow a (e/2)
    if e%2=0 then x*x else x*x*a
termination_by e
decreasing_by omega

theorem fastPow_correct {M : Type*} [Monoid M] (a : M) (e : ℕ) : fastPow a e = a^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [fastPow]
    split_ifs with he h2
    · simp [he]
    · dsimp only
      rw [ih _ (by omega : e/2<e), ← pow_add]
      congr 1
      omega
    · dsimp only
      rw [ih _ (by omega : e/2<e), ← pow_add, ← pow_succ]
      congr 1
      omega

def cert (p r : ℕ) : Bool :=
  decide (0<r) && decide (fastPow (2 : ZMod (p*p)) r = 1) &&
    decide (∀ q ∈ r.primeFactors, fastPow (2 : ZMod (p*p)) (r/q) ≠ 1)

theorem cert_sound {p r : ℕ} (h : cert p r) : orderOf (2 : ZMod (p*p)) = r := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq,
    fastPow_correct] at h
  apply orderOf_eq_of_pow_and_pow_div_prime h.1.1 h.1.2
  intro q hq hd
  exact h.2 q (Nat.mem_primeFactors.mpr ⟨hq, hd, h.1.1.ne'⟩)

end SmallSieve

/- Verified multiplicative orders at prime squares. -/
namespace SmallSieve
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def ord (p : ℕ) : ℕ :=
  (if p < 43 then (if p < 19 then (if p < 11 then (if p < 5 then (if p=3 then 6 else 0) else (if p < 7 then (if p=5 then 20 else 0) else (if p=7 then 21 else 0))) else (if p < 13 then (if p=11 then 110 else 0) else (if p < 17 then (if p=13 then 156 else 0) else (if p=17 then 136 else 0)))) else (if p < 31 then (if p < 23 then (if p=19 then 342 else 0) else (if p < 29 then (if p=23 then 253 else 0) else (if p=29 then 812 else 0))) else (if p < 37 then (if p=31 then 155 else 0) else (if p < 41 then (if p=37 then 1332 else 0) else (if p=41 then 820 else 0))))) else (if p < 71 then (if p < 59 then (if p < 47 then (if p=43 then 602 else 0) else (if p < 53 then (if p=47 then 1081 else 0) else (if p=53 then 2756 else 0))) else (if p < 61 then (if p=59 then 3422 else 0) else (if p < 67 then (if p=61 then 3660 else 0) else (if p=67 then 4422 else 0)))) else (if p < 83 then (if p < 73 then (if p=71 then 2485 else 0) else (if p < 79 then (if p=73 then 657 else 0) else (if p=79 then 3081 else 0))) else (if p < 89 then (if p=83 then 6806 else 0) else (if p < 97 then (if p=89 then 979 else 0) else (if p=97 then 4656 else 0))))))
private theorem row0 : ∀ i : Fin 100, (i.val+0).Prime →
    i.val+0 ≠ 2 → cert (i.val+0) (ord (i.val+0)) := by decide +kernel
private theorem row100 : ∀ i : Fin 1, (i.val+100).Prime →
    i.val+100 ≠ 2 → cert (i.val+100) (ord (i.val+100)) := by decide +kernel

theorem order_exact (p : ℕ) (hp : p.Prime) (h2 : p≠2) (hb : p≤100) :
    orderOf (2 : ZMod (p*p)) = ord p := by
  apply cert_sound
  by_cases h0 : p < 100
  · have hej : p-0+0=p := by omega
    have h := row0 ⟨p-0, by omega⟩
    change (p-0+0).Prime → p-0+0≠2 → cert (p-0+0) (ord (p-0+0)) at h
    rw [hej] at h
    exact h hp h2
  by_cases h100 : p < 101
  · have hej : p-100+100=p := by omega
    have h := row100 ⟨p-100, by omega⟩
    change (p-100+100).Prime → p-100+100≠2 → cert (p-100+100) (ord (p-100+100)) at h
    rw [hej] at h
    exact h hp h2
  omega
end SmallSieve


/- A uniform all-length budget for odd primes through 100 and the exact small-prime
budget of the registered target whenever its support is contained in this range. -/
namespace SmallSieve
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1100

def support (L : ℕ) : Finset ℕ :=
  (range (min (L.sqrt + 1) 101)).filter fun p => p.Prime ∧ p≠2

private def allPrimes : Finset ℕ := (range 101).filter fun p => p.Prime ∧ p≠2

private def ticket (L p : ℕ) := (L-1)/ord p+1
private def rounded (p : ℕ) := (100000+ord p-1)/ord p
private def budget (L : ℕ) := ∑ p ∈ support L, ticket L p

private theorem budget_mono {a b : ℕ} (hab : a≤b) : budget a ≤ budget b := by
  have hs : support a ⊆ support b := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h1).trans_le
      (min_le_min (by have := Nat.sqrt_le_sqrt hab; omega) (by rfl))),h2⟩
  unfold budget
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)).trans
    (sum_le_sum fun p _ => Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)

private theorem small_first : ∀ j : Fin 96, 8≤j.val → 5*budget j.val ≤ 2*j.val := by decide +kernel
private theorem blocks : ∀ j : Fin 10, 3≤j.val →
    5*budget (32*j.val+31) ≤ 2*(32*j.val) := by decide +kernel

private theorem short_budget (L : ℕ) (hL : 8≤L) (hmax : L<320) : 5*budget L ≤ 2*L := by
  by_cases hs : L<96
  · exact small_first ⟨L,hs⟩ hL
  have hb := blocks ⟨L/32,by omega⟩ (by dsimp; omega)
  change 5*budget (32*(L/32)+31) ≤ 2*(32*(L/32)) at hb
  have hm := budget_mono (show L≤32*(L/32)+31 by omega)
  omega

private theorem total_round : (∑ p ∈ allPrimes, rounded p)=31119 := by decide +kernel
private theorem total_count : allPrimes.card=24 := by decide +kernel
private theorem rounded_correct : ∀ p : Fin 101, p.val.Prime → (p.val≠2) →
    100000≤rounded p.val * ord p.val := by decide +kernel

private theorem long_budget (L : ℕ) (hL : 320≤L) : 5*budget L ≤ 2*L := by
  have hs : support L ⊆ allPrimes := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h1).trans_le (min_le_right ..)),h2⟩
  have hp (p : ℕ) (hp : p ∈ allPrimes) : 100000*ticket L p ≤ rounded p * L + 100000 := by
    obtain ⟨hbound,prime,odd⟩ := mem_filter.mp hp
    have h := rounded_correct ⟨p,mem_range.mp hbound⟩ prime odd
    have d := Nat.mul_div_le (L-1) (ord p)
    have u := Nat.mul_le_mul_right ((L-1)/ord p) h
    have v := Nat.mul_le_mul_left (rounded p) (show ord p*((L-1)/ord p)≤L by omega)
    unfold ticket
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (u.trans (by simpa [Nat.mul_assoc] using v)) _
  have hb : budget L ≤ ∑ p ∈ allPrimes, ticket L p :=
    sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  have sumBound := sum_le_sum hp
  rw [← mul_sum, sum_add_distrib, ← sum_mul, total_round, sum_const, total_count] at sumBound
  simp only [nsmul_eq_mul] at sumBound
  omega

theorem capped_budget (L : ℕ) (hL : 8≤L) :
    5*(∑ p ∈ support L, ((L-1)/orderOf (2 : ZMod (p*p))+1)) ≤ 2*L := by
  have h := if hs : L<320 then short_budget L hL hs else long_budget L (by omega)
  have he : (∑ p ∈ support L, ((L-1)/orderOf (2 : ZMod (p*p))+1)) = budget L := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨h1,pr,od⟩ := mem_filter.mp hp
    have hb := (mem_range.mp h1).trans_le (min_le_right ..)
    rw [order_exact p pr od (by omega)]
    rfl
  rwa [he]

theorem initial_range (L : ℕ) (hL : 8≤L) (hm : L<101^2) :
    5*(∑ p ∈ (range (L.sqrt+1)).filter (fun p => p.Prime ∧ p≠2),
      ((L-1)/orderOf (2 : ZMod (p*p))+1)) ≤ 2*L := by
  have hs : L.sqrt<101 := Nat.sqrt_lt.mpr (by omega)
  simpa [support,min_eq_left (show L.sqrt+1≤101 by omega)] using capped_budget L hL

/-- The small-length conclusion is the registered parent's actual sum, including its
private support definition by definitional equality. -/
theorem parent_iff_remaining : OMA.R_Erdos11_erdos_11_R1_H1_R2.H1 ↔
    ∀ L : ℕ, 101^2 ≤ L →
      5*(∑ p ∈ (range (L.sqrt+1)).filter (fun p => p.Prime ∧ p≠2),
        ((L-1)/orderOf (2 : ZMod (p*p))+1)) ≤ 2*L := by
  constructor
  · intro h L hL
    exact h L (by omega)
  · intro h L hL
    by_cases hs : L < 101^2
    · exact initial_range L hL hs
    · exact h L (by omega)

end SmallSieve
