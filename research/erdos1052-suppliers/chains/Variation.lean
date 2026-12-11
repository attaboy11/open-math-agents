import Mathlib

/-!
# Dyadic variation of products of scaled prime chains

Erdős 1052, H3 of AaronChapman's reduction #219757. Independent follow-up
to the earlier divisor-cost work. The prime-chain setup is from that work.
This file treats the obstruction after a finite number of infinite chains
remain. It makes no primality assumption and does not prove H3.

The norm used here is absolute size plus the sum of nearest-integer
distances at the first T binary shifts. It does not increase upon
halving. A rational with an uncancelled factor of three in the denominator
costs at least T divided by its denominator. One chain multiplies the
cost by at most the starting value plus one plus its shift count.
-/
noncomputable section
namespace BinaryChains
open Finset Filter Topology

def gap (x : ℝ) : ℝ := |x - round x|

def variation (T : ℕ) (x : ℝ) : ℝ :=
  |x| + ∑ k ∈ range T, gap (2^k*x)

lemma gap_le (x : ℝ) : gap x ≤ |x| := by
  simpa [gap] using round_le x 0

lemma gap_sub (x y : ℝ) : gap (x-y) ≤ gap x + gap y := by
  apply (round_le (x-y) (round x - round y)).trans
  rw [Int.cast_sub,show x-y-((round x:ℝ)-round y) =
      (x-round x)-(y-round y) by ring]
  exact abs_sub _ _

lemma abs_le_variation (T : ℕ) (x : ℝ) : |x| ≤ variation T x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

lemma variation_nonneg (T : ℕ) (x : ℝ) : 0 ≤ variation T x :=
  (abs_nonneg x).trans (abs_le_variation _ _)

lemma variation_succ (T : ℕ) (x : ℝ) :
    variation (T+1) x = variation T x + gap (2^T*x) := by
  simp [variation,sum_range_succ,add_assoc]

lemma variation_sub (T : ℕ) (x y : ℝ) :
    variation T (x-y) ≤ variation T x + variation T y := by
  induction T with
  | zero => simpa [variation] using abs_sub x y
  | succ T ih =>
    rw [variation_succ, variation_succ T x, variation_succ T y, mul_sub]
    exact (add_le_add ih (gap_sub _ _)).trans_eq (by ring)

lemma variation_mul_nat (T : ℕ) (x : ℝ) (n : ℕ) :
    variation T (x*n) ≤ variation T x * n := by
  induction n with
  | zero => simp [variation, gap]
  | succ n ih =>
    have add : variation T (x*n+x) ≤ variation T (x*n) + variation T x := by
      clear ih
      induction T with
      | zero => simpa [variation] using abs_add_le (x*n) x
      | succ T h =>
        have hgap (a b : ℝ) : gap (a+b) ≤ gap a + gap b := by
          apply (round_le (a+b) (round a+round b)).trans
          rw [Int.cast_add, show a+b-((round a:ℝ)+round b) =
            (a-round a)+(b-round b) by ring]
          exact abs_add_le _ _
        rw [variation_succ, variation_succ T (x*n), variation_succ T x,mul_add]
        exact (add_le_add h (hgap _ _)).trans_eq (by ring)
    rw [Nat.cast_succ,mul_add,mul_one,mul_add,mul_one]
    exact add.trans (add_le_add_left ih _)

lemma variation_half (T : ℕ) (x : ℝ) : variation T (x/2) ≤ variation T x := by
  cases T with
  | zero =>
    simp only [variation,range_zero,sum_empty,add_zero,abs_div]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg x]
  | succ T =>
    have eq : variation (T+1) (x/2) = |x/2| + gap (x/2) +
        ∑ k ∈ range T, gap (2^k*x) := by
      have s (k : ℕ) : (2:ℝ)^(k+1)*(x/2)=2^k*x := by ring
      rw [variation,sum_range_succ']
      simp_rw [s,pow_zero,one_mul]
      ring
    have sz : |x/2| + gap (x/2) ≤ |x| := by
      apply (add_le_add (le_refl _) (gap_le _)).trans
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    rw [eq,variation_succ]
    exact le_trans (add_le_add sz (le_refl _))
      (show variation T x ≤ _ from le_add_of_nonneg_right (abs_nonneg _))

lemma variation_div_pow (T : ℕ) (x : ℝ) (n : ℕ) :
    variation T (x/2^n) ≤ variation T x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← div_div]
    exact (variation_half _ _).trans ih

lemma variation_le (T : ℕ) (x : ℝ) : variation T x ≤ 2^T*|x| := by
  induction T with
  | zero => simp [variation]
  | succ T ih =>
    rw [variation_succ]
    apply (add_le_add ih (gap_le _)).trans
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ)<2^T)]
    exact le_of_eq (by ring)

lemma variation_one (T : ℕ) : variation T 1 = 1 := by
  induction T with
  | zero => simp [variation]
  | succ T ih =>
    rw [variation_succ,ih,mul_one,gap]
    have r : round ((2:ℝ)^T) = (2:ℤ)^T := by
      simpa using round_intCast (α:=ℝ) ((2:ℤ)^T)
    simp [r]

lemma gap_den {D K : ℕ} {x : ℝ} (h : x * D = 2^K) (d : 3 ∣ D) :
    1 ≤ gap x * D := by
  have ne : (2:ℤ)^K - round x * (D:ℤ) ≠ 0 := by
    intro eq
    have div : (3:ℤ) ∣ (2:ℤ)^K := by
      rw [sub_eq_zero.mp eq]
      exact dvd_mul_of_dvd_right (by exact_mod_cast d) _
    have dn : 3 ∣ (2:ℕ)^K := by exact_mod_cast div
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dn)
  have aux := Int.one_le_abs ne
  have hp : 1 ≤ |(2:ℝ)^K - (round x:ℝ) * D| := by exact_mod_cast aux
  rw [← h, ← sub_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ D from Nat.cast_nonneg D)] at hp
  exact hp

lemma variation_den (T : ℕ) {D K : ℕ} {x : ℝ} (h : x * D = 2^K) (d : 3 ∣ D) :
    (T:ℝ) ≤ variation T x * D := by
  induction T with
  | zero => exact_mod_cast (show (0:ℝ) ≤ _ from mul_nonneg (variation_nonneg 0 x) (Nat.cast_nonneg D))
  | succ T ih =>
    have eq : 2^T*x*D = 2^(T+K) := by rw [mul_assoc,h,pow_add]
    rw [variation_succ,add_mul,Nat.cast_succ]
    exact add_le_add ih (gap_den eq d)

end BinaryChains
end

noncomputable section
namespace BinaryChains
open Finset Filter Topology

/-- A scaled chain with starting index zero and arbitrary positive step costs. -/
structure Chain where
  p : ℕ → ℕ
  t : ℕ → ℕ
  K : ℕ → ℕ
  x : ℝ
  zero : K 0 = 0
  cost : ∀ n, 0 < t n
  step : ∀ n, p (n+1)+1 = 2^(t n)*p n
  index : ∀ n, K (n+1) = K n + t n
  limit : Tendsto (fun n => (p n : ℝ)/2^K n) atTop (𝓝 x)

namespace Chain
variable (C : Chain)

lemma inc : StrictMono C.K := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [C.index]
  exact Nat.lt_add_of_pos_right (C.cost n)

lemma first_above (T : ℕ) : ∃ n, T < C.K (n+1) :=
  ⟨T, lt_of_lt_of_le (Nat.lt_succ_self _) (C.inc.id_le (T+1))⟩

/-- The number of positive cumulative shifts ≤ T. -/
def count (T : ℕ) : ℕ := Nat.find (C.first_above T)

lemma count_spec (T : ℕ) : T < C.K (C.count T+1) :=
  Nat.find_spec (C.first_above T)

lemma le_count_iff (T n : ℕ) : n ≤ C.count T ↔ C.K n ≤ T := by
  constructor
  · cases n with
    | zero => intro; simp [C.zero]
    | succ n =>
      intro h
      exact le_of_not_gt (Nat.find_min (C.first_above T) (by exact h : n < C.count T))
  · intro h
    by_contra! hn
    exact (C.count_spec T).not_ge ((C.inc.monotone hn).trans h)

lemma step_real (n : ℕ) : (C.p (n+1) : ℝ) + 1 = 2^C.t n*C.p n := by
  exact_mod_cast C.step n

lemma drop (n : ℕ) :
    (C.p (n+1):ℝ)/2^C.K (n+1) =
    (C.p n:ℝ)/2^C.K n - 1/2^C.K (n+1) := by
  rw [C.index,pow_add]
  field_simp
  linarith only [C.step_real n]

/-- The interval proof follows the normalization used for the one-chain theorem. -/
lemma window (n : ℕ) :
    ((C.p n:ℝ)-1)/2^C.K n ≤ C.x ∧ C.x ≤ (C.p n:ℝ)/2^C.K n := by
  have anti : Antitone (fun i => (C.p i:ℝ)/2^C.K i) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [C.drop]
    exact sub_le_self _ (by positivity)
  have mono : Monotone (fun i => ((C.p i:ℝ)-1)/2^C.K i) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [C.index,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (2:ℝ) ≤ 2^C.t i := by
      exact_mod_cast (show 2 ≤ 2^C.t i from Nat.pow_le_pow_right
        (by decide : 0<2) (show 1 ≤ C.t i from C.cost i))
    have hh := mul_le_mul_of_nonneg_right
      (show ((C.p i:ℝ)-1)*2^C.t i ≤ (C.p (i+1):ℝ)-1 by linarith [C.step_real i])
      (by positivity : (0:ℝ) ≤ 2^C.K i)
    linarith only [hh]
  constructor
  · apply ge_of_tendsto C.limit
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (mono hm).trans (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
  · apply le_of_tendsto C.limit
    filter_upwards [eventually_ge_atTop n] with m hm
    exact anti hm

lemma prefix_cost (T : ℕ) (y : ℝ) (n : ℕ) :
    variation T (y*((C.p n:ℝ)/2^C.K n)) ≤
      variation T y * ((C.p 0:ℝ)+n) := by
  induction n with
  | zero => simpa [C.zero] using variation_mul_nat T y (C.p 0)
  | succ n ih =>
    rw [C.drop,mul_sub,mul_one_div]
    apply (variation_sub T _ _).trans
    apply (add_le_add ih (variation_div_pow T y _)).trans
    push_cast
    exact le_of_eq (by ring)

lemma error (T : ℕ) :
    |(C.p (C.count T):ℝ)/2^C.K (C.count T) - C.x| ≤ 1/2^T := by
  let n := C.count T
  rw [abs_of_nonneg (sub_nonneg.mpr (C.window _).2)]
  have a := (C.window (n+1)).1
  rw [sub_div, C.drop] at a
  have b : (2:ℝ)^(T+1) ≤ 2^C.K (n+1) :=
    pow_le_pow_right₀ (by norm_num) (C.count_spec T)
  have c := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) b
  rw [pow_succ] at c
  have eq : (2:ℝ)/(2^T * 2) = 1/2^T := by field_simp
  rw [eq,show (2:ℝ) = 1+1 by norm_num,add_div] at c
  norm_num at c
  simp only [one_div] at a ⊢
  dsimp [n] at a c
  linarith only [a,c]

theorem cost_mul (T : ℕ) (y : ℝ) :
    variation T (y*C.x) ≤ variation T y * ((C.p 0:ℝ)+C.count T+1) := by
  let z := (C.p (C.count T):ℝ)/2^C.K (C.count T)
  have e : variation T (y*(z-C.x)) ≤ variation T y := by
    apply (variation_le T _).trans
    rw [abs_mul]
    have bd : |y| * |z-C.x| ≤ |y| * (1/2^T) :=
      mul_le_mul_of_nonneg_left (C.error T) (abs_nonneg _)
    apply (mul_le_mul_of_nonneg_left bd (by positivity : (0:ℝ) ≤ 2^T)).trans
    rw [show (2:ℝ)^T * (|y| * (1/2^T)) = |y| by field_simp]
    exact abs_le_variation T y
  rw [show y*C.x = y*z - y*(z-C.x) by ring]
  apply (variation_sub T _ _).trans
  apply (add_le_add (C.prefix_cost T y (C.count T)) e).trans
  exact le_of_eq (by ring)
end Chain
end BinaryChains
end
noncomputable section
namespace BinaryChains
open Finset

variable {ι : Type*} (s : Finset ι) (C : ι → Chain)

theorem cost_product (T : ℕ) :
    variation T (∏ i ∈ s, (C i).x) ≤
      ∏ i ∈ s, (((C i).p 0:ℝ)+(C i).count T+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [variation_one]
  | @insert i s mem ih =>
    rw [prod_insert mem,prod_insert mem,mul_comm (C i).x,mul_comm (((C i).p 0:ℝ)+_+1)]
    exact ((C i).cost_mul T _).trans (mul_le_mul_of_nonneg_right ih (by positivity))

/-- A nonasymptotic product-of-counts bound for any finite family. -/
theorem product_lower (T : ℕ) {D K : ℕ}
    (h : (∏ i ∈ s, (C i).x) * (D:ℝ) = 2^K) (d : 3 ∣ D) :
    T ≤ D * ∏ i ∈ s, ((C i).p 0 + (C i).count T + 1) := by
  have l := (variation_den T h d).trans
    (mul_le_mul_of_nonneg_right (cost_product s C T) (Nat.cast_nonneg D))
  rw [mul_comm _ (D:ℝ)] at l
  exact_mod_cast l

/-- For every n at least n cumulative shifts have occurred, counting
ties, by a cutoff polynomial of degree at most the number of chains. -/
theorem merged_polynomial (n : ℕ) {D K : ℕ}
    (h : (∏ i ∈ s, (C i).x) * (D:ℝ) = 2^K) (d : 3 ∣ D) :
    n ≤ ∑ i ∈ s, (C i).count (D * (s.sup (fun l => (C l).p 0) + n)^s.card + 1) := by
  let P := s.sup (fun l => (C l).p 0)
  let T := D * (P+n)^s.card+1
  change n ≤ ∑ i ∈ s, (C i).count T
  by_contra! l
  have bd : ∏ i ∈ s, ((C i).p 0+(C i).count T+1) ≤ (P+n)^s.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have root : (C i).p 0 ≤ P := le_sup (f:=fun j => (C j).p 0) hi
    have c : (C i).count T ≤ ∑ j ∈ s, (C j).count T :=
      single_le_sum (f:=fun j => (C j).count T) (fun _ _ => Nat.zero_le _) hi
    omega
  exact (Nat.not_succ_le_self _) ((product_lower s C T h d).trans (Nat.mul_le_mul_left D bd))

/-- The two-chain consequence with no balance assumption. -/
theorem pair_lower (A B : Chain) (T : ℕ) {D K : ℕ}
    (h : A.x * B.x * D = 2^K) (d : 3 ∣ D) :
    T ≤ D * ((A.p 0 + A.count T + 1) * (B.p 0 + B.count T + 1)) := by
  have b := B.cost_mul T A.x
  have a := A.cost_mul T 1
  rw [variation_one,one_mul,one_mul] at a
  have c := b.trans (mul_le_mul_of_nonneg_right a (by positivity))
  have l := (variation_den T h d).trans (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg D))
  rw [mul_comm _ (D:ℝ)] at l
  exact_mod_cast l

#print axioms product_lower
#print axioms merged_polynomial
#print axioms pair_lower
end BinaryChains
end
