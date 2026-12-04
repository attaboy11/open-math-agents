import Rows

/-! Finite head-range corollary. The even-tail and bounded-cone argument is due to @parton69. -/
namespace GilbreathRange
open GilbreathRows GilbreathPrimes OMA.S_oeis_a358692

private theorem seed_odd {j : ℕ} (hj : 0 < j) : Odd (s j) := by
  have hi : 0 < 2*j-1 := by omega
  have hp := Nat.prime_nth_prime (2*j-1)
  have hne : Nat.nth Nat.Prime (2*j-1) ≠ 2 := by
    have hs : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (2*j-1) :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime) hi
    rw [Nat.nth_prime_zero_eq_two] at hs
    omega
  rw [s, if_neg hj.ne']
  exact_mod_cast hp.odd_of_ne_two hne

private theorem even_abs {a : ℤ} (h : Even a) : Even |a| := by
  by_cases hnonneg : 0 ≤ a
  · simpa only [abs_of_nonneg hnonneg] using h
  · simpa only [abs_of_neg (lt_of_not_ge hnonneg)] using h.neg

private theorem even_tail (r j : ℕ) : Even (g (r+1) (j+1)) := by
  induction r generalizing j with
  | zero =>
    change Even |s (j+1+1) - s (j+1)|
    exact even_abs ((seed_odd (j:=j+1+1) (by omega)).sub_odd (seed_odd (j:=j+1) (by omega)))
  | succ r ih =>
    change Even |g (r+1) (j+1+1) - g (r+1) (j+1)|
    exact even_abs ((ih (j+1)).sub (ih j))

private theorem nonnegative_row (r j : ℕ) : 0 ≤ g (r+1) j := by
  exact abs_nonneg _

private theorem bounded_tail_step {r j : ℕ} (hr : 0 < r)
    (h₁ : g r (j+1) ≤ 2) (h₂ : g r (j+1+1) ≤ 2) : g (r+1) (j+1) ≤ 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (t+1) (j+1) ≤ 2 at h₁
  change g (t+1) (j+1+1) ≤ 2 at h₂
  have h₃ := nonnegative_row t (j+1)
  have h₄ := nonnegative_row t (j+1+1)
  change |g (t+1) (j+1+1) - g (t+1) (j+1)| ≤ 2
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem bounded_head_step {r : ℕ} (hr : 0 < r)
    (h₁ : g r 0 = 1) (h₂ : g r 1 ≤ 2) : g (r+1) 0 = 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (t+1) 1 ≤ 2 at h₂
  have h₃ := nonnegative_row t 1
  have h₄ : Even (g (t+1) 1) := even_tail t 0
  obtain ⟨z,hz⟩ := h₄
  change |g (t+1) 1 - g (t+1) 0| = 1
  have h : g (t+1) 1 = 0 ∨ g (t+1) 1 = 2 := by omega
  rcases h with h | h <;> rw [h,h₁] <;> decide

private theorem bounded_cone {r w : ℕ} (hr : 0 < r) (hfirst : g r 0 = 1)
    (hbound : ∀ j < w, g r (j+1) ≤ 2) : ∀ t ≤ w, g (r+t) 0 = 1 := by
  intro t
  induction t generalizing r w with
  | zero => intro _; simpa using hfirst
  | succ t ih =>
    intro ht
    have hhead := bounded_head_step hr hfirst (hbound 0 (by omega))
    have ht' : ∀ j < w-1, g (r+1) (j+1) ≤ 2 := by
      intro j hj
      exact bounded_tail_step hr (hbound j (by omega)) (hbound (j+1) (by omega))
    have res := ih (r:=r+1) (w:=w-1) (by omega) hhead ht' (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 t, Nat.succ_eq_add_one] using res


private def headSeed : List ℤ := 2 :: GilbreathRows.seeds 0 97

private theorem headSeed_spec (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i)
    (i : ℕ) (hi : i<98) : headSeed[i]? = some (g 0 i) := by
  cases i with
  | zero => simp [headSeed,g,s]
  | succ i =>
    have h := GilbreathRows.point_value nth (base:=0) (size:=0) (by decide) 0 i (by omega)
    simpa [headSeed, GilbreathRows.differences] using h

private def heads : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | k+1, xs => xs.headD 0 :: heads k (List.zipWith (fun a b => |b-a|) xs xs.tail)

private theorem heads_spec (r k : ℕ) (xs : List ℤ)
    (hx : ∀ i < k, xs[i]? = some (g r i)) (t : ℕ) (ht : t < k) :
    (heads k xs)[t]? = some (g (r+t) 0) := by
  induction k generalizing t r xs with
  | zero => omega
  | succ k ih =>
    cases t with
    | zero =>
      have h := hx 0 (by omega)
      cases xs with
      | nil => simp at h
      | cons a rest => simpa [heads] using h
    | succ t =>
      have hr (i : ℕ) (hi : i<k) :
          (List.zipWith (fun a b => |b-a|) xs xs.tail)[i]? = some (g (r+1) i) := by
        rw [List.getElem?_zipWith, List.getElem?_tail, hx i (by omega), hx (i+1) (by omega)]
        rfl
      simpa [heads,show r+(t+1) = r+1+t by omega] using ih (r+1) _ hr t (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem heads_checked :
    (List.range 98).all (fun i => i<3 || (heads 98 headSeed)[i]?.getD 0 == 1) = true := by
  decide +kernel

theorem finite_range (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i)
    (tail : OMA.R_oeis_a358692_R1_H3_R1.H1) (n : ℕ) (hn : 3 ≤ n) (hb : n ≤ 8192) :
    g n 0 = 1 := by
  have small (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 97) : g k 0 = 1 := by
    have h := List.all_eq_true.mp heads_checked k (List.mem_range.mpr (by omega))
    simpa [not_lt_of_ge hk, heads_spec 0 98 headSeed (headSeed_spec nth) k (by omega)] using h
  by_cases hs : n ≤ 97
  · exact small n hn hs
  have he := bounded_cone (r:=97) (w:=8192-97) (by decide) (small 97 (by decide) (by decide))
    tail (n-97) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 97 ≤ n)] at he

end GilbreathRange
