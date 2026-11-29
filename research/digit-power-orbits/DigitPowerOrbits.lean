import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Prod

/-!
This file reproduces the digit map from the statement of OEIS A226135, contributed
by Sudharsan Rajendiran in PR #79151. Giovanni Resta reported the descent and
exhaustive computation on May 28, 2013. The finite compression and exact evaluator
below provide an independent method of checking the remaining bounded calculation.
-/

namespace OMA.S_oeis_a226135

/-- `a^b + c^d + ...` for a digit list `[a, b, c, d, ...]`; a final unpaired digit is added as is. -/
def pw : List ℕ → ℕ
  | a :: b :: t => a ^ b + pw t
  | [a] => a
  | [] => 0

/-- The map `f(n)` applied to the decimal digits of `n`, most significant first. -/
def f (n : ℕ) : ℕ := pw (Nat.digits 10 n).reverse

end OMA.S_oeis_a226135

namespace OMA.S_oeis_a226135
theorem pow_sum_le : ∀ (ds : List ℕ), (∀ d ∈ ds, d < 10) → pw ds ≤ 387420489 * ds.length
  | [], _ => by simp [pw]
  | [d], h => by have := h d (by simp); simp [pw]; omega
  | a :: b :: rest, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hemp := pow_sum_le rest (fun d hd => h d (by simp [hd]))
    have hab : a ^ b ≤ 387420489 := calc
      a ^ b ≤ 9 ^ b := Nat.pow_le_pow_left (by omega) _
      _ ≤ 9 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by decide
    simp only [pw, List.length_cons]
    omega

theorem power_growth (k : ℕ) : 387420489 * (k + 11) < 10 ^ (k + 10) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 10 = (k + 10) + 1 by omega, Nat.pow_succ]
    omega

theorem decimal_descent {n : ℕ} (large : 10 ^ 10 ≤ n) : f n < n := by
  let L := (Nat.digits 10 n).length
  have hL : 10 < L := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 large
  obtain ⟨k, hk⟩ : ∃ k, L = k + 11 := ⟨L - 11, by omega⟩
  have hbound := pow_sum_le (Nat.digits 10 n).reverse (fun d hd =>
    Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
  rw [List.length_reverse] at hbound
  have hlo : 10 ^ (k + 10) ≤ n :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) n).1 (by change k + 10 < L; omega)
  change f n < n
  change f n ≤ 387420489 * L at hbound
  rw [hk] at hbound
  exact lt_of_le_of_lt hbound (lt_of_lt_of_le (power_growth k) hlo)

theorem from_finite_check (small : ∀ n < 10 ^ 10, ∃ k : ℕ, f^[k] n < 10) :
    ∀ n : ℕ, ∃ k : ℕ, f^[k] n < 10 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 10 ^ 10
    · exact small n hn
    obtain ⟨k, hk⟩ := ih (f n) (decimal_descent (Nat.le_of_not_gt hn))
    exact ⟨k + 1, (Function.iterate_succ_apply f k n).symm ▸ hk⟩
end OMA.S_oeis_a226135

namespace OMA.S_oeis_a226135

/-- All possible contributions of one pair of decimal digits or one final digit. -/
def digitPowers : Finset ℕ :=
  ((Finset.range 10 ×ˢ Finset.range 10).image (fun p : ℕ × ℕ => p.1 ^ p.2)) ∪ Finset.range 10

/-- A sum of at most k contributions. -/
def InEnvelope (k n : ℕ) : Prop :=
  ∃ terms : List ℕ, terms.length ≤ k ∧ (∀ v ∈ terms, v ∈ digitPowers) ∧ terms.sum = n

theorem pw_envelope : ∀ k (ds : List ℕ), ds.length ≤ 2 * k →
    (∀ d ∈ ds, d < 10) → InEnvelope k (pw ds)
  | _, [], _, _ => ⟨[], by simp, by simp, rfl⟩
  | k, [d], len, h => by
    have hd := h d (by simp)
    have hk : 1 ≤ k := by simp at len; omega
    refine ⟨[d], by simpa using hk, ?_, by simp [pw]⟩
    intro v hv
    have eq := List.mem_singleton.mp hv
    subst v
    exact Finset.mem_union_right _ (Finset.mem_range.mpr hd)
  | 0, a :: b :: ds, len, _ => by simp at len
  | k + 1, a :: b :: ds, len, h => by
    have htail : ds.length ≤ 2 * k := by simp at len; omega
    obtain ⟨ts, hlen, hmem, hval⟩ := pw_envelope k ds htail (fun d hd => h d (by simp [hd]))
    refine ⟨a ^ b :: ts, by simpa using hlen, ?_, by simp [pw, hval]⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨(a,b), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (h a (by simp)), Finset.mem_range.mpr (h b (by simp))⟩, rfl⟩
    · exact hmem v hv

theorem bounded_image {n : ℕ} (hn : n < 10 ^ 10) : InEnvelope 5 (f n) := by
  apply pw_envelope
  · rw [List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hn
  · intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)

theorem from_compressed_check
    (check : ∀ x : ℕ, InEnvelope 5 x → ∃ k : ℕ, f^[k] x < 10) :
    ∀ n : ℕ, ∃ k : ℕ, f^[k] n < 10 := by
  apply from_finite_check
  intro n hn
  obtain ⟨k, hk⟩ := check (f n) (bounded_image hn)
  exact ⟨k + 1, (Function.iterate_succ_apply f k n).symm ▸ hk⟩
end OMA.S_oeis_a226135

namespace OMA.S_oeis_a226135

theorem mem_power_bound {x : ℕ} (hx : x ∈ digitPowers) : x ≤ 387420489 := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    calc
      a ^ b ≤ 9 ^ b := Nat.pow_le_pow_left (by omega) _
      _ ≤ 9 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by decide
  · have := Finset.mem_range.mp h
    omega

theorem envelope_lt {x : ℕ} (hx : InEnvelope 5 x) : x < 10 ^ 10 := by
  obtain ⟨ts, hlen, hmem, rfl⟩ := hx
  have bounded (xs : List ℕ) (hm : ∀ a ∈ xs, a ∈ digitPowers) :
      xs.sum ≤ 387420489 * xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := mem_power_bound (hm a (by simp))
      have ht := ih (fun n hn => hm n (by simp [hn]))
      simp [List.sum_cons, Nat.mul_add]
      omega
  have := bounded ts hmem
  omega

theorem envelope_iterate (t : ℕ) {x : ℕ} (h : InEnvelope 5 x) : InEnvelope 5 (f^[t] x) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact bounded_image (envelope_lt ih)

theorem from_compressed_drop
    (check : ∀ x : ℕ, InEnvelope 5 x → 10 ≤ x → ∃ t : ℕ, f^[t] x < x) :
    ∀ n : ℕ, ∃ k : ℕ, f^[k] n < 10 := by
  apply from_compressed_check
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < 10
    · exact ⟨0, small⟩
    obtain ⟨t, ht⟩ := check n hn (by omega)
    obtain ⟨j, hj⟩ := ih _ ht (envelope_iterate t hn)
    exact ⟨j + t, (Function.iterate_add_apply f j t n).symm ▸ hj⟩

end OMA.S_oeis_a226135

namespace OMA.S_oeis_a226135

/-- Sum the powers of exactly k consecutive decimal digit pairs, from the right. -/
def tailPairs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => ((n % 100) / 10) ^ (n % 10) + tailPairs k (n / 100)

theorem pw_append_two : ∀ (ds : List ℕ) (a b : ℕ), ds.length % 2 = 0 →
    pw (ds ++ [a,b]) = pw ds + a ^ b
  | [], _, _, _ => by simp [pw]
  | [d], _, _, h => by simp at h
  | u :: v :: ds, a, b, h => by
    have he : ds.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    simp only [List.cons_append, pw]
    rw [pw_append_two ds a b he, Nat.add_assoc]

theorem pw_append_one : ∀ (ds : List ℕ) (a : ℕ), ds.length % 2 = 0 →
    pw (ds ++ [a]) = pw ds + a
  | [], _, _ => by simp [pw]
  | [d], _, h => by simp at h
  | u :: v :: ds, a, h => by
    have he : ds.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    simp only [List.cons_append, pw]
    rw [pw_append_one ds a he, Nat.add_assoc]

theorem tailPairs_ofDigits : ∀ k (ds : List ℕ), ds.length = 2*k →
    (∀ d ∈ ds, d < 10) → tailPairs k (Nat.ofDigits 10 ds) = pw ds.reverse
  | 0, [], _, _ => rfl
  | 0, _ :: _, len, _ => by simp at len
  | k+1, [], len, _ => by simp at len
  | k+1, [d], len, _ => by simp at len; omega
  | k+1, a :: b :: ds, len, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hds : ds.length = 2*k := by simp at len; omega
    have he : ds.reverse.length % 2 = 0 := by rw [List.length_reverse, hds]; omega
    have ev := tailPairs_ofDigits k ds hds (fun d hd => h d (by simp [hd]))
    let m := Nat.ofDigits 10 ds
    have decomp : Nat.ofDigits 10 (a :: b :: ds) = a + 10 * b + 100 * m := by
      simp [Nat.ofDigits, m, Nat.mul_add]; omega
    simp only [tailPairs, decomp, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [pw_append_two _ _ _ he]
    have ha' : (a + 10*b + 100*m)%10 = a := by omega
    have hb' : (a + 10*b + 100*m)%100 / 10 = b := by omega
    have hm : (a + 10*b + 100*m) /100 = m := by omega
    rw [ha', hb', hm, ev, Nat.add_comm]

theorem exact_even {n k : ℕ} (hl : (Nat.digits 10 n).length = 2*k) :
    tailPairs k n = f n := by
  have he := tailPairs_ofDigits k (Nat.digits 10 n) hl
    (fun d hd => Nat.digits_lt_base (by decide) hd)
  simpa [f, Nat.ofDigits_digits] using he

theorem exact_odd {n k : ℕ} (hl : (Nat.digits 10 n).length = 2*k+1) :
    tailPairs k (n/10) + n%10 = f n := by
  have hn : n ≠ 0 := by rintro rfl; simp at hl
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
  have len : (Nat.digits 10 (n/10)).length = 2*k := by rw [hd] at hl; simpa using hl
  rw [exact_even len, f, f, hd, List.reverse_cons, pw_append_one]
  rw [List.length_reverse,len]; omega

end OMA.S_oeis_a226135

namespace OMA.S_oeis_a226135
/-- Numerical implementation of f below the decimal descent cutoff. -/
def fast (n : ℕ) : ℕ :=
  if n < 10 then n
  else if n < 100 then tailPairs 1 n
  else if n < 1000 then tailPairs 1 (n/10) + n%10
  else if n < 10000 then tailPairs 2 n
  else if n < 100000 then tailPairs 2 (n/10) + n%10
  else if n < 1000000 then tailPairs 3 n
  else if n < 10000000 then tailPairs 3 (n/10) + n%10
  else if n < 100000000 then tailPairs 4 n
  else if n < 1000000000 then tailPairs 4 (n/10) + n%10
  else tailPairs 5 n

theorem decimal_len {n d : ℕ} (lo : 10^d ≤ n) (hi : n < 10^(d+1)) :
    (Nat.digits 10 n).length = d+1 := by
  have h₁ := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 lo
  have h₂ := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hi
  omega

theorem fast_eq {n : ℕ} (hn : n < 10^10) : fast n = f n := by
  unfold fast
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  · by_cases hz : n = 0
    · subst n; rfl
    have hl := decimal_len (n:=n) (d:=0) (by omega) (by omega)
    have e := exact_odd (k:=0) hl
    simpa [tailPairs, Nat.mod_eq_of_lt h₁] using e
  · apply exact_even
    apply decimal_len (d := 1) <;> omega
  · apply exact_odd
    apply decimal_len (d := 2) <;> omega
  · apply exact_even
    apply decimal_len (d := 3) <;> omega
  · apply exact_odd
    apply decimal_len (d := 4) <;> omega
  · apply exact_even
    apply decimal_len (d := 5) <;> omega
  · apply exact_odd
    apply decimal_len (d := 6) <;> omega
  · apply exact_even
    apply decimal_len (d := 7) <;> omega
  · apply exact_odd
    apply decimal_len (d := 8) <;> omega
  · apply exact_even
    apply decimal_len (d := 9) <;> omega

end OMA.S_oeis_a226135

namespace OMA.S_oeis_a226135

private theorem three_levels :
    ∀ a ∈ digitPowers, a = 387420489 ∨ a = 134217728 ∨ a ≤ 43046721 := by
  decide +kernel

private theorem three_nines_image :
    ∀ a ∈ digitPowers, f (1162261468 + a) ≤ 134217738 := by
  decide +kernel

/-- A ten-digit input below two billion begins with 1. If its four remaining
digit powers bring its image to at least one billion, the next iterate drops
to at most 134217738. This bound is attained. -/
theorem high_band_image {a b c d : ℕ}
    (ha : a ∈ digitPowers) (hb : b ∈ digitPowers)
    (hc : c ∈ digitPowers) (hd : d ∈ digitPowers)
    (h : 1000000000 ≤ 1 + a + b + c + d) :
    f (1 + a + b + c + d) ≤ 134217738 := by
  have hcases :
      1+a+b+c+d = 1162261468+a ∨ 1+a+b+c+d = 1162261468+b ∨
      1+a+b+c+d = 1162261468+c ∨ 1+a+b+c+d = 1162261468+d ∨
      1+a+b+c+d = 1043276435 := by
    have := three_levels _ ha
    have := three_levels _ hb
    have := three_levels _ hc
    have := three_levels _ hd
    omega
  rcases hcases with h | h | h | h | h
  · rw [h]
    exact three_nines_image _ ha
  · rw [h]
    exact three_nines_image _ hb
  · rw [h]
    exact three_nines_image _ hc
  · rw [h]
    exact three_nines_image _ hd
  · rw [h]
    decide +kernel


private def pairWeight (x : ℕ) : ℕ := ((x % 100) / 10) ^ (x % 10)

private theorem pairWeight_mem (x : ℕ) : pairWeight x ∈ digitPowers := by
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  refine ⟨((x % 100) / 10, x % 10), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩ <;>
    apply Finset.mem_range.mpr <;> omega

theorem ten_digit_drop (n : ℕ) (lo : 1000000000 ≤ n) (hi : n < 2000000000) :
    f n < 1000000000 ∨ f (f n) ≤ 134217738 := by
  have hlo := (Nat.lt_digits_length_iff (by decide : 1 < 10) n (k := 9)).2 lo
  have hhi := (Nat.digits_length_le_iff (by decide : 1 < 10) n (k := 10)).2 (show n < 10^10 by omega)
  have hlen : (Nat.digits 10 n).length = 2 * 5 := by omega
  let b := n / 100
  let c := b / 100
  let d := c / 100
  let e := d / 100
  have he : (e % 100) / 10 = 1 := by dsimp [e, d, c, b]; omega
  have hrepr : f n = 1 + pairWeight n + pairWeight b + pairWeight c + pairWeight d := by
    rw [← exact_even hlen]
    change pairWeight n + (pairWeight b + (pairWeight c + (pairWeight d + (pairWeight e + 0)))) = _
    have ht : pairWeight e = 1 := by simp [pairWeight, he]
    omega
  by_cases h : f n < 1000000000
  · exact Or.inl h
  · right
    rw [hrepr] at h ⊢
    exact high_band_image (pairWeight_mem _) (pairWeight_mem _) (pairWeight_mem _) (pairWeight_mem _) (by omega)

end OMA.S_oeis_a226135
