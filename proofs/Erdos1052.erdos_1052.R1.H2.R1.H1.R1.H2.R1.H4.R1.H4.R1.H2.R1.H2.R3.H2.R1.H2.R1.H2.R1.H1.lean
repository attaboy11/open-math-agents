import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-!
The frontier checker, its soundness proof and the z=23 initial state are adapted
from the merged negative-16927 sibling proof by ChristFollower873461 (commit
c557413af3e144c7f79826cc5eb1cada346dd95e), building on the z=17 proof by
cristian-frunze and z=13 proof by aroth01. The terminal-set stopping rule
adapts the method of Kay0k1 for the z=41 and z=53 branches.
The six evaluations certify the thirteen terminal sets specified in PR 80607.
-/

namespace OMA.Erdos1052.ThirteenFrontiers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` is a parameter.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- The number of `j ≥ 1` with `z ^ j ≤ N`: the fibers `2 ^ k * z ^ j - 1` that are bounded one by one. -/
def jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA z (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`, `K' = 1 + z ^ e`,
`32 ≤ e`, `m = 2 mod 4`). -/
structure Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 5 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h5, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 5 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 5 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands z X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C.hz5
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc5 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ subProdsLe (N / z ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
theorem zfib {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := zfib hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

theorem final_ineq {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ 32 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ 32 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C.hz5
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc5 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf z N * ((z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3)) := by
    refine zfib hz4 hN5 (jOf z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.hz hz2 (C.hP q hqP).1 (C.hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.hz Nat.prime_two).mp (C.hz.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf z N) := by
    have h1 : 3 < z ^ (1 + jOf z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hz4 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
              ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search, run by the kernel.

def search (z : ℕ) (stop : List ℕ → List ℕ → ℕ → Bool) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA z O S Pi N || stop X Y N ||
      match firstLive X Y (l.length + 1) l with
      | none => search z stop f X Y (2 * N - 1) O S Pi (candsA z O (2 * N - 1))
      | some (y, r) =>
        search z stop f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA z (opensCons y X O) y) &&
          search z stop f X (y :: Y) N O S Pi r

theorem sound {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (stop : List ℕ → List ℕ → ℕ → Bool)
    (hh : ∀ X Y N, stop X Y N = true → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search z stop f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact hh X Y N h hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C stop hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA z (opensCons y X (opens X)) y = cands z (y :: X) y := by
            unfold cands
            rw [opens_cons]
          exact sound C stop hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C stop hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (stop : List ℕ → List ℕ → ℕ → Bool)
    (hh : ∀ X Y N, stop X Y N = true → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search z stop f X Y N (opens X) (succProd X) X.prod (cands z X N) = true) : St P X Y N → False :=
  sound C stop hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

def forbidden : List (List ℕ) := [[7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 1685503], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 3113647], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 4315903], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287, 775513], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4826071], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4845823], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 12058531], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367, 4315903], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 524287], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 775513], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 1048447], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524221], [7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524287]]

def cut (required X Y : List ℕ) (_ : ℕ) : Bool :=
  required.any (fun p => memB p Y) || forbidden.any (fun row => row.all (fun p => memB p X))

theorem cut_sound {P : Finset ℕ} {required : List ℕ}
    (present : ∀ p ∈ required, p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    ∀ X Y N, cut required X Y N = true → St P X Y N → False := by
  intro X Y N hit state
  rw [cut, Bool.or_eq_true] at hit
  rcases hit with hit | hit
  · obtain ⟨p,hp,hy⟩ := List.any_eq_true.mp hit
    exact state.2.2.1 p ((memB_iff p Y).mp hy) (present p hp)
  · obtain ⟨row,hrow,hall⟩ := List.any_eq_true.mp hit
    apply absent row hrow
    intro p hp
    exact state.1 p ((memB_iff p X).mp (List.all_eq_true.mp hall p hp))

def stageCut (required : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Bool :=
  cut required X Y N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N)

theorem stage_sound {P : Finset ℕ} {required : List ℕ} {holes : List (List ℕ × List ℕ × ℕ)}
    (present : ∀ p ∈ required, p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P)
    (children : ∀ t ∈ holes, St P t.1 t.2.1 t.2.2 → False) :
    ∀ X Y N, stageCut required holes X Y N = true → St P X Y N → False := by
  intro X Y N hit state
  rw [stageCut, Bool.or_eq_true] at hit
  rcases hit with hit | hit
  · exact cut_sound present absent X Y N hit state
  · obtain ⟨⟨x,y,n⟩,mem,eq⟩ := List.any_eq_true.mp hit
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact children _ mem state

set_option maxHeartbeats 0 in
theorem cg0_0 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_0 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_1 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17903473 (opens [8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17903473) = true := by decide +kernel

theorem dg0_1 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17903473 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_2 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_2 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_2
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_3 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12458941 (opens [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12458941) = true := by decide +kernel

theorem dg0_3 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12458941 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_3
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_4 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_4 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_4
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_5 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 9652141 (opens [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 9652141) = true := by decide +kernel

theorem dg0_5 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 9652141 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_5
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_6 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([25745371,8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([8951737,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17903473),([17328127,6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,8951737,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12458941)]) 85 [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 6229471 (opens [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 6229471) = true := by decide +kernel

theorem dg0_6 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 6229471 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_6
  exact List.forall_mem_cons.mpr ⟨dg0_0 C present absent, List.forall_mem_cons.mpr ⟨dg0_1 C present absent, List.forall_mem_cons.mpr ⟨dg0_2 C present absent, List.forall_mem_cons.mpr ⟨dg0_3 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_7 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([17328127,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,8951737,6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],9652141)]) 85 [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 4826071 (opens [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 4826071) = true := by decide +kernel

theorem dg0_7 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 4826071 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_7
  exact List.forall_mem_cons.mpr ⟨dg0_4 C present absent, List.forall_mem_cons.mpr ⟨dg0_5 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_8 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 49835767 (opens [49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 49835767) = true := by decide +kernel

theorem dg0_8 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 49835767 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_8
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_9 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [49835767,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 (opens [38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg0_9 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [49835767,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_9
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_10 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 49835767 (opens [49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 49835767) = true := by decide +kernel

theorem dg0_10 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 49835767 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_10
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_11 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [49835767,33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 (opens [38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg0_11 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [49835767,33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_11
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_12 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([49835767,38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],49835767),([38766583,33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[49835767,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],38766583)]) 85 [33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_12 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_12
  exact List.forall_mem_cons.mpr ⟨dg0_8 C present absent, List.forall_mem_cons.mpr ⟨dg0_9 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_13 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([49835767,38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],49835767),([38766583,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[49835767,33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],38766583)]) 85 [25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_13 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_13
  exact List.forall_mem_cons.mpr ⟨dg0_10 C present absent, List.forall_mem_cons.mpr ⟨dg0_11 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_14 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_14 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_14
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_15 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 (opens [12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24816445) = true := by decide +kernel

theorem dg0_15 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_15
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_16 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 (opens [38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg0_16 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_16
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_17 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_17 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_17
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_18 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 (opens [38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg0_18 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_18
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_19 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,33548287,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_19 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,33548287,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_19
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_20 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 (opens [38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg0_20 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_20
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_21 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,33548287,25745371,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 35806945 (opens [8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 35806945) = true := by decide +kernel

theorem dg0_21 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,33548287,25745371,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 35806945 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_21
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_22 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_22 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_22
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_23 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_23 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_23
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_24 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_24 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_24
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_25 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,17328127,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 (opens [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24816445) = true := by decide +kernel

theorem dg0_25 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,17328127,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_25
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_26 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 (opens [38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg0_26 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_26
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_27 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,33548287,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_27 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,33548287,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_27
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_28 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_28 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_28
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_29 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_29 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_29
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_30 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_30 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_30
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_31 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_31 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_31
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_32 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_32 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_32
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_33 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917881 (opens [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24917881) = true := by decide +kernel

theorem dg0_33 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917881 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_33
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_34 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([33548287,25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,17328127,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([25745371,12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,17328127,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24816445)]) 85 [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg0_34 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_34
  exact List.forall_mem_cons.mpr ⟨dg0_22 C present absent, List.forall_mem_cons.mpr ⟨dg0_23 C present absent, List.forall_mem_cons.mpr ⟨dg0_24 C present absent, List.forall_mem_cons.mpr ⟨dg0_25 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_35 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([38766583,25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],38766583),([25745371,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[38766583,33548287,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([33548287,17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([17328127,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,25745371,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([33548287,25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([33548287,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,25745371,17328127,12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24917881)]) 85 [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 6229471 (opens [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 6229471) = true := by decide +kernel

theorem dg0_35 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 6229471 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_35
  exact List.forall_mem_cons.mpr ⟨dg0_26 C present absent, List.forall_mem_cons.mpr ⟨dg0_27 C present absent, List.forall_mem_cons.mpr ⟨dg0_28 C present absent, List.forall_mem_cons.mpr ⟨dg0_29 C present absent, List.forall_mem_cons.mpr ⟨dg0_30 C present absent, List.forall_mem_cons.mpr ⟨dg0_31 C present absent, List.forall_mem_cons.mpr ⟨dg0_32 C present absent, List.forall_mem_cons.mpr ⟨dg0_33 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_36 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_36 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_36
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_37 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 (opens [12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24816445) = true := by decide +kernel

theorem dg0_37 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_37
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_38 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_38 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_38
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_39 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917887 (opens [24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24917887) = true := by decide +kernel

theorem dg0_39 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917887 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_39
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_40 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_40 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_40
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_41 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_41 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_41
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_42 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_42 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_42
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_43 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17903473 (opens [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17903473) = true := by decide +kernel

theorem dg0_43 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17903473 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_43
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_44 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_44 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_44
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_45 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_45 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_45
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_46 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_46 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_46
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_47 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 (opens [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24816445) = true := by decide +kernel

theorem dg0_47 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24816445 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_47
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_48 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([25745371,17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[24917887,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,24917887,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127)]) 85 [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_48 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_48
  exact List.forall_mem_cons.mpr ⟨dg0_44 C present absent, List.forall_mem_cons.mpr ⟨dg0_45 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_49 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([25745371,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[24917887,17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,24917887,17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24816445)]) 85 [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg0_49 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_49
  exact List.forall_mem_cons.mpr ⟨dg0_46 C present absent, List.forall_mem_cons.mpr ⟨dg0_47 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_50 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_50 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_50
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_51 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917887 (opens [24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24917887) = true := by decide +kernel

theorem dg0_51 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917887 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_51
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_52 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_52 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_52
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_53 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_53 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_53
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_54 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_54 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_54
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_55 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_55 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,25745371,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_55
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_56 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_56 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_56
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_57 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917887 (opens [24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 24917887) = true := by decide +kernel

theorem dg0_57 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 24917887 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_57
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_58 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg0_58 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [24917887,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_58
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_59 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,24917887,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_59 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,24917887,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_59
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_60 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([25745371,12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[24917887,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([12408223,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,24917887,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24816445),([25745371,24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([24917887,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24917887),([33548287,25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([33548287,8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,25745371,24917887,12408223,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17903473)]) 85 [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 8951737 (opens [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 8951737) = true := by decide +kernel

theorem dg0_60 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 8951737 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_60
  exact List.forall_mem_cons.mpr ⟨dg0_36 C present absent, List.forall_mem_cons.mpr ⟨dg0_37 C present absent, List.forall_mem_cons.mpr ⟨dg0_38 C present absent, List.forall_mem_cons.mpr ⟨dg0_39 C present absent, List.forall_mem_cons.mpr ⟨dg0_40 C present absent, List.forall_mem_cons.mpr ⟨dg0_41 C present absent, List.forall_mem_cons.mpr ⟨dg0_42 C present absent, List.forall_mem_cons.mpr ⟨dg0_43 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_61 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([17328127,12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([12408223,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12408223),([25745371,24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([24917887,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24917887),([33548287,25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([33548287,17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([17328127,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,25745371,24917887,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([25745371,24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([24917887,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24917887),([33548287,25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[24917887,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,24917887,17328127,12408223,8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371)]) 85 [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 4845823 (opens [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 4845823) = true := by decide +kernel

theorem dg0_61 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 4845823 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_61
  exact List.forall_mem_cons.mpr ⟨dg0_48 C present absent, List.forall_mem_cons.mpr ⟨dg0_49 C present absent, List.forall_mem_cons.mpr ⟨dg0_50 C present absent, List.forall_mem_cons.mpr ⟨dg0_51 C present absent, List.forall_mem_cons.mpr ⟨dg0_52 C present absent, List.forall_mem_cons.mpr ⟨dg0_53 C present absent, List.forall_mem_cons.mpr ⟨dg0_54 C present absent, List.forall_mem_cons.mpr ⟨dg0_55 C present absent, List.forall_mem_cons.mpr ⟨dg0_56 C present absent, List.forall_mem_cons.mpr ⟨dg0_57 C present absent, List.forall_mem_cons.mpr ⟨dg0_58 C present absent, List.forall_mem_cons.mpr ⟨dg0_59 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_62 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg0_62 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_62
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_63 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17903473 (opens [8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17903473) = true := by decide +kernel

theorem dg0_63 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17903473 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_63
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_64 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_64 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_64
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_65 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg0_65 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_65
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_66 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 (opens [17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 17328127) = true := by decide +kernel

theorem dg0_66 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 17328127 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_66
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_67 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,12408223,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12458941 (opens [6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12458941) = true := by decide +kernel

theorem dg0_67 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [17328127,12408223,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12458941 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_67
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_68 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg0_68 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_68
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_69 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 8951737 (opens [8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 8951737) = true := by decide +kernel

theorem dg0_69 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 8951737 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_69
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_70 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg0_70 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [8951737,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_70
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_71 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] []) 85 [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 6229441 (opens [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 6229441) = true := by decide +kernel

theorem dg0_71 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,8951737,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 6229441 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_71
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg0_72 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([33548287,25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([33548287,12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([12408223,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,25745371,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],24816445),([38766583,33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],38766583),([33548287,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[38766583,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],33548287),([38766583,25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],38766583),([25745371,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[38766583,33548287,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([38766583,8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,25745371,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],38766583),([8951737,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[38766583,33548287,25745371,12408223,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],35806945),([12408223,6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12408223),([6229471,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,8951737,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],6229471),([8951737,4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],8951737),([4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,6229471,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],4845823)]) 85 [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 4845823 (opens [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 4845823) = true := by decide +kernel

theorem dg0_72 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 4845823 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_72
  exact List.forall_mem_cons.mpr ⟨dg0_12 C present absent, List.forall_mem_cons.mpr ⟨dg0_13 C present absent, List.forall_mem_cons.mpr ⟨dg0_14 C present absent, List.forall_mem_cons.mpr ⟨dg0_15 C present absent, List.forall_mem_cons.mpr ⟨dg0_16 C present absent, List.forall_mem_cons.mpr ⟨dg0_17 C present absent, List.forall_mem_cons.mpr ⟨dg0_18 C present absent, List.forall_mem_cons.mpr ⟨dg0_19 C present absent, List.forall_mem_cons.mpr ⟨dg0_20 C present absent, List.forall_mem_cons.mpr ⟨dg0_21 C present absent, List.forall_mem_cons.mpr ⟨dg0_34 C present absent, List.forall_mem_cons.mpr ⟨dg0_35 C present absent, List.forall_mem_cons.mpr ⟨dg0_60 C present absent, List.forall_mem_cons.mpr ⟨dg0_61 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_73 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([25745371,8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],25745371),([8951737,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,12408223,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17903473),([17328127,12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([12408223,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12408223),([17328127,6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],17328127),([6229471,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[17328127,12408223,8951737,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12458941),([12408223,8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12408223),([8951737,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],8951737),([12408223,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[8951737,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],12408223),([194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,8951737,6229471,4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],6229441)]) 85 [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 3114721 (opens [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 3114721) = true := by decide +kernel

theorem dg0_73 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927] 3114721 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_73
  exact List.forall_mem_cons.mpr ⟨dg0_62 C present absent, List.forall_mem_cons.mpr ⟨dg0_63 C present absent, List.forall_mem_cons.mpr ⟨dg0_64 C present absent, List.forall_mem_cons.mpr ⟨dg0_65 C present absent, List.forall_mem_cons.mpr ⟨dg0_66 C present absent, List.forall_mem_cons.mpr ⟨dg0_67 C present absent, List.forall_mem_cons.mpr ⟨dg0_68 C present absent, List.forall_mem_cons.mpr ⟨dg0_69 C present absent, List.forall_mem_cons.mpr ⟨dg0_70 C present absent, List.forall_mem_cons.mpr ⟨dg0_71 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg0_74 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,194671] [([6229471,4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],6229471),([4826071,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[6229471,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],4826071),([4845823,194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],4845823),([194671,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4845823,4826071,4315903,3113647,1685503,1083391,1083007,775513,524287,131071,94207,16921,1471,127,31,23,16927],3114721)]) 85 [3,5] [23,16927] 3 (opens [3,5]) (succProd [3,5]) ([3,5] : List ℕ).prod (cands 23 [3,5] 3) = true := by decide +kernel

theorem dg0_74 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [3,5] [23,16927] 3 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg0_74
  exact List.forall_mem_cons.mpr ⟨dg0_6 C present absent, List.forall_mem_cons.mpr ⟨dg0_7 C present absent, List.forall_mem_cons.mpr ⟨dg0_72 C present absent, List.forall_mem_cons.mpr ⟨dg0_73 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_0 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [775513,194671,131071,94207,16921,1471,127,31,23,16927] 33548287 (opens [33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 33548287) = true := by decide +kernel

theorem dg1_0 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [775513,194671,131071,94207,16921,1471,127,31,23,16927] 33548287 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_1 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,775513,194671,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg1_1 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [33548287,775513,194671,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_2 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,775513,194671,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg1_2 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,775513,194671,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_2
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_3 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4315903,775513,194671,131071,94207,16921,1471,127,31,23,16927] 6742009 (opens [1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 6742009) = true := by decide +kernel

theorem dg1_3 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4315903,775513,194671,131071,94207,16921,1471,127,31,23,16927] 6742009 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_3
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_4 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 25745371 (opens [25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg1_4 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_4
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_5 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 19383289 (opens [4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 19383289) = true := by decide +kernel

theorem dg1_5 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 19383289 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_5
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_6 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 12408223 (opens [12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg1_6 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_6
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_7 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 9691645 (opens [4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 9691645) = true := by decide +kernel

theorem dg1_7 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 9691645 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_7
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_8 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([25745371,4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927],25745371),([4845823,4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927],19383289)]) 85 [4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 4315903 (opens [4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 4315903) = true := by decide +kernel

theorem dg1_8 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 4315903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_8
  exact List.forall_mem_cons.mpr ⟨dg1_4 C present absent, List.forall_mem_cons.mpr ⟨dg1_5 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_9 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([12408223,4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4826071,4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927],12408223),([4845823,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,4826071,4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927],9691645)]) 85 [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 2166781 (opens [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 2166781) = true := by decide +kernel

theorem dg1_9 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927] 2166781 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_9
  exact List.forall_mem_cons.mpr ⟨dg1_6 C present absent, List.forall_mem_cons.mpr ⟨dg1_7 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_10 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([33548287,25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[775513,194671,131071,94207,16921,1471,127,31,23,16927],33548287),([25745371,4315903,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[33548287,775513,194671,131071,94207,16921,1471,127,31,23,16927],25745371),([12408223,1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,775513,194671,131071,94207,16921,1471,127,31,23,16927],12408223),([1685503,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,4315903,775513,194671,131071,94207,16921,1471,127,31,23,16927],6742009),([4315903,1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927],4315903),([1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,1685503,775513,194671,131071,94207,16921,1471,127,31,23,16927],2166781)]) 85 [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 (opens [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1083391) = true := by decide +kernel

theorem dg1_10 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_10
  exact List.forall_mem_cons.mpr ⟨dg1_0 C present absent, List.forall_mem_cons.mpr ⟨dg1_1 C present absent, List.forall_mem_cons.mpr ⟨dg1_2 C present absent, List.forall_mem_cons.mpr ⟨dg1_3 C present absent, List.forall_mem_cons.mpr ⟨dg1_8 C present absent, List.forall_mem_cons.mpr ⟨dg1_9 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_11 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083391,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083007 (opens [1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1083007) = true := by decide +kernel

theorem dg1_11 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083391,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083007 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_11
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_12 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [3113647,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 4315903 (opens [4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 4315903) = true := by decide +kernel

theorem dg1_12 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [3113647,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 4315903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_12
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_13 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 3371005 (opens [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 3371005) = true := by decide +kernel

theorem dg1_13 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 3371005 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_13
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_14 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [3113647,1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 4315903 (opens [4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 4315903) = true := by decide +kernel

theorem dg1_14 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [3113647,1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 4315903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_14
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_15 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 2166781 (opens [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 2166781) = true := by decide +kernel

theorem dg1_15 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,3113647,1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 2166781 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_15
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_16 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([4315903,1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[3113647,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],4315903),([1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,3113647,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],3371005)]) 85 [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 (opens [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1685503) = true := by decide +kernel

theorem dg1_16 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_16
  exact List.forall_mem_cons.mpr ⟨dg1_12 C present absent, List.forall_mem_cons.mpr ⟨dg1_13 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_17 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([4315903,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[3113647,1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],4315903),([1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,3113647,1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],2166781)]) 85 [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 (opens [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1083391) = true := by decide +kernel

theorem dg1_17 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_17
  exact List.forall_mem_cons.mpr ⟨dg1_14 C present absent, List.forall_mem_cons.mpr ⟨dg1_15 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_18 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083391,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 (opens [1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1685503) = true := by decide +kernel

theorem dg1_18 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083391,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_18
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_19 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1083391,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1048573 (opens [1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1048573) = true := by decide +kernel

theorem dg1_19 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1083391,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1048573 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_19
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_20 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 (opens [1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1685503) = true := by decide +kernel

theorem dg1_20 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_20
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_21 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 (opens [1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1083391) = true := by decide +kernel

theorem dg1_21 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_21
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_22 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 (opens [1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1685503) = true := by decide +kernel

theorem dg1_22 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1685503 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_22
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_23 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] []) 85 [1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 (opens [1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1083391) = true := by decide +kernel

theorem dg1_23 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083391 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_23
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg1_24 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([1685503,1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927],1685503),([1083391,1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927],1083391)]) 85 [1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083007 (opens [1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1083007) = true := by decide +kernel

theorem dg1_24 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1083007 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_24
  exact List.forall_mem_cons.mpr ⟨dg1_20 C present absent, List.forall_mem_cons.mpr ⟨dg1_21 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_25 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([1685503,1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927],1685503),([1083391,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927],1083391)]) 85 [524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1048573 (opens [524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5]) ([524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] 1048573) = true := by decide +kernel

theorem dg1_25 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5] [1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927] 1048573 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_25
  exact List.forall_mem_cons.mpr ⟨dg1_22 C present absent, List.forall_mem_cons.mpr ⟨dg1_23 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg1_26 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16381,524287] [([1083391,1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[775513,194671,131071,94207,16921,1471,127,31,23,16927],1083391),([1083007,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1083391,775513,194671,131071,94207,16921,1471,127,31,23,16927],1083007),([1685503,1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],1685503),([1083391,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],1083391),([1685503,1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1083391,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],1685503),([1048573,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,1083391,1083007,775513,194671,131071,94207,16921,1471,127,31,23,16927],1048573),([1083007,524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927],1083007),([524287,16381,8461,8191,4231,823,733,367,103,13,7,3,5],[1083007,1048573,775513,194671,131071,94207,16921,1471,127,31,23,16927],1048573)]) 85 [3,5] [23,16927] 3 (opens [3,5]) (succProd [3,5]) ([3,5] : List ℕ).prod (cands 23 [3,5] 3) = true := by decide +kernel

theorem dg1_26 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16381,524287] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [3,5] [23,16927] 3 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg1_26
  exact List.forall_mem_cons.mpr ⟨dg1_10 C present absent, List.forall_mem_cons.mpr ⟨dg1_11 C present absent, List.forall_mem_cons.mpr ⟨dg1_16 C present absent, List.forall_mem_cons.mpr ⟨dg1_17 C present absent, List.forall_mem_cons.mpr ⟨dg1_18 C present absent, List.forall_mem_cons.mpr ⟨dg1_19 C present absent, List.forall_mem_cons.mpr ⟨dg1_24 C present absent, List.forall_mem_cons.mpr ⟨dg1_25 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_0 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 411925951 (opens [411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 411925951) = true := by decide +kernel

theorem dg2_0 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 411925951 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_1 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [411925951,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_1 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [411925951,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_2 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_2 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_2
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_3 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277314493,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_3 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277314493,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_3
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_4 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 536866807 (opens [536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 536866807) = true := by decide +kernel

theorem dg2_4 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 536866807 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_4
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_5 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [536866807,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 411925951 (opens [411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 411925951) = true := by decide +kernel

theorem dg2_5 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [536866807,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 411925951 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_5
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_6 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_6 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_6
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_7 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277314493,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_7 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277314493,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_7
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_8 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([411925951,296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],411925951),([296071777,277314493,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[411925951,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([296071777,277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277314493,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[296071777,277314493,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661)]) 85 [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_8 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_8
  exact List.forall_mem_cons.mpr ⟨dg2_0 C present absent, List.forall_mem_cons.mpr ⟨dg2_1 C present absent, List.forall_mem_cons.mpr ⟨dg2_2 C present absent, List.forall_mem_cons.mpr ⟨dg2_3 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_9 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([536866807,411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],536866807),([411925951,296071777,277314493,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[536866807,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],411925951),([296071777,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277314493,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[296071777,277314493,277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903)]) 85 [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_9 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_9
  exact List.forall_mem_cons.mpr ⟨dg2_4 C present absent, List.forall_mem_cons.mpr ⟨dg2_5 C present absent, List.forall_mem_cons.mpr ⟨dg2_6 C present absent, List.forall_mem_cons.mpr ⟨dg2_7 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_10 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_10 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_10
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_11 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 (opens [277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277314493) = true := by decide +kernel

theorem dg2_11 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_11
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_12 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_12 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_12
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_13 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_13 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_13
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_14 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 (opens [277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277314493) = true := by decide +kernel

theorem dg2_14 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_14
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_15 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_15 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_15
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_16 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277314493,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 (opens [138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277314493) = true := by decide +kernel

theorem dg2_16 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277314493,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_16
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_17 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 398639587 (opens [398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 398639587) = true := by decide +kernel

theorem dg2_17 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 398639587 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_17
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_18 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [398639587,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_18 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [398639587,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_18
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_19 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 398639587 (opens [398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 398639587) = true := by decide +kernel

theorem dg2_19 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 398639587 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_19
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_20 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [398639587,277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_20 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [398639587,277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_20
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_21 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([398639587,296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],398639587),([296071777,277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[398639587,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777)]) 85 [277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_21 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_21
  exact List.forall_mem_cons.mpr ⟨dg2_17 C present absent, List.forall_mem_cons.mpr ⟨dg2_18 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_22 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([398639587,296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],398639587),([296071777,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[398639587,277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777)]) 85 [222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_22 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_22
  exact List.forall_mem_cons.mpr ⟨dg2_19 C present absent, List.forall_mem_cons.mpr ⟨dg2_20 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_23 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 398639587 (opens [398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 398639587) = true := by decide +kernel

theorem dg2_23 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 398639587 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_23
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_24 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [398639587,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_24 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [398639587,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_24
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_25 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 (opens [296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 296071777) = true := by decide +kernel

theorem dg2_25 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 296071777 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_25
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_26 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277233661,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_26 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [296071777,277233661,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_26
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_27 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 (opens [277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277314493) = true := by decide +kernel

theorem dg2_27 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_27
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_28 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_28 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_28
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_29 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 (opens [277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277314493) = true := by decide +kernel

theorem dg2_29 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_29
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_30 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,222907903,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 (opens [138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277314493) = true := by decide +kernel

theorem dg2_30 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277314493,222907903,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277314493 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_30
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_31 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277199821 (opens [277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277199821) = true := by decide +kernel

theorem dg2_31 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277199821 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_31
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_32 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277199821,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_32 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277199821,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_32
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_33 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277199821 (opens [277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277199821) = true := by decide +kernel

theorem dg2_33 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277199821 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_33
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_34 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277199821,222907903,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138674173 (opens [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138674173) = true := by decide +kernel

theorem dg2_34 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277199821,222907903,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138674173 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_34
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_35 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_35 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_35
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_36 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_36 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_36
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_37 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_37 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_37
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_38 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_38 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_38
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_39 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_39 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_39
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_40 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_40 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_40
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_41 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_41 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_41
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_42 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 (opens [138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 277233661) = true := by decide +kernel

theorem dg2_42 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [277233661,222907903,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 277233661 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_42
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_43 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_43 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_43
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_44 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_44 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_44
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_45 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_45 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_45
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_46 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 134216701 (opens [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 134216701) = true := by decide +kernel

theorem dg2_46 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 134216701 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_46
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_47 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([277233661,222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([222907903,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([296071777,277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([277314493,277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[296071777,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277314493),([277233661,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277314493,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([296071777,277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([277314493,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[296071777,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277314493),([296071777,138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277314493,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([138657247,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[296071777,277314493,277233661,222907903,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277314493),([277233661,222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([222907903,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([398639587,296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],398639587),([296071777,277233661,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[398639587,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([296071777,138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],296071777),([138616831,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[296071777,277233661,222907903,138657247,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([277314493,222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277314493),([222907903,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277314493,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([277314493,138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277314493),([138657247,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277314493,222907903,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277314493),([277199821,222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277199821),([222907903,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277199821,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([277199821,69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277199821),([69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277199821,222907903,138657247,138616831,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138674173)]) 85 [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_47 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_47
  exact List.forall_mem_cons.mpr ⟨dg2_8 C present absent, List.forall_mem_cons.mpr ⟨dg2_9 C present absent, List.forall_mem_cons.mpr ⟨dg2_10 C present absent, List.forall_mem_cons.mpr ⟨dg2_11 C present absent, List.forall_mem_cons.mpr ⟨dg2_12 C present absent, List.forall_mem_cons.mpr ⟨dg2_13 C present absent, List.forall_mem_cons.mpr ⟨dg2_14 C present absent, List.forall_mem_cons.mpr ⟨dg2_15 C present absent, List.forall_mem_cons.mpr ⟨dg2_16 C present absent, List.forall_mem_cons.mpr ⟨dg2_21 C present absent, List.forall_mem_cons.mpr ⟨dg2_22 C present absent, List.forall_mem_cons.mpr ⟨dg2_23 C present absent, List.forall_mem_cons.mpr ⟨dg2_24 C present absent, List.forall_mem_cons.mpr ⟨dg2_25 C present absent, List.forall_mem_cons.mpr ⟨dg2_26 C present absent, List.forall_mem_cons.mpr ⟨dg2_27 C present absent, List.forall_mem_cons.mpr ⟨dg2_28 C present absent, List.forall_mem_cons.mpr ⟨dg2_29 C present absent, List.forall_mem_cons.mpr ⟨dg2_30 C present absent, List.forall_mem_cons.mpr ⟨dg2_31 C present absent, List.forall_mem_cons.mpr ⟨dg2_32 C present absent, List.forall_mem_cons.mpr ⟨dg2_33 C present absent, List.forall_mem_cons.mpr ⟨dg2_34 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_48 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([277233661,222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([222907903,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([277233661,138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([138657247,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,222907903,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([277233661,222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([222907903,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([277233661,138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([138616831,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[277233661,222907903,138657247,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],277233661),([222907903,138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([222907903,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,138616831,69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],134216701)]) 85 [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67108351 (opens [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 67108351) = true := by decide +kernel

theorem dg2_48 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67108351 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_48
  exact List.forall_mem_cons.mpr ⟨dg2_35 C present absent, List.forall_mem_cons.mpr ⟨dg2_36 C present absent, List.forall_mem_cons.mpr ⟨dg2_37 C present absent, List.forall_mem_cons.mpr ⟨dg2_38 C present absent, List.forall_mem_cons.mpr ⟨dg2_39 C present absent, List.forall_mem_cons.mpr ⟨dg2_40 C present absent, List.forall_mem_cons.mpr ⟨dg2_41 C present absent, List.forall_mem_cons.mpr ⟨dg2_42 C present absent, List.forall_mem_cons.mpr ⟨dg2_43 C present absent, List.forall_mem_cons.mpr ⟨dg2_44 C present absent, List.forall_mem_cons.mpr ⟨dg2_45 C present absent, List.forall_mem_cons.mpr ⟨dg2_46 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_49 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_49 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_49
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_50 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_50 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_50
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_51 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_51 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_51
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_52 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_52 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_52
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_53 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_53 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_53
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_54 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_54 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_54
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_55 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_55 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_55
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_56 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_56 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_56
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_57 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_57 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_57
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_58 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_58 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_58
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_59 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_59 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_59
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_60 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 102981481 (opens [25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 102981481) = true := by decide +kernel

theorem dg2_60 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 102981481 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_60
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_61 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_61 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_61
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_62 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_62 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_62
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_63 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_63 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_63
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_64 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_64 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,138657247,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_64
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_65 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_65 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_65
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_66 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_66 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,138616831,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_66
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_67 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_67 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_67
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_68 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_68 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_68
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_69 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([222907903,138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247)]) 85 [138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_69 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_69
  exact List.forall_mem_cons.mpr ⟨dg2_67 C present absent, List.forall_mem_cons.mpr ⟨dg2_68 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_70 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 134216701 (opens [67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 134216701) = true := by decide +kernel

theorem dg2_70 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 134216701 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_70
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_71 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_71 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_71
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_72 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_72 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_72
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_73 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_73 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_73
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_74 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_74 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_74
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_75 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([138657247,138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([138616831,69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831)]) 85 [69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_75 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_75
  exact List.forall_mem_cons.mpr ⟨dg2_71 C present absent, List.forall_mem_cons.mpr ⟨dg2_72 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_76 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([138657247,138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([138616831,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831)]) 85 [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 49632889 (opens [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 49632889) = true := by decide +kernel

theorem dg2_76 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 49632889 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_76
  exact List.forall_mem_cons.mpr ⟨dg2_73 C present absent, List.forall_mem_cons.mpr ⟨dg2_74 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_77 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_77 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_77
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_78 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_78 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_78
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_79 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([222907903,138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247)]) 85 [138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_79 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_79
  exact List.forall_mem_cons.mpr ⟨dg2_77 C present absent, List.forall_mem_cons.mpr ⟨dg2_78 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_80 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_80 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_80
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_81 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_81 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_81
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_82 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_82 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_82
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_83 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 (opens [222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 222907903) = true := by decide +kernel

theorem dg2_83 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 222907903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_83
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_84 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,198531583,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_84 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [222907903,198531583,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_84
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_85 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 (opens [198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 198531583) = true := by decide +kernel

theorem dg2_85 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_85
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_86 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,138657247,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_86 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,138657247,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_86
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_87 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 (opens [198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 198531583) = true := by decide +kernel

theorem dg2_87 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_87
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_88 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_88 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_88
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_89 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([222907903,138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[198531583,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,198531583,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([198531583,138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],198531583),([138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[198531583,138657247,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831)]) 85 [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_89 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_89
  exact List.forall_mem_cons.mpr ⟨dg2_83 C present absent, List.forall_mem_cons.mpr ⟨dg2_84 C present absent, List.forall_mem_cons.mpr ⟨dg2_85 C present absent, List.forall_mem_cons.mpr ⟨dg2_86 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_90 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([198531583,138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],198531583),([138657247,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[198531583,138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247)]) 85 [69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_90 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_90
  exact List.forall_mem_cons.mpr ⟨dg2_87 C present absent, List.forall_mem_cons.mpr ⟨dg2_88 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_91 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 (opens [198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 198531583) = true := by decide +kernel

theorem dg2_91 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_91
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_92 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,69337087,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_92 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,69337087,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_92
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_93 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([138616831,69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([69337087,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([138657247,138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([138616831,69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,69337087,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831)]) 85 [69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69054463 (opens [69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69054463) = true := by decide +kernel

theorem dg2_93 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69054463 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_93
  exact List.forall_mem_cons.mpr ⟨dg2_79 C present absent, List.forall_mem_cons.mpr ⟨dg2_80 C present absent, List.forall_mem_cons.mpr ⟨dg2_81 C present absent, List.forall_mem_cons.mpr ⟨dg2_82 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_94 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([138616831,69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([69337087,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([198531583,138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],198531583),([138657247,138616831,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[198531583,69337087,69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247)]) 85 [67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67108351 (opens [67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 67108351) = true := by decide +kernel

theorem dg2_94 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67108351 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_94
  exact List.forall_mem_cons.mpr ⟨dg2_89 C present absent, List.forall_mem_cons.mpr ⟨dg2_90 C present absent, List.forall_mem_cons.mpr ⟨dg2_91 C present absent, List.forall_mem_cons.mpr ⟨dg2_92 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_95 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_95 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_95
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_96 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_96 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_96
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_97 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([138657247,138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([138616831,69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831)]) 85 [69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_97 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_97
  exact List.forall_mem_cons.mpr ⟨dg2_95 C present absent, List.forall_mem_cons.mpr ⟨dg2_96 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_98 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69054463 (opens [69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69054463) = true := by decide +kernel

theorem dg2_98 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69054463 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_98
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_99 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 (opens [198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 198531583) = true := by decide +kernel

theorem dg2_99 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 198531583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_99
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_100 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg2_100 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [198531583,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_100
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_101 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([198531583,138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],198531583),([138657247,138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[198531583,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247)]) 85 [138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_101 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_101
  exact List.forall_mem_cons.mpr ⟨dg2_99 C present absent, List.forall_mem_cons.mpr ⟨dg2_100 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_102 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_102 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_102
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_103 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 (opens [138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138616831) = true := by decide +kernel

theorem dg2_103 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 138616831 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_103
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_104 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 102981481 (opens [25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 102981481) = true := by decide +kernel

theorem dg2_104 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138616831,69337087,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 102981481 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_104
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_105 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg2_105 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_105
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_106 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,69054463,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67108351 (opens [67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 67108351) = true := by decide +kernel

theorem dg2_106 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,69054463,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67108351 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_106
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_107 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69054463 (opens [69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69054463) = true := by decide +kernel

theorem dg2_107 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [67108351,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 69054463 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_107
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_108 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] []) 85 [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,67108351,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67107841 (opens [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 67107841) = true := by decide +kernel

theorem dg2_108 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,67108351,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 67107841 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_108
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg2_109 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([69337087,67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([67108351,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],67108351),([222907903,138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([222907903,138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138616831,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([138657247,69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([69337087,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,138616831,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([222907903,138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([222907903,138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138616831,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([138657247,25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([25745371,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,138616831,69337087,67108351,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],102981481),([222907903,138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138657247,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([222907903,138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],222907903),([138616831,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[222907903,138657247,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([138657247,69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138657247),([69337087,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,138616831,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([138616831,67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([67108351,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69337087,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],134216701),([69337087,12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,67108351,25745371,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],49632889)]) 85 [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 12408223 (opens [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 12408223) = true := by decide +kernel

theorem dg2_109 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 12408223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_109
  exact List.forall_mem_cons.mpr ⟨dg2_47 C present absent, List.forall_mem_cons.mpr ⟨dg2_48 C present absent, List.forall_mem_cons.mpr ⟨dg2_49 C present absent, List.forall_mem_cons.mpr ⟨dg2_50 C present absent, List.forall_mem_cons.mpr ⟨dg2_51 C present absent, List.forall_mem_cons.mpr ⟨dg2_52 C present absent, List.forall_mem_cons.mpr ⟨dg2_53 C present absent, List.forall_mem_cons.mpr ⟨dg2_54 C present absent, List.forall_mem_cons.mpr ⟨dg2_55 C present absent, List.forall_mem_cons.mpr ⟨dg2_56 C present absent, List.forall_mem_cons.mpr ⟨dg2_57 C present absent, List.forall_mem_cons.mpr ⟨dg2_58 C present absent, List.forall_mem_cons.mpr ⟨dg2_59 C present absent, List.forall_mem_cons.mpr ⟨dg2_60 C present absent, List.forall_mem_cons.mpr ⟨dg2_61 C present absent, List.forall_mem_cons.mpr ⟨dg2_62 C present absent, List.forall_mem_cons.mpr ⟨dg2_63 C present absent, List.forall_mem_cons.mpr ⟨dg2_64 C present absent, List.forall_mem_cons.mpr ⟨dg2_65 C present absent, List.forall_mem_cons.mpr ⟨dg2_66 C present absent, List.forall_mem_cons.mpr ⟨dg2_69 C present absent, List.forall_mem_cons.mpr ⟨dg2_70 C present absent, List.forall_mem_cons.mpr ⟨dg2_75 C present absent, List.forall_mem_cons.mpr ⟨dg2_76 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_110 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([69054463,67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69054463),([67108351,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],67108351),([69337087,69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([69054463,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69054463),([138616831,69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([69337087,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([138616831,25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],138616831),([25745371,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138616831,69337087,69054463,67108351,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],102981481),([69337087,67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69337087),([67108351,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,69054463,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],67108351),([69054463,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[67108351,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],69054463),([131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,67108351,25745371,12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],67107841)]) 85 [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 8388481 (opens [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 8388481) = true := by decide +kernel

theorem dg2_110 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927] 8388481 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_110
  exact List.forall_mem_cons.mpr ⟨dg2_93 C present absent, List.forall_mem_cons.mpr ⟨dg2_94 C present absent, List.forall_mem_cons.mpr ⟨dg2_97 C present absent, List.forall_mem_cons.mpr ⟨dg2_98 C present absent, List.forall_mem_cons.mpr ⟨dg2_101 C present absent, List.forall_mem_cons.mpr ⟨dg2_102 C present absent, List.forall_mem_cons.mpr ⟨dg2_103 C present absent, List.forall_mem_cons.mpr ⟨dg2_104 C present absent, List.forall_mem_cons.mpr ⟨dg2_105 C present absent, List.forall_mem_cons.mpr ⟨dg2_106 C present absent, List.forall_mem_cons.mpr ⟨dg2_107 C present absent, List.forall_mem_cons.mpr ⟨dg2_108 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg2_111 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,131071] [([12408223,131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],12408223),([131071,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,12058531,4845823,4826071,4315903,4194271,1685503,1083391,1048447,775513,524287,262111,194671,135367,94207,16381,1471,127,31,23,16927],8388481)]) 85 [3,5] [23,16927] 3 (opens [3,5]) (succProd [3,5]) ([3,5] : List ℕ).prod (cands 23 [3,5] 3) = true := by decide +kernel

theorem dg2_111 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,131071] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [3,5] [23,16927] 3 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg2_111
  exact List.forall_mem_cons.mpr ⟨dg2_109 C present absent, List.forall_mem_cons.mpr ⟨dg2_110 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg3_0 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 199260223 (opens [199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 199260223) = true := by decide +kernel

theorem dg3_0 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 199260223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_1 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [199260223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg3_1 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [199260223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_2 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 199260223 (opens [199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 199260223) = true := by decide +kernel

theorem dg3_2 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 199260223 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_2
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_3 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [199260223,138657247,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 138674173 (opens [69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138674173) = true := by decide +kernel

theorem dg3_3 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [199260223,138657247,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 138674173 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_3
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_4 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 138657247 (opens [138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 138657247) = true := by decide +kernel

theorem dg3_4 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 138657247 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_4
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_5 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 77533165 (opens [38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 77533165) = true := by decide +kernel

theorem dg3_5 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [138657247,69337087,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 77533165 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_5
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_6 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg3_6 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [38766583,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_6
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_7 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,38766583,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 51490741 (opens [25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 51490741) = true := by decide +kernel

theorem dg3_7 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,38766583,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 51490741 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_7
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_8 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 69337087 (opens [69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69337087) = true := by decide +kernel

theorem dg3_8 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 69337087 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_8
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_9 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,25745371,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 38766583 (opens [38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg3_9 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69337087,25745371,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_9
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_10 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 69054463 (opens [69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 69054463) = true := by decide +kernel

theorem dg3_10 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 69054463 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_10
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_11 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 38766583 (opens [38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 38766583) = true := by decide +kernel

theorem dg3_11 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [69054463,12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 38766583 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_11
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_12 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] [([69054463,38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],69054463),([38766583,25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69054463,12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],38766583)]) 85 [25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 25745371 (opens [25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 25745371) = true := by decide +kernel

theorem dg3_12 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 25745371 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_12
  exact List.forall_mem_cons.mpr ⟨dg3_10 C present absent, List.forall_mem_cons.mpr ⟨dg3_11 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg3_13 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 19383289 (opens [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 19383289) = true := by decide +kernel

theorem dg3_13 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [25745371,12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 19383289 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_13
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_14 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] [([199260223,138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],199260223),([138657247,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[199260223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],138657247),([199260223,69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],199260223),([69337087,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[199260223,138657247,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],138674173),([138657247,38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],138657247),([38766583,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[138657247,69337087,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],77533165),([69337087,25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[38766583,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],69337087),([25745371,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,38766583,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],51490741),([69337087,38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],69337087),([38766583,12408223,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[69337087,25745371,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],38766583),([25745371,4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],25745371),([4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[25745371,12408223,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],19383289)]) 85 [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 4845823 (opens [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 4845823) = true := by decide +kernel

theorem dg3_14 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 4845823 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_14
  exact List.forall_mem_cons.mpr ⟨dg3_0 C present absent, List.forall_mem_cons.mpr ⟨dg3_1 C present absent, List.forall_mem_cons.mpr ⟨dg3_2 C present absent, List.forall_mem_cons.mpr ⟨dg3_3 C present absent, List.forall_mem_cons.mpr ⟨dg3_4 C present absent, List.forall_mem_cons.mpr ⟨dg3_5 C present absent, List.forall_mem_cons.mpr ⟨dg3_6 C present absent, List.forall_mem_cons.mpr ⟨dg3_7 C present absent, List.forall_mem_cons.mpr ⟨dg3_8 C present absent, List.forall_mem_cons.mpr ⟨dg3_9 C present absent, List.forall_mem_cons.mpr ⟨dg3_12 C present absent, List.forall_mem_cons.mpr ⟨dg3_13 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg3_15 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] []) 85 [135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4845823,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 4331713 (opens [135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 4331713) = true := by decide +kernel

theorem dg3_15 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4845823,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927] 4331713 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_15
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg3_16 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] [([4845823,135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],4845823),([135367,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[4845823,4826071,4315903,1685503,1083391,1048447,775513,524287,262111,194671,131071,94207,16381,1471,127,31,23,16927],4331713)]) 85 [16921,8461,8191,4231,823,733,367,103,13,7,3,5] [131071,94207,16381,1471,127,31,23,16927] 135361 (opens [16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [16921,8461,8191,4231,823,733,367,103,13,7,3,5] 135361) = true := by decide +kernel

theorem dg3_16 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [16921,8461,8191,4231,823,733,367,103,13,7,3,5] [131071,94207,16381,1471,127,31,23,16927] 135361 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_16
  exact List.forall_mem_cons.mpr ⟨dg3_14 C present absent, List.forall_mem_cons.mpr ⟨dg3_15 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

set_option maxHeartbeats 0 in
theorem cg3_17 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,135367] [([16921,8461,8191,4231,823,733,367,103,13,7,3,5],[131071,94207,16381,1471,127,31,23,16927],135361)]) 85 [3,5] [23,16927] 3 (opens [3,5]) (succProd [3,5]) ([3,5] : List ℕ).prod (cands 23 [3,5] 3) = true := by decide +kernel

theorem dg3_17 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,135367] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [3,5] [23,16927] 3 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg3_17
  exact List.forall_mem_cons.mpr ⟨dg3_16 C present absent, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg4_0 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,194671] []) 85 [4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 4315903 (opens [4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 4315903) = true := by decide +kernel

theorem dg4_0 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 4315903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg4_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg4_1 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,194671] []) 85 [1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 3371005 (opens [1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 3371005) = true := by decide +kernel

theorem dg4_1 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 3371005 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg4_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg4_2 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,194671] []) 85 [4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 4315903 (opens [4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 4315903) = true := by decide +kernel

theorem dg4_2 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [1685503,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 4315903 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg4_2
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg4_3 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,194671] []) 85 [1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,1685503,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 2166781 (opens [1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 2166781) = true := by decide +kernel

theorem dg4_3 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [4315903,1685503,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927] 2166781 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg4_3
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg4_4 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,194671] [([4315903,1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927],4315903),([1685503,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927],3371005),([4315903,1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[1685503,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927],4315903),([1083391,194671,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[4315903,1685503,1048447,775513,524287,262111,135367,131071,94207,16381,1471,127,31,23,16927],2166781)]) 85 [16921,8461,8191,4231,823,733,367,103,13,7,3,5] [16381,1471,127,31,23,16927] 16921 (opens [16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [16921,8461,8191,4231,823,733,367,103,13,7,3,5] 16921) = true := by decide +kernel

theorem dg4_4 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [16921,8461,8191,4231,823,733,367,103,13,7,3,5] [16381,1471,127,31,23,16927] 16921 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg4_4
  exact List.forall_mem_cons.mpr ⟨dg4_0 C present absent, List.forall_mem_cons.mpr ⟨dg4_1 C present absent, List.forall_mem_cons.mpr ⟨dg4_2 C present absent, List.forall_mem_cons.mpr ⟨dg4_3 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

set_option maxHeartbeats 0 in
theorem cg4_5 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,194671] [([16921,8461,8191,4231,823,733,367,103,13,7,3,5],[16381,1471,127,31,23,16927],16921)]) 85 [3,5] [23,16927] 3 (opens [3,5]) (succProd [3,5]) ([3,5] : List ℕ).prod (cands 23 [3,5] 3) = true := by decide +kernel

theorem dg4_5 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,194671] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [3,5] [23,16927] 3 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg4_5
  exact List.forall_mem_cons.mpr ⟨dg4_4 C present absent, fun _ h => absurd h List.not_mem_nil⟩

set_option maxHeartbeats 0 in
theorem cg5_0 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,262111] []) 85 [775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [524287,524221,194671,135367,131071,94207,16381,1471,127,31,23,16927] 775513 (opens [775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 775513) = true := by decide +kernel

theorem dg5_0 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,262111] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [524287,524221,194671,135367,131071,94207,16381,1471,127,31,23,16927] 775513 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg5_0
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg5_1 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,262111] []) 85 [262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [775513,524287,524221,194671,135367,131071,94207,16381,1471,127,31,23,16927] 524221 (opens [262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) (succProd [262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5]) ([262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] : List ℕ).prod (cands 23 [262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] 524221) = true := by decide +kernel

theorem dg5_1 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,262111] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5] [775513,524287,524221,194671,135367,131071,94207,16381,1471,127,31,23,16927] 524221 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg5_1
  exact fun _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
theorem cg5_2 : search 23 (stageCut [7,13,103,367,733,823,4231,8191,8461,16921,262111] [([775513,262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[524287,524221,194671,135367,131071,94207,16381,1471,127,31,23,16927],775513),([262111,16921,8461,8191,4231,823,733,367,103,13,7,3,5],[775513,524287,524221,194671,135367,131071,94207,16381,1471,127,31,23,16927],524221)]) 85 [3,5] [23,16927] 3 (opens [3,5]) (succProd [3,5]) ([3,5] : List ℕ).prod (cands 23 [3,5] 3) = true := by decide +kernel

theorem dg5_2 {P : Finset ℕ} {m K D : ℕ} (C : Ctx 23 P m K D)
    (present : ∀ p ∈ ([7,13,103,367,733,823,4231,8191,8461,16921,262111] : List ℕ), p ∈ P)
    (absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P) :
    St P [3,5] [23,16927] 3 → False := by
  refine chunk_sound C _ (stage_sound present absent ?_) _ _ _ _ (by decide) cg5_2
  exact List.forall_mem_cons.mpr ⟨dg5_0 C present absent, List.forall_mem_cons.mpr ⟨dg5_1 C present absent, fun _ h => absurd h List.not_mem_nil⟩⟩

theorem setupH {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (he : n.factorization z % 32 = 0)
    (ha : padicValNat 2 n % 4 = 2) (hm : 64 ≤ padicValNat 2 n)
    (Y : List ℕ) (hY : ∀ y ∈ Y, y = z ∨ ¬ y ∣ n) :
    ∃ (P : Finset ℕ) (m K K' : ℕ), Ctx z P m K K' ∧ St P [3, 5] Y 3 ∧ (∀ q ∈ P, q ∣ n) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n → q ∈ P := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := by omega
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self z)
  have hYP : ∀ y ∈ Y, y ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    intro y hy hmem
    rcases hY y hy with rfl | hnd
    · exact hzP hmem
    · exact hnd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1))
  have hPn : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ n :=
    fun q hq => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have hnP : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun q hq hq2 hqz hqn => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩⟩,
        fun hmem => hqz (Finset.mem_singleton.mp hmem)⟩
  have he32 : 32 ≤ n.factorization z := by
    have hpos := hz.factorization_pos_of_dvd h.2.ne' hzn
    omega
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) = P at hP E hzP hYP hPn hnP
  generalize padicValNat 2 n = m at E ha hm
  generalize n.factorization z = e at E he32
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha
  have h5P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
  have h3P := S1 3 (by norm_num) (by norm_num) (hnz (by omega)) 5 h5P (by norm_num)
  have hzq : (7 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz7
  have hpow : (z : ℚ) ^ 32 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he32
  have hp32 : (0 : ℚ) < (z : ℚ) ^ 32 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  refine ⟨P, m, z ^ e, 1 + z ^ e,
    { hz := hz
      hz5 := by omega
      hP := hP
      E := E
      hK0 := Nat.pos_of_ne_zero (by positivity)
      hKK := Nat.le_add_left _ _
      hKq := by
        push_cast
        rw [div_le_div_iff₀ hpe hp32]
        nlinarith [hpow]
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp
      hc5 := S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
      hm := hm },
    ⟨fun x hx => ?_, by decide, hYP, fun p hp hp3 => ?_⟩, hPn, hnP⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨63, fun n h hS he h20 h28 ha hK0 h16927 hstart hall => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have he32 : n.factorization 23 % 32 = 0 := by
    obtain ⟨k, hk⟩ := he
    omega
  obtain ⟨P, m, K, K', C, hSt, hPn, hnP⟩ := setupH h (by norm_num : Nat.Prime 23) (by norm_num) hS he32 ha hm
    [23, 16927]
    (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr h16927)
  have absent : ∀ row ∈ forbidden, ¬ ∀ p ∈ row, p ∈ P := by
    intro row hrow members
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 1685503} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 3113647} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671, 4315903} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287, 775513} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4826071} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 4845823} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071, 12058531} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367, 4315903} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 524287} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 775513} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671, 1048447} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524221} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
    · obtain ⟨p,hp,hnd⟩ := hall {7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111, 524287} (by decide)
      exact hnd (hPn p (members p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp)))
  obtain ⟨row,hrow,divides⟩ := hstart
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl
  · have present : ∀ p ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 194671] : List ℕ), p ∈ P := by
      intro p hp
      have witness : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact hnP p witness.1 witness.2.1 witness.2.2 (divides p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp))
    exact dg0_74 C present absent hSt
  · have present : ∀ p ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16381, 524287] : List ℕ), p ∈ P := by
      intro p hp
      have witness : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact hnP p witness.1 witness.2.1 witness.2.2 (divides p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp))
    exact dg1_26 C present absent hSt
  · have present : ∀ p ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 131071] : List ℕ), p ∈ P := by
      intro p hp
      have witness : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact hnP p witness.1 witness.2.1 witness.2.2 (divides p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp))
    exact dg2_111 C present absent hSt
  · have present : ∀ p ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 135367] : List ℕ), p ∈ P := by
      intro p hp
      have witness : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact hnP p witness.1 witness.2.1 witness.2.2 (divides p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp))
    exact dg3_17 C present absent hSt
  · have present : ∀ p ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 194671] : List ℕ), p ∈ P := by
      intro p hp
      have witness : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact hnP p witness.1 witness.2.1 witness.2.2 (divides p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp))
    exact dg4_5 C present absent hSt
  · have present : ∀ p ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16921, 262111] : List ℕ), p ∈ P := by
      intro p hp
      have witness : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      exact hnP p witness.1 witness.2.1 witness.2.2 (divides p (by simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp))
    exact dg5_2 C present absent hSt

end OMA.Erdos1052.ThirteenFrontiers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Erdos1052.ThirteenFrontiers.step_proof
