import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-! Refutation by a packed branching certificate for a 218-cell coloring.
The unit-propagation checker and its soundness proofs are due to Michael Siebert.
The general first-red bridge and certificate layout follow @minimumnz's PR #150123.
The explicit search certificate below is independently generated for this case. -/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk


def branchR : Nat := 0x2000040000000000000000000000000
def branchB : Nat := 0x2000000000000000000000001fff400000000000000000000000000

lemma rb : ∀ x : Fin 218, Bit branchR x.val → x.val = 121 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel
lemma bb : ∀ x : Fin 218, Bit branchB x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem b0 : ClosedState 218 (0x1000102000050008000300000000000000000, 0x2000000000000000000000001fff400000000000000000000000000) := (k 6 8 0x14542c2c2168537842d0a6faf90ba5c5ca690a263438590b3f43a8de9b97ccc514c13f47cd864e1fc7e8fd3d94d2bd944dbe67e10b0b10a9b21a8dbf65efb)
set_option maxHeartbeats 0 in
private theorem b1 : ClosedState 218 (0x4102000050008000300000000000000000, 0x2000000000000000001000001fff400000000000000000000000000) := (k 5 8 0x710cac11339792f4cebe11bac959a291ba4cbdf64a682fd)
set_option maxHeartbeats 0 in
private theorem b2 : ClosedState 218 (0x112000050008000300000000000000000, 0x2000000000000000001004001fff400000000000000000000000000) := (k 4 4 0x216c708563a9428d6eb9)
set_option maxHeartbeats 0 in
private theorem b3 : ClosedState 218 (0x102000050008000300000000000000000, 0x2000000000000000001004011fff400000000000000000000000000) := (k 6 8 0x11b2040ae9b8daf47e8fd8d893d062ac7038a06820e31546d8e45415d371b5ecfc2ba828a80ca8151d06364b52985c0c1c64e3edfa11b60cf414cc6161fa38a044daf68317)
set_option maxHeartbeats 0 in
private theorem b4 : ClosedState 218 (0x102000050008000200500000000000000, 0x2000000000000000000000001fff400000000100000000000000000) := (k 5 8 0x2a429ea9a2a048f0fd54aacc70651647cd75530d)
set_option maxHeartbeats 0 in
private theorem b5 : ClosedState 218 (0x102000050008000200404000000000000, 0x2000000000000000000000001fff400000000100100000000000000) := (k 5 7 0x29486a42cf1534d19e529273dc4426ca36794a1f4f6fd0a98d8e606123c6cfac1)
set_option maxHeartbeats 0 in
private theorem b6 : ClosedState 218 (0x102000050008000200400000000000000, 0x2000000000000000000000001fff400000000100104000000000000) := (k 6 12 0x11e28a853bae45498242c8d4289b0a629f453b8d47ec3413685294722ac973d8c18acf6be1311adb4485fb0d14a479373d7d84f454b326c8f969642a46a47828ad48d3d9827d)
set_option maxHeartbeats 0 in
private theorem b7 : ClosedState 218 (0x102000050008002200000000000000000, 0x2000000000000000000000001fff400000000100400000000000000) := (k 5 7 0x71034a167a1ec3da043d99e8532ae40f638a057a1947c94d7249440ca432d151a7d)
set_option maxHeartbeats 0 in
private theorem b8 : ClosedState 218 (0x102000050008000208000000000000000, 0x2000000000000000000000001fff400000002100400000000000000) := (k 6 10 0x235411ec528af0d1424da04c70294d23dd941162b4114af9939418ba3c9088fa298e07ba0a970345d2194860aa447a961a65)
set_option maxHeartbeats 0 in
private theorem b9 : ClosedState 218 (0x102000050008000200000000000000000, 0x2000000000000000000000001fff400000002108400000000000000) := (k 6 10 0xa524e54be423e9e38c54b08da48454c34b61064f5184092132ca450ae4529530d218a51cc40d21949218da1a650a63b942b91c8514faa924242e5228d218da84978811be4e10afb9fa6caecf)
set_option maxHeartbeats 0 in
private theorem b10 : ClosedState 218 (0x1020000d0000020200000000000000000, 0x2000000000000000000000001fff400008000000000000000000000) := (k 6 9 0x1094ec0aebd90bee5e5247ea0e3f3f0de17b3732817acc448ba1c42b976a6bd40850c822baf51f271fa2420e6fdbaaf482175370bd7e947732425b2b8851415996c57642152717eaf6931b)
set_option maxHeartbeats 0 in
private theorem b11 : ClosedState 218 (0x102000050000020208000000000000000, 0x2000000000000000000000001fff480008000000000000000000000) := (k 5 6 0x43b0485a4e2baf45096b57c575ecfc40927077b5cfcaeb3)
set_option maxHeartbeats 0 in
private theorem b12 : ClosedState 218 (0x102000050000020a00000000000000000, 0x2000000000000000000000001fff480008000008000000000000000) := (k 5 6 0x14a16c8544ad44cd522854a1ad2e3e47c9ac979f33315d12bd)
set_option maxHeartbeats 0 in
private theorem b13 : ClosedState 218 (0x102000050000020200080000000000000, 0x2000000000000000000000001fff480008000808000000000000000) := (k 6 9 0x1fa5ac7c4496a5d1f244adc2dd124845b4eb042b8a1224ba38838c556a2240a92ecccca9d6089c4085d05d99b053a97206112714093749cb985d8fc6caeb3)
set_option maxHeartbeats 0 in
private theorem b14 : ClosedState 218 (0x102000050000020200000000000000000, 0x2000000000000000000000001fff480008000808080000000000000) := (k 6 9 0x7116e810b7af8aaade669d1823e4c142c9bc6cd6144b33a89badd125714a5e9122425195d3310a4cc575ea2411b375b8fb2b9ae7e0375ea763e4f)
set_option maxHeartbeats 0 in
private theorem b15 : ClosedState 218 (0x102000050020000300000000000000000, 0x2000000000000000000000001fff400008020000000000000000000) := (k 6 7 0x5e90b0b2176b0573f88523659e4e9514963a94df1706f28463a56862d4a6a565215c3f62ac712f7ea05eb41)
set_option maxHeartbeats 0 in
private theorem b16 : ClosedState 218 (0x106000050020000200000000000000000, 0x2000000000000000000000001fff400008020100000000000000000) := (k 6 9 0x10b45c7fa96638c73fe7f1522e8f89fd0467d2e5efd14b9f92940c0c7f92d8f89fc7cd71b2a6b585da58958d87f638472d44b975021d55727)
set_option maxHeartbeats 0 in
private theorem b17 : ClosedState 218 (0x102000050020000200800000000000000, 0x2000000000000000000000005fff400008020100000000000000000) := (k 6 9 0x164eaa9284184eb0d09333d42b907f5094ac709e114a54984f12f25e4e6f3aaac27b154867e5adeeff)
set_option maxHeartbeats 0 in
private theorem b18 : ClosedState 218 (0x4000000102000050020000200000000100000000, 0x2000000000000000000000005fff400008020100800000000000000) := (k 5 6 0x2bf1125a889a41d56e46af44c4424f65bd1d2a93)
set_option maxHeartbeats 0 in
private theorem b19 : ClosedState 218 (0x4000000102000050020000200000000000000000, 0x2000000000000000000000005fff400008020100800000100000000) := (k 6 8 0x14b25c9faac4b9575f23652e2e2842dcf295a0d248d90b938932849fd2e122162e6d2264bd3f498cf11b3f2832fb995c4b867a94b23e8473dd4253)
set_option maxHeartbeats 0 in
private theorem b20 : ClosedState 218 (0x102000050020000200000000000000000, 0x2000000000000004000000005fff400008020100800000000000000) := (k 5 7 0x4bd5f1b42a4fb491ee869a452af44be1a2a5ee93)
set_option maxHeartbeats 0 in
private theorem b21 : ClosedState 218 (0x102000050002002200000000000000000, 0x2000000000000000000000001fff400028020000000000000000000) := (k 5 6 0x1332f73f1424a895428e26f1a6284d35188ba8436a54e25f)
set_option maxHeartbeats 0 in
private theorem b22 : ClosedState 218 (0x102000050002040200000000000000000, 0x2000000000000000000000001fff400028022000000000000000000) := (k 5 8 0x11f0d24857a5190a950bea11f2b712121a5b338baa9)
set_option maxHeartbeats 0 in
private theorem b23 : ClosedState 218 (0x102000050002000200400000000000000, 0x2000000000000000000000001fff400028062000000000000000000) := (k 6 11 0xa3888e29510615252a0c38a565e17a4117a65069a54a9519fa779f93c428e234cf60ee97a084baa65eff106152671c52a6f17a2de7a7a837842c8434af49f470fd5ebdf1e09799b4cb71c4ee8f)
set_option maxHeartbeats 0 in
private theorem b24 : ClosedState 218 (0x102000050002000200000000000000000, 0x2000000000000000000000001fff400028062000400000000000000) := (k 4 5 0x2a54b3f054c469f15152f9)
set_option maxHeartbeats 0 in
private theorem b25 : ClosedState 218 (0x102000050080040200000000000000000, 0x2000000000000000000000001fff40002a020000000000000000000) := (k 6 9 0x27b410d28590b4ab041febe4852740c3bcb51f2b94527aa7c5666f90370ee552e857c8f9990cde0de2426f9ea1495454d289)
set_option maxHeartbeats 0 in
private theorem b26 : ClosedState 218 (0x102000050081000200000000000000000, 0x2000000000000000000000001fff40002a060000000000000000000) := (k 6 10 0xf5115484d6174fef90ea1d486994fe1fd450fef507a514773d7263d4779f9d4fa3fc24c8257082654ab0453e4e196363f424e8dd3d6abd12724e65b08a4c6e9e5b206773e8498d2651dd2acf)
set_option maxHeartbeats 0 in
private theorem b27 : ClosedState 218 (0x102000050080000200000000000000000, 0x2000000000000000000000001fff40002b060000000000000000000) := (k 6 8 0x1025767ad420465679f28d10ab90a22358221a7f7c82bc6d2710a34a0d9e950931f6a9c85032b8fb117698ff7d9ac15d9e3fa0cd22e5f289)
set_option maxHeartbeats 0 in
private theorem b28 : ClosedState 218 (0x102000051000200200000000000000000, 0x2000000000000000000000001fff4000aa020000000000000000000) := (k 6 7 0x9d29422b0332a348286d7a81db3c909fccaa10762b8753287b6991b0ea9d0ee33c626593a541fa6995cea3ecf689)
set_option maxHeartbeats 0 in
private theorem b29 : ClosedState 218 (0x102000050000200200000000000000000, 0x2000000000000000000000001fff4010aa020000000000000000000) := (k 6 9 0x225ea10703678891131505723506cf2d823d133f33d0ab507b278932f8278bf7311efb3191705f9391ef90931a4448d69a92c85a60852fa4c94a25fab9)
set_option maxHeartbeats 0 in
private theorem b30 : ClosedState 218 (0x102000058000000200000000000000000, 0x2000000000000000000000001fff4000aa220000000000000000000) := (k 6 11 0x27f1742c8abf43fa3c455125d126710a19e8fd1477ea16fb0df334490b3f7222543f926a122e8a9214568e98a2686a521624d42b90b23588f42c428718a9bd1221407b90bf57a42a254ab5)
set_option maxHeartbeats 0 in
private theorem b31 : ClosedState 218 (0x102000050000000200000000000000000, 0x2000000000000000000000001fff4080aa220000000000000000000) := (k 6 9 0x194b9294a911224b214e85352590a75722669d1ea90af5524f431a16bd2943baa410b8dc34b642c8942844d5c319528f112815ead59e97)
set_option maxHeartbeats 0 in
private theorem b32 : ClosedState 218 (0x122000058000000000000000000000000, 0x2000000000000000000000001fff400000000200000000000000000) := (k 6 8 0x1112f54a8f1273f92342d121fd3aaf0a95e87f29911328a11523fa755e8314219c711ad2a5cc5d4eaac4ce2a5083b97f158888bc85257e85268f3f09eac6928f0ae4cc7130abe4ea3)
set_option maxHeartbeats 0 in
private theorem b33 : ClosedState 218 (0x80122000050008000000000000000000000, 0x2000000000000000000000001fff408000000200000000000000000) := (k 6 9 0x4347f13a7315b47aac11a294487ec34ee0ae891dc7f16f34cae3fd2502a31312068a8d8f93048da247cae681b792785829a8940cfcfe9b10d9794b246a2cfe2a2e5459083f57ab95164e93)
set_option maxHeartbeats 0 in
private theorem b34 : ClosedState 218 (0x8000004122000050008000000000000000000000, 0x2000000000000000000080001fff408000000200000000000000000) := (k 6 7 0x1568f0ca931418db4c518a5146891fd1e1125495940cbd26fd0fd44875549333b8890cacf11b828fd5e9ed029b)
set_option maxHeartbeats 0 in
private theorem b35 : ClosedState 218 (0x8000000122000050008000000000000000000000, 0x2000000000000000000084001fff408000000200000000000000000) := (k 6 9 0xa2c4c82c8490a6649e8b1509b559214e89ea4b0907d4da2634c49a6e0b21b0827a0c679ec278579987e9ed9e9b8daf425e8155921496c225e39ccccf8d857d1b111157c99f414be8aa9)
set_option maxHeartbeats 0 in
private theorem b36 : ClosedState 218 (0x122000050008000000000000000000000, 0x2000000000000008000080001fff408000000200000000000000000) := (k 6 9 0x5257a415f3271058d89b28aa99089d0de9b13681136a986882c9df32f12146e5e3e4a7a4e4e1277ca8c86844c9df29d27d9cb0854d7c54cbe4210593d8458489a676793d15f21fa1534b90cbe1a77)
set_option maxHeartbeats 0 in
private theorem b37 : ClosedState 218 (0x132000050000200000000000000000000, 0x2000000000000000000000001fff408008000200000000000000000) := (k 5 6 0xdb3f10b574ec9da4611169cfe671524226f21829498a92f4fe7b27)
set_option maxHeartbeats 0 in
private theorem b38 : ClosedState 218 (0x4122000050000200000000000000000000, 0x2000000000000000000000011fff408008000200000000000000000) := (k 6 10 0xd3909fb67121699fb3f08f25637111a64a88f54a4ca084867ed358a5e1335267eb125e8aa12bdaa44fd62d315227b3f52bf46e277214cc305332cb3f7ecbcc277)
set_option maxHeartbeats 0 in
private theorem b39 : ClosedState 218 (0x122000050000200000000000000000000, 0x2000000000000000000004011fff408008000200000000000000000) := (k 6 8 0x14151488c94b283bd2562182652fd1a2fe83150b19da5e16f654ac843686d256225144c6e2a0c542fcda163152d512812569317)
set_option maxHeartbeats 0 in
private theorem b40 : ClosedState 218 (0x122000250000000000000000000000000, 0x2000000000000000000000001fff408008200200000000000000000) := (k 5 8 0x1fc23df224d82a917a4ec3baf4b653d269d03e4dec15481833f869027f5885ecfd6a9b)
set_option maxHeartbeats 0 in
private theorem b41 : ClosedState 218 (0x200122000050000000000000000000000000, 0x2000000000000000000000001fff608008200200000000000000000) := (k 6 9 0x11e12a43ad895b98a94e8d6ab02d45b44dbd7a27ebd35a6c1b4fd558cf0cf54867c84b518292ccd7b510cf5484f27e67aaf535ebf53673)
set_option maxHeartbeats 0 in
private theorem b42 : ClosedState 218 (0x122000050000000000000000000000000, 0x2000000000000000000200001fff608008200200000000000000000) := (k 5 6 0x43454926b710d182a922af99fa6c48c7cd3d261533f45d3727)
set_option maxHeartbeats 0 in
private theorem b43 : ClosedState 218 (0x2080102000050008020000000000000000000, 0x2000000000000000000000021fff400000000200000000000000000) := (k 4 5 0x2ccb105759a34305258ac344cc5e274af1b)
set_option maxHeartbeats 0 in
private theorem b44 : ClosedState 218 (0x10000080102000050008020000000000000000000, 0x2000000000000000002000021fff400000000200000000000000000) := (k 5 7 0xeaa92748d81c4eaa92d61ab30711888d94d3d5e8fd1c50289)
set_option maxHeartbeats 0 in
private theorem b45 : ClosedState 218 (0x80102000050008020000000000000000000, 0x2000000000000010002000021fff400000000200000000000000000) := (k 6 9 0x99be47c9121ea8abe55618292c561a53cc12cc589277cd1c4f571228b329cc4a6889b8a7a81a2d7c2a4ea58881454f92885496b0d59894a1a930b6b16096d454868a6a3636bd1fa38a051355)
set_option maxHeartbeats 0 in
private theorem b46 : ClosedState 218 (0x200080102000050000020008000000000000000, 0x2000000000000000000000021fff400008000200000000000000000) := (k 5 7 0x254b52beb116abd1022757a890ca3c9032f53aa51624a8afaa48693af98a87c9bc86a957ac1)
set_option maxHeartbeats 0 in
private theorem b47 : ClosedState 218 (0x80102000050000020008000000000000000, 0x2000000000000000200000021fff400008000200000000000000000) := (k 6 8 0xf526e2ce827c98458ad458837af51222ab160b4c29444a06a61672517e69cc68a2865d2835b42e522cc92a8abad6c294b32e9f38b9bc0c5cd5f40a7e5064727)
set_option maxHeartbeats 0 in
private theorem b48 : ClosedState 218 (0x80102000250000020000000000000000000, 0x2000000000000000000000021fff400008000208000000000000000) := (k 5 7 0x103182771562ac9e26ec11f8abbd860decef1f1f254e0e6f)
set_option maxHeartbeats 0 in
private theorem b49 : ClosedState 218 (0x80102000050000220000000000000000000, 0x2000000000000000000000021fff600008000208000000000000000) := (k 5 8 0x3d48f8c12791e4cc4093c3588d504c61d4af3f5f9842791eb5)
set_option maxHeartbeats 0 in
private theorem b50 : ClosedState 218 (0x80302000050000020000000000000000000, 0x2000000000000000000000021fff600008200208000000000000000) := (k 6 9 0xfc57e4e6f2fc306be16e2bcfd7e7313a4a417717371f885a83294dc3f57b4f26ea2d7cde6713a22499cfd6e5a891cfd624f)
set_option maxHeartbeats 0 in
private theorem b51 : ClosedState 218 (0x80102000050000020000000000000000000, 0x2000000000000000000000221fff600008200208000000000000000) := (k 5 9 0x3f51a85af6bd4485ecdd82216bd0d61ac5aaf4837508f35d242f5125995ccf1b)
set_option maxHeartbeats 0 in
private theorem b52 : ClosedState 218 (0x80102000050002002000000000000000000, 0x2000000000000000000000021fff400000020200000000000000000) := (k 6 8 0x1528f2fcc2a3166858bdcc65e45527a7852bf57ec71fa388815c8711237aaa51e48cf93eabc2543e92a2f9e94f2627c9435de2b73328b997ceed3)
set_option maxHeartbeats 0 in
private theorem b53 : ClosedState 218 (0x80102000050002000000000000000000000, 0x2000000000000000000000021fff400000022200000000000000000) := (k 6 10 0x1dc870733e8671c4de9517a28cad886af3896e8f0771a68750840c9c1a8536465abd486a947ac4438b742c2d57a4563ed34a91e6b15e2f51f2bd5221c7d08a47c8537a55a69d)
set_option maxHeartbeats 0 in
private theorem b54 : ClosedState 218 (0x280102000050000000000000000000000000, 0x2000000000000000000000021fff400002020200000000000000000) := (k 6 10 0x9529e44abc7e8ceb30b34085983b479d414b505fb5b2da24a485f9b43f5eb49469acc20958899423cd6f509ea05fa42a256aa3)
set_option maxHeartbeats 0 in
private theorem b55 : ClosedState 218 (0x82102000050000000000000000000000000, 0x2000000000000000000200021fff400002020200000000000000000) := (k 6 9 0x9d1422153aaf0895792724f4b0954096d63c0cfeb324e112b30473fafe06698b31666f296b9909338df2f1122948942afd8e10ab917e6517e710857c9827d166258c12da255e93)
set_option maxHeartbeats 0 in
private theorem b56 : ClosedState 218 (0x80102000050000000000020000000000000, 0x2000000000000000000202021fff400002020200000000000000000) := (k 6 9 0xa508f54b1c7a8870ce9318e7f81acc5b8ba52852d45f209e18e6618e7ebf2dd1a2c49fa356aa3054b1d261fc498953fb1d663d414a692347e499840fd1a2bad5474b)
set_option maxHeartbeats 0 in
private theorem b57 : ClosedState 218 (0x80102000050000000000000000000000000, 0x2000000000000000000202021fff400002020200020000000000000) := (k 6 10 0x1fc868a922a81a2abc3e65e48453d531514afdb4a7a0af8a9c4a7a3e4ec70af2b894a1aaf25e5f95ec74990d31c690a124d8f6d3facc5988d0c75f982fd2a4c224e7ea256aa3)
set_option maxHeartbeats 0 in
private theorem b58 : ClosedState 218 (0x302000050040020000000000000000000, 0x2000000000000000000080021fff400000000200000000000000000) := (k 6 8 0x15b0a916c7e93d0f1f0b6278b33a9126f112226361126f59abc4a8bd4a4ca12a7b398b116652925ac9c4388ae4a9815e9ee1a7f)
set_option maxHeartbeats 0 in
private theorem b59 : ClosedState 218 (0x4000302000050000020000000000000000000, 0x2000000000000000000080021fff400040000200000000000000000) := (k 6 9 0x5eaca5742c3eac4578b146c922551b26e9fca4ae2831f28caf057d063e506da7f40acc399534dcfe16d409fd660a67f588830ae2757ad30ff23579ec1fce226f0b3c88591abf2c4ca2a43faf53aa5)
set_option maxHeartbeats 0 in
private theorem b60 : ClosedState 218 (0x1302000050000020000000000000000000, 0x2000000000000000004080021fff400040000200000000000000000) := (k 6 8 0xb348c9ba373104ad34922eca40f7553a86f1ec454ac344aa1a4e84a8e729436ea07b42eab474de432d0baa83238685cd473f4c63715)
set_option maxHeartbeats 0 in
private theorem b61 : ClosedState 218 (0x200000302000050000020000000000000000000, 0x2000000000000000004081021fff400040000200000000000000000) := (k 6 10 0x91adcbd89f1f1627f0f93050643646af09a509155e881242429ea8aaf51210b5eafd4a21aaf609844355e0a54eaf4ba27496ab6895b886aae9d2bc7a92a8a9cd826f)
set_option maxHeartbeats 0 in
private theorem b62 : ClosedState 218 (0x302000050000020000000000000000000, 0x2000000000000000204081021fff400040000200000000000000000) := (k 6 9 0x5150d28b2d0b3a29fa167458f91f24e3d966493f55e11186accfe127a2aa42055e89127579ec338af96d493c881434fe12424c9d1f57accdf41)
set_option maxHeartbeats 0 in
private theorem b63 : ClosedState 218 (0x302000050040200000000000000000000, 0x2000000000000000000080021fff400000020200000000000000000) := (k 5 8 0x20d9e3f8b73b08d7e9ac2256e4dc8d113417ea4f1b067c6e4e7b)
set_option maxHeartbeats 0 in
private theorem b64 : ClosedState 218 (0x302000050000200000000000000000000, 0x2000000000000000000080021fff400040020200000000000000000) := (k 6 11 0x1ad534b05f4288146c6ca89233d8a9a5853e83158d93f17e5b08da89fa6b99881236570a99189d284b9456762a682690b97ea4e7b15246c8159a364a61)
set_option maxHeartbeats 0 in
private theorem b65 : ClosedState 218 (0x2302000050000002000000000000000000, 0x2000000000000000000080021fff400000220200000000000000000) := (k 6 8 0x11f7c8a9152af15f63accdf4115e14f1dabcc22fca7abcdf332629492796c24578f60e2bf5291f4dd6725)
set_option maxHeartbeats 0 in
private theorem b66 : ClosedState 218 (0x302000050000002002000000000000000, 0x2000000000000000000082021fff400000220200000000000000000) := (k 5 8 0xf584abc57d3c69cfd3724a9b8d391d2c2bca79be8229eaf92a6f3b)
set_option maxHeartbeats 0 in
private theorem b67 : ClosedState 218 (0x302000050000002000000000000000000, 0x2000000000000000000082021fff400000220202000000000000000) := (k 6 9 0x1571527334c3998e711a6850c2670cf918fd26691d7cd335d2c2be6619f6117e3e83f984773f4de4a359611bd4f29ecf2fca78ecb73b)
set_option maxHeartbeats 0 in
private theorem b68 : ClosedState 218 (0x302000050020000000000000000000000, 0x2000000000000000000080021fff400000222200000000000000000) := (k 6 7 0x16d5051b0fa8124aa511518ef53788dc5463a36f5848cf216bda467f92a84495273f925246f53e883c942fd8e224ff41378710fe83871449ed6a95)
set_option maxHeartbeats 0 in
private theorem b69 : ClosedState 218 (0x302000050008000000000000000000000, 0x2000000000000000000080021fff400020222200000000000000000) := (k 6 10 0xa3898d1e167316141c6f99894c1e4a5a8f522454a4ef714746a5aa0c7e36304a51eaa10de42a76168317d21292ca4424db1b508638fb414249098e3fc953a7b)
set_option maxHeartbeats 0 in
private theorem b70 : ClosedState 218 (0x302000050000000000000000000000000, 0x2000000000000000000080021fff400028222200000000000000000) := (k 5 8 0x8d0870c26f3053a3051aa92160ca4edc43f93a5392a943f8c10b63fa5506b7)
set_option maxHeartbeats 0 in
private theorem b71 : ClosedState 218 (0x2102000058000002000000000000000000, 0x2000000000000000000080221fff400000000200000000000000000) := (k 5 8 0x5991d2143490931939bc1ee425743ebe64eaf2420f72137a129bafc7aa668693325ab2c96432f)
set_option maxHeartbeats 0 in
private theorem b72 : ClosedState 218 (0x2102000058000000000000000000000000, 0x2000000000000000000080221fff400000002200000000000000000) := (k 6 8 0x2d4fe1729d2c65e5fa5c1fd422fc6f24e849fd2a18c6b23613d419697457e82854bacc5793a49c37afc4ecbd2a4b493d049d2426b06f3acbd2eab)
set_option maxHeartbeats 0 in
private theorem b73 : ClosedState 218 (0x200142000058000000000000000000000000, 0x2000000000000000000082221fff400000000200000000000000000) := (k 5 7 0xa124a93d1d2f1294bd6b4b1473d90997cdc25cea25cd62851341)
set_option maxHeartbeats 0 in
private theorem b74 : ClosedState 218 (0x200102000058000000000000000000000000, 0x2000000000000000000082261fff400000000200000000000000000) := (k 6 9 0x2849710e25ce2ab28c329250ad7e2caa99adea830b14b941418f51414187712213414b5331065711eb1aadec1ed5e504aec8c2c34189cfe8f27)
set_option maxHeartbeats 0 in
private theorem b75 : ClosedState 218 (0x142000058002000000000000000000000, 0x2000000000000000000282221fff400000000200000000000000000) := (k 4 5 0x12e2bd27271093a92515250c25272f)
set_option maxHeartbeats 0 in
private theorem b76 : ClosedState 218 (0x102000058003000000000000000000000, 0x2000000000000000000282261fff400000000200000000000000000) := (k 6 8 0x21a12610b596a424b41ad3459c96122134d4442065f258a99c1e47d4b8284565750d0e5d0a51f4b596896c8d258487aa4aaaa4e4e25e7753c99be43796b4924e24cc25acfe2a71)
set_option maxHeartbeats 0 in
private theorem b77 : ClosedState 218 (0x102000058002000000000000000000000, 0x2000000000000000000282261fff400001000200000000000000000) := (k 5 6 0x9348d2512a5892f49c544a841a849758821506af0f9a79bd2727)
set_option maxHeartbeats 0 in
private theorem b78 : ClosedState 218 (0x102000058000000002000000000000000, 0x2000000000000000000282221fff400002000200000000000000000) := (k 6 10 0x1254dc294c25dc975ac8c496121be2a213073fd0c24d4725e1a2d62afd28e07d1fabc6f4991511549c9ce202bca68f2ce4f251124b92ab53f814a9386cbdfb4b)
set_option maxHeartbeats 0 in
private theorem b79 : ClosedState 218 (0x102000058000000000000000000000000, 0x2000000000000000000282221fff400002000202000000000000000) := (k 6 10 0x12949c8c3fe2649c5fc4c4564eb337d044b89759ad4939653f454c865f250a9a5aa0ccc49683512675f549fa4542fe6689db4fd2675f0de599fe966b)
set_option maxHeartbeats 0 in
private theorem b80 : ClosedState 218 (0x102000050068000000000000000000000, 0x2000000000000000000080221fff408000000200000000000000000) := (k 6 9 0xea5710d2b9027b44891c6c7ea04226521127b8dcfd1aa307140897a16813aa5c9f91f8d87d2261a9b)
set_option maxHeartbeats 0 in
private theorem b81 : ClosedState 218 (0x102000050060008000000000000000000, 0x2000000000000000000080221fff408008000200000000000000000) := (k 5 9 0x8d27cfc8597242d571f0b22082da1681216ab838ab4d9d4234b67f10a17a671c50289)
set_option maxHeartbeats 0 in
private theorem b82 : ClosedState 218 (0x102000050060200000000000000000000, 0x2000000000000000000080221fff408008008200000000000000000) := (k 6 7 0x3f415e3e2127b42c8423f1b2b8f5215034909b1fa752b81fd364d8887b2367fa343390e3fa05ea2341d612189ed0b3f)
set_option maxHeartbeats 0 in
private theorem b83 : ClosedState 218 (0x102000050060000000000000000000000, 0x2000000000000000000080221fff408008208200000000000000000) := (k 5 8 0x33e16950a09f48907d224af498fa6c16d36255027f02f9ec41157070e242a252af7)
set_option maxHeartbeats 0 in
private theorem b84 : ClosedState 218 (0x8000001102000050020000000000000000000000, 0x2000000000000000000080221fff408040000200000000000000000) := (k 6 8 0x549fa3fd2c978a30d87ba84a3a59ec2bc30a8cae9b1fa1b52eab1361ac359b52e20c41985463d49b33d5f1b)
set_option maxHeartbeats 0 in
private theorem b85 : ClosedState 218 (0x1102000050020000000000000000000000, 0x2000000000000008000080221fff408040000200000000000000000) := (k 6 9 0x594f708dd36aa08dd1eab7b239559187512537a5425d562973d5ca16cb2107504dd968e13671a0ded525b9fb0d)
set_option maxHeartbeats 0 in
private theorem b86 : ClosedState 218 (0x4000102000050020000000000000000000000, 0x2000000000000000000081221fff408040000200000000000000000) := (k 6 8 0x7f1367e897bf69612abf23e9b8dc341ec9b9787ea5cafa590b4ec2bd7365938af8dc847a93624d5e2ac7e9ad2e21a9b3f87f2422467b3fabc4d8571427b3f88d35a8cc33f)
set_option maxHeartbeats 0 in
private theorem b87 : ClosedState 218 (0x102000050020000000000000000000000, 0x2000000000000000004081221fff408040000200000000000000000) := (k 6 10 0x4bc869faaf0812ae923d4b90559d4922da5c7f7cc9c4b8af15e9786886a041355246aaa42a2afda4c6c8691b4089eaeb1b3dc924fc42e1b1b3de8a1ac85c9cfe4442a4858dd244dc35fa7d)
set_option maxHeartbeats 0 in
private theorem b88 : ClosedState 218 (0x200000112000050000000000080000000000000, 0x2000000000000000000080221fff408020000200000000000000000) := (k 6 9 0x1eeab5842bf2788a2b450972168312aab13a9b27dec0a7aae8b1193a4227655c9e2b6710b5b89729ed312f1f5592149d3753)
set_option maxHeartbeats 0 in
private theorem b89 : ClosedState 218 (0x200000112000050000000004000000000000000, 0x2000000000000000000080221fff408020000200080000000000000) := (k 4 5 0x4b5210ab4f64ef51ea34c5789b47c9e2345)
set_option maxHeartbeats 0 in
private theorem b90 : ClosedState 218 (0x200000112000050000000000000000000000000, 0x2000000000000000000080221fff408020000204080000000000000) := (k 6 10 0x42c69a742252643515515061dc499073b2d97b85abc23c40a0c4796e76624216435135a8c428a310a40abd0629429622a947aac939559081fc9f7b1563061aa2cfe2a9b)
set_option maxHeartbeats 0 in
private theorem b91 : ClosedState 218 (0x112000050000000000000000000000000, 0x2000000000000000200080221fff408020000200000000000000000) := (k 6 11 0x42e7a968bd8b5d7cb711a2c9c16359d5f2f8a9454bcbdc7dee2e43dece2273d456f6ab96c558f52495d09b31dec57d9cb7451fe4e28af71ea0ab4a9722ad5311a2c9cfb41)
set_option maxHeartbeats 0 in
private theorem b92 : ClosedState 218 (0x8000000102000050440020000000000000000000, 0x2000000000000000000080231fff408020000200000000000000000) := (k 6 8 0x12f15c2155e389ec1652e63115524ce6985593c234b28f4b9ac398671cce225f1b42a243d8479ec9e7f)
set_option maxHeartbeats 0 in
private theorem b93 : ClosedState 218 (0x8000000102000050400020004000000000000000, 0x2000000000000000000080231fff408060000200000000000000000) := (k 5 8 0xcf57c6c25d5647925848971559ea2637330979692f9989392c847f)
set_option maxHeartbeats 0 in
private theorem b94 : ClosedState 218 (0x8000000102000050400020000000000000000000, 0x2000000000000000000080231fff408060000204000000000000000) := (k 6 9 0xa125e174733ddc5651a6fd21a7f0895782bd4cff3315e2bc35a5e6607512d96427e94148cfe2676b0fe48d5f7b2831b1b8731824964249492af152509fcc309)
set_option maxHeartbeats 0 in
private theorem b95 : ClosedState 218 (0x2000000000102000050400020000000000000000000, 0x2000000000000008000080231fff408020000200000000000000000) := (k 6 9 0x13757c5720e6f0d62585d3786f2791f31a5c5545abf63ed31073791e2744e99e4f11e634b85706fa796a3b19e274de4f3fc9c378e633867a5cc6484fd06b4bccc9f1b)
set_option maxHeartbeats 0 in
private theorem b96 : ClosedState 218 (0x102000050400020000000000000000000, 0x2000000000002008000080231fff408020000200000000000000000) := (k 6 8 0x12f99c6ca390749cf64ce5f2128e23e57a08f6184cf97c344355e08f5acb6362431b2370dbd98c24e24f258487399c86c234c24aaf97dee1a77)
set_option maxHeartbeats 0 in
private theorem b97 : ClosedState 218 (0x8000000102000050402000000000000000000000, 0x2000000000000000000080231fff408020020200000000000000000) := (k 6 8 0x92aa4fd266549fa45041ccd3a504b0cbd26610d323e8dd5435c96662a53309735c96427d07b5043293c27a6d699ad1eb5)
set_option maxHeartbeats 0 in
private theorem b98 : ClosedState 218 (0x2000000000102000050402000000000000000000000, 0x2000000000000008000080231fff408020020200000000000000000) := (k 6 9 0x93a3c6710747b4c2549d9894a1a73d4b93c3f4a94b88f24f4f04b9246daa9fb1f698fd0de8386b4bccdee77)
set_option maxHeartbeats 0 in
private theorem b99 : ClosedState 218 (0x102000050402000000800000000000000, 0x2000000000002008000080231fff408020020200000000000000000) := (k 5 7 0x1fb412fa7fccc2972f7e82ea5e670d0973f4ea428af23ed349e4a3fd0b1614bcbe6721)
set_option maxHeartbeats 0 in
private theorem b100 : ClosedState 218 (0x102000050402000000000000000000000, 0x2000000000002008000080231fff408020020200800000000000000) := (k 6 8 0x12311f27048cd6b547b4c5052f49abc8da660c33309e9d51eb5a484ec949ea9333908102b5479d49989590a76f64f)
set_option maxHeartbeats 0 in
private theorem b101 : ClosedState 218 (0x102000050400002000000000000000000, 0x2000000000000000000080231fff408022020200000000000000000) := (k 6 7 0x49d3721699c3449d2f57c845c857c2e1a63092a6721b08a52a61a7711a0cf54d049ba34d62bc2be970910d579f4f73f)
set_option maxHeartbeats 0 in
private theorem b102 : ClosedState 218 (0x102000050400000002000000000000000, 0x2000000000000000000080231fff408022022200000000000000000) := (k 6 9 0x24a5287f026c24c63fb3d420a73d26ef55aa5c0e2b54783eae44d0e616a59479d52e032a16d390c953aaf)
set_option maxHeartbeats 0 in
private theorem b103 : ClosedState 218 (0x102000050400000000000000000000000, 0x2000000000000000000080231fff408022022202000000000000000) := (k 6 9 0x8d90c47a744eabc1131b42cc62666f0de1bcfaa935a5c528a50cea98d87f1828d5b9090c62a496d30b68594a2056acf4b84b96e3188d24f4125cec4e833a5c9d86c2c23d2e13d1213d3f4ec6d5e83)
set_option maxHeartbeats 0 in
private theorem b104 : ClosedState 218 (0x200004102000050000000000800000000000000, 0x2000000000000000000080231fff408420000200000000000000000) := (k 6 10 0xa316249906162d320cb73b1461525896e51d6da66b04ab4cbeaa4da3f54a08a5294c1f5a61f5fb5b4baac52a630b15e4083a9f46f4b92fa79115063e9b)
set_option maxHeartbeats 0 in
private theorem b105 : ClosedState 218 (0x4102000050000000000800000000000000, 0x2000000000000000200080231fff408420000200000000000000000) := (k 6 7 0x8fbdc6987eaa5ee3dc97bf4fb4127e1faa5abe8e0daab3f428cafada6e5f0928e8f97114e5e22b1f69857d1c4b90b57cbe961fa28d372f47e7f25)
set_option maxHeartbeats 0 in
private theorem b106 : ClosedState 218 (0x4102000050001020000000000000000000, 0x2000000000000000000080231fff408420000200800000000000000) := (k 6 8 0x15c2d5464259e88ac48d91b85888946b1bd98c53e3633cc125e3f530a53084d2956a504b10c188934678c63aabcfb3f)
set_option maxHeartbeats 0 in
private theorem b107 : ClosedState 218 (0x4102000050801000000000000000000000, 0x2000000000000000000080231fff408420020200800000000000000) := (k 5 6 0x950d68f06930a8c30525308c1266a537830abe1283)
set_option maxHeartbeats 0 in
private theorem b108 : ClosedState 218 (0x4102000050001000000000000000000000, 0x2000000000000000000080231fff408c20020200800000000000000) := (k 6 8 0x185268309337a54368b552a3c4b8973891e48cfa06349a0c52a3e9e530934192a0a549a0c24cde952762831b88a3e9e2542955e46e228f0c69fa4ec265)
set_option maxHeartbeats 0 in
private theorem b109 : ClosedState 218 (0x4102000050000004000000000000000000, 0x2000000000000000000080231fff408421000200800000000000000) := (k 6 9 0x69adc5ba4c42d7e5c84c6370b23ed3558d35b9bc3056e5589faac824fcb74d9f4448c68f885c6e22b5)
set_option maxHeartbeats 0 in
private theorem b110 : ClosedState 218 (0x4102000050000000000000000000000000, 0x2000000000000000000080231fff408421004200800000000000000) := (k 6 10 0x9d28c5596e162d32ad2e0c6b55183eac5371f0c612e7d9fa4c4852e5b9a6225fa4d8d32dc34e763bb38b12d4c62d490a2a8484268315ca914388ab7e9d490c167eaf)
set_option maxHeartbeats 0 in
private theorem b111 : ClosedState 218 (0x5000102000050001000000000000000000000, 0x2000000000000000000084231fff408420000200000000000000000) := (k 6 8 0x7316aa5083a3cd241cfa5d14a1629b2ececbd81a63f5325b7b2e9073fce74d01bd2acf294ca16acf0ca4aa96c365)
set_option maxHeartbeats 0 in
private theorem b112 : ClosedState 218 (0x1000102000050001000000000000000000000, 0x2000000000000000004084231fff408420000200000000000000000) := (k 6 9 0x1fa9696c5a8c1aa9535343ea5430a94b5968a6dbcff8accc18267996aa5a860d94b505960a565b09)
set_option maxHeartbeats 0 in
private theorem b113 : ClosedState 218 (0x1000102000050000000000000000000000000, 0x2000000000000000000084231fff408421000200000000000000000) := (k 6 9 0xb2cb451d3f4b44fd574bb2c94b2a5a16f4d29a8514ac1998471cc4b8ff65929bc5356529b3329ab2c95567d026c7e4a11426cf61fe7f2886f44d950ab5)
set_option maxHeartbeats 0 in
private theorem b114 : ClosedState 218 (0x102000050040000000000000000000000, 0x2000000000000000001084231fff408420000200000000000000000) := (k 6 8 0x1954124b291561568f32892a8a65162974d8519568f0b155c1c589412c52e9b26c4420d4618d3626cfe163650da4ba34d6f5)
set_option maxHeartbeats 0 in
private theorem b115 : ClosedState 218 (0x102000050000000004000000000000000, 0x2000000000000000001084231fff408460000200000000000000000) := (k 5 7 0x46c6b03fb056e06d5e8304a8ea774b8daab06b1d5566786995ca2ac5829b)
set_option maxHeartbeats 0 in
private theorem b116 : ClosedState 218 (0x102000050000000000000000000000000, 0x2000000000000000001084231fff408460000204000000000000000) := (k 6 8 0x8dca4a291b7ac4452545b8a83152ca5f83583857a6d9e0d2ab2fc97a6d4b251297aa4a0daab3fca8a831b8a8a312667af69b0a18a8ea32aac6e24c36c6c999faab0918979f3fa6c8b09)
set_option maxHeartbeats 0 in
private theorem b117 : ClosedState 218 (0x8000512000140002000000000000000000000, 0x2000000000000000000000001fff410000000000000000000000000) := (k 4 5 0x9123e2c493612a2a2961a0a5a71)
set_option maxHeartbeats 0 in
private theorem b118 : ClosedState 218 (0x18000502000140002000000000000000000000, 0x2000000000000000000000011fff410000000000000000000000000) := (k 6 7 0xaea5a910815896d4888f9eab5ba9247a9213e8912490723f3fba974a1a461675351ca9d0ed22ccbacde7f11)
set_option maxHeartbeats 0 in
private theorem b119 : ClosedState 218 (0x8000502000140002000000000000000000000, 0x2000000000000000010000011fff410000000000000000000000000) := (k 6 8 0x8e91f90a945ea442ce3e167115a849a449688d358eab511e24ce2b1b49e49282ce8292a457a25d3f28b078f94116683d1622b9)
set_option maxHeartbeats 0 in
private theorem b120 : ClosedState 218 (0x8000502000140100080000000000000000000, 0x2000000000000000000000001fff410002000000000000000000000) := (k 5 7 0x2eb1b25c3c92e830b66392e930c19d8838da8c5ba4a88875235828b)
set_option maxHeartbeats 0 in
private theorem b121 : ClosedState 218 (0x18000502000140000080000000000000000000, 0x2000000000000000000000001fff410102000000000000000000000) := (k 6 9 0x2948f0c2b7049c8d465b88dadeea491074896625af55a8912cc24ad6ea5d15357677110d31468d11a912b844a8c34a94cac1)
set_option maxHeartbeats 0 in
private theorem b122 : ClosedState 218 (0x8000502000140000080000000000000000000, 0x2000000000000000010000001fff410102000000000000000000000) := (k 6 9 0x40acc47af488885a2907478b163859a44b5ac9e4478b311ebd306b28913b306a209d8d6c260a4e8a4dc42b1e5a13685ade82f9)
set_option maxHeartbeats 0 in
private theorem b123 : ClosedState 218 (0x8000502000140000400000000000000000000, 0x2000000000000000000000001fff410002080000000000000000000) := (k 6 7 0x17b1d05b9963ab4a24478b73292d27f752e8b4ac4698881fcd2a360ca4a2945a893b5d545948c71965af9)
set_option maxHeartbeats 0 in
private theorem b124 : ClosedState 218 (0x8000502000140010002000000000000000000, 0x2000000000000000000000001fff410002480000000000000000000) := (k 5 6 0x1dcc707fb4acd2325210b7596be4a2a5252cd64d9f73f)
set_option maxHeartbeats 0 in
private theorem b125 : ClosedState 218 (0x8000502000140010000000000000000000000, 0x2000000000000000000000001fff410002482000000000000000000) := (k 6 9 0x18cd32364ec96b30ae2d271408890774fefe9747a6c2e62242894a5af91f24a50223f7558513992488911221492955021905744826cab2940926d21ea42c8e42a3)
set_option maxHeartbeats 0 in
private theorem b126 : ClosedState 218 (0x8000502000140000000000000000000000000, 0x2000000000000000000000001fff410012480000000000000000000) := (k 5 8 0x126855cacc5aa6c9f847ec7292048f45869c7c888fe1fd262fcfd46b7)
set_option maxHeartbeats 0 in
private theorem b127 : ClosedState 218 (0x100000200502000140000080000000000000000000, 0x2000000000000000008000001fff410000000000000000000000000) := (k 5 7 0xb6812c448cb7c4a44166b7bdaa2791a61eca5629a44d894ac442af5a628d6e89)
set_option maxHeartbeats 0 in
private theorem b128 : ClosedState 218 (0x200502000140000080000000000000000000, 0x2000000000000100008000001fff410000000000000000000000000) := (k 6 9 0x6289103aa8ad4f226f451064df0f2144d6451ada56d1fbd8acc7c60cee16b908daea7e4fc3febac527eb7c484fd364fd6e570f64fcc28327ec5b6a1729)
set_option maxHeartbeats 0 in
private theorem b129 : ClosedState 218 (0x200502000140000400000000000000000000, 0x2000000000000000008000001fff410000080000000000000000000) := (k 5 7 0x9db145983f1468d62d243591d2c56e16d8a85ca48e90b176522045ba3e9289)
set_option maxHeartbeats 0 in
private theorem b130 : ClosedState 218 (0x200502000140002000000000000000000000, 0x2000000000000000008000001fff410000480000000000000000000) := (k 6 10 0x910f54792279075234610c5889ea815a92110249588d342c4fe3e7548ca448a228fae418a81102b11a691248b52c45ab14f2162d306d46b14d349)
set_option maxHeartbeats 0 in
private theorem b131 : ClosedState 218 (0x200502000140010000000000000000000000, 0x2000000000000000008000001fff410002480000000000000000000) := (k 6 7 0x19c449241c512224927305ae5c97a3f7ba49e434d722365216e699245bc8512a32fe0d63d93c0fe8f1f08990bfda697)
set_option maxHeartbeats 0 in
private theorem b132 : ClosedState 218 (0x200502000140000000000000000000000000, 0x2000000000000000008000001fff410012480000000000000000000) := (k 5 7 0x8d092acad5129b06b59846ca5822348f88d9f99c8b4493f112474741f65244a3546b7)
set_option maxHeartbeats 0 in
private theorem b133 : ClosedState 218 (0x1000502000340000000000000000000000000, 0x2000000000000000008200001fff410000000000000000000000000) := (k 6 10 0x9b1fe1de52972925c9f40abac8e5722acd20ea2ed844fb06529116e624918ff1c52e5191f3fd27611734d5891f0ff47e773f18b0b6ff9d88b9fe1d3e89)
set_option maxHeartbeats 0 in
private theorem b134 : ClosedState 218 (0x1000502000140000000000000000000000000, 0x2000000000000000008200001fff610000000000000000000000000) := (k 6 9 0x2ac599fc52832a949b2468fadeaea3092a7d0617a9b27d6a558294d2a19fc949129b4b834a949b23ec392313a8ab751cfc34a16c7)
set_option maxHeartbeats 0 in
private theorem b135 : ClosedState 218 (0x50a000140000080000000000000000000, 0x2000000000000000009200001fff410000000000000000000000000) := (k 6 8 0x4ee0f2525225b3b83c444d8a2a6eb6116872a2a294e771f25a4b525a585c9065b0f6c50b6d39d89dca53723)
set_option maxHeartbeats 0 in
private theorem b136 : ClosedState 218 (0x50a000140000000000000000000000000, 0x2000000000000000009200001fff410000080000000000000000000) := (k 5 8 0x10d59a6c52d660ff1fcf6d34b87711f2328a51486d94e31f4dac4449f223c4dd0e52a5)
set_option maxHeartbeats 0 in
private theorem b137 : ClosedState 218 (0x502000140000000000000000000000000, 0x2000000000000000009200009fff410000000000000000000000000) := (k 5 7 0x24d3ea390d4a67f232522c54623cb591f3f55c1c2de1a2ae9223485a26531f)
set_option maxHeartbeats 0 in
private theorem b138 : ClosedState 218 (0x8000532000040008000000000000000000000, 0x2000000000000000000000001fff510000000000000000000000000) := (k 5 7 0x5cca2a241627d9c81aae68361044dce8b310e260860d163a9187722e174f)
set_option maxHeartbeats 0 in
private theorem b139 : ClosedState 218 (0x8000532000040000000000000000000000000, 0x2000000000000000000000001fff510008000000000000000000000) := (k 6 7 0x2c4b71633b1562df4f5b8a7b1c7758cb428cab978c14dc2c6cb619f87fa7a4c2749b2ad162ac9ba6d2e10ab907b47ac58ebd)
set_option maxHeartbeats 0 in
private theorem b140 : ClosedState 218 (0x532000040000000000000000000000000, 0x2000000000000000008000001fff510000000000000000000000000) := (k 5 7 0xc7051a4ec33f91c5450ec215557c2c9b9783f96f6126e6f21)
set_option maxHeartbeats 0 in
private theorem b141 : ClosedState 218 (0x800000000512000040000000200000000000000000, 0x2000000000000000000000021fff510000000000000000000000000) := (k 6 9 0x2ad3b18b2f8e8ab8fbdc2acc70a5d84c7d151aaf97c542d9221730b4f85b42d4a2e55e0c15c90b5ba7c2e51aaf07944982a51794515f392a296c7c1038fa8c54fb27)
set_option maxHeartbeats 0 in
private theorem b142 : ClosedState 218 (0x10000000512000040000000200000000000000000, 0x2000000000000800000000021fff510000000000000000000000000) := (k 6 8 0x16b5663ef7147979134ee3f152c25d4b5cde1617a8930a2dec35715e51cb71789f2bcfb73898ab4dc51a149493a42dd4448a35cd863f27)
set_option maxHeartbeats 0 in
private theorem b143 : ClosedState 218 (0x512000040000000200000000000000000, 0x2000000000000810000000021fff510000000000000000000000000) := (k 6 8 0x23ef720e8fc842be722acb74e86513e4ba75822dc388f52177350e727d488c106542c748398212635b0c857327)
set_option maxHeartbeats 0 in
private theorem b144 : ClosedState 218 (0x800000000512000040000000004000000000000000, 0x2000000000000000000000021fff510000000200000000000000000) := (k 5 9 0x2ae3ef704d9577b31c52e8a63abe5e31e471528a96838cb712514594afa2c56c21eca2abe7327)
set_option maxHeartbeats 0 in
private theorem b145 : ClosedState 218 (0x512000040000000004000000000000000, 0x2000000000000800000000021fff510000000200000000000000000) := (k 6 10 0x2776b5663ef714797c544d8b385d0e6ba912bab90b9ae913a2e750a44e7216ea2a74890bd1088fd754530ae6c327)
set_option maxHeartbeats 0 in
private theorem b146 : ClosedState 218 (0x512000040000000000000000000000000, 0x2000000000000000000000021fff510000000204000000000000000) := (k 6 11 0x16b5463ef70f78fa5f15062aac2698ab74e8af2dc4e8898b69dabaf5121264ea9e852c22750a610af468654e8af11342eae8fa76ea23eb9dd50a495c81c556bd10ab92dd2327)
set_option maxHeartbeats 0 in
private theorem b147 : ClosedState 218 (0x5000502000040100000000000000000000000, 0x2000000000000000000000011fff510000000000000000000000000) := (k 6 10 0x10b18c93a3ca69173f03ea5e764393fb88cf56497c2cd32dca633c40d54a39a65bcfccb610c72be1669afca594d51cc647855ac67f07)
set_option maxHeartbeats 0 in
private theorem b148 : ClosedState 218 (0x1005000502000040010000000000000000000000, 0x2000000000000000000000011fff510100000000000000000000000) := (k 5 7 0x7fcec9d93b499fe530299c452996c249e0e690d32cb276589b195afd867659)
set_option maxHeartbeats 0 in
private theorem b149 : ClosedState 218 (0x1005000502000040000000000000000000000000, 0x2000000000000000000000011fff510110000000000000000000000) := (k 6 8 0x16614d7a6918b5757a144b214a38af4d3892764ecbd23eba17f3bac869b28e44085ed4eaa42d1b302711276557b89ac867ad4296b2b32c90b1ea83c9cd2a1)
set_option maxHeartbeats 0 in
private theorem b150 : ClosedState 218 (0x5000502000040000000000000000000000000, 0x2000000000000001000000011fff510100000000000000000000000) := (k 3 4 0xb3276bf24e9ba86a1)
set_option maxHeartbeats 0 in
private theorem b151 : ClosedState 218 (0x1000522000040400000000000000000000000, 0x2000000000000000004000011fff510000000000000000000000000) := (k 6 8 0xaf34c67d649897e2447d174488d6c2b927646e6e10ba5abd1b979592e64e49c49b4c0f759678d349a6e7e89)
set_option maxHeartbeats 0 in
private theorem b152 : ClosedState 218 (0x1000522000040000000000000000000000000, 0x2000000000000000004000011fff510400000000000000000000000) := (k 6 10 0x4dc85cbc162af4d9a73f272ad8b146e7e15f0b979dc2dcb0af2a5608b7a485654ac1348b71021a4cb615c8af2162868f5aa94938a1c9e3a14aaf85add128b2161a54a1239cc9d62c7)
set_option maxHeartbeats 0 in
private theorem b153 : ClosedState 218 (0x40000001000502000040040000000000000000000000, 0x2000000000000000004000031fff510000000000000000000000000) := (k 4 9 0x3d672aca52409424e562591a6b9)
set_option maxHeartbeats 0 in
private theorem b154 : ClosedState 218 (0x100000000001000502000040040000000000000000000000, 0x2000000000040000004000031fff510000000000000000000000000) := (k 4 7 0x10a051b2ce59e107639c5625927233d0ab9)
set_option maxHeartbeats 0 in
private theorem b155 : ClosedState 218 (0x1000502000040040000000000000000000000, 0x2000000100040000004000031fff510000000000000000000000000) := (k 6 10 0x59543392c20ba42a7e9209b652caf59c845b3d421c539589644f90b67ae45782ba3c46d36635e84daf41c6fb0b5985ba145ed4c86c748f840972afa1c2d1689)
set_option maxHeartbeats 0 in
private theorem b156 : ClosedState 218 (0x1000502000040000000000000000000000000, 0x2000000000000000004000031fff510040000000000000000000000) := (k 6 8 0x2845b82059eb35095960964598af24c42e734719ea693983d65420c7473fc7fd6529609a4b08cf838852a7392a9a64ec9f4756eb9)
set_option maxHeartbeats 0 in
private theorem b157 : ClosedState 218 (0x204502000040000000100000000000000000, 0x2000000000000000001000011fff510000000000000000000000000) := (k 6 8 0x4d9bc9fb4c6793960a2c5e90b5990b458a30615ea6ed61534daf48ba7ad45e9a64e445cdd6efb05ece6a24fda633c738593f2b69f9cc244fa5addd6f41)
set_option maxHeartbeats 0 in
private theorem b158 : ClosedState 218 (0x204502000040100000000000000000000000, 0x2000000000000000001000011fff510000000100000000000000000) := (k 5 7 0x22c678b74ec944bd39a0dcc8590b418c56251e2bcd342ca6304cf3bd3c3ed6ebf)
set_option maxHeartbeats 0 in
private theorem b159 : ClosedState 218 (0x1000204502000040000000000000000000000000, 0x2000000000000000001000011fff510100000100000000000000000) := (k 6 9 0xcf2741954b4f14afb1a61c4f626ca7c2cd61167da958a9114a0af628c7c4af74f7d8d342cfa13f33ca74f26d6ab1)
set_option maxHeartbeats 0 in
private theorem b160 : ClosedState 218 (0x204502000040000000000000000000000000, 0x2000000000000001001000011fff510100000100000000000000000) := (k 6 8 0x2a62dcef1f2a31124a6928297965505374be7e3ecb59183cd3c1dec234e9e1e536fb02dd85223cad56349)
set_option maxHeartbeats 0 in
private theorem b161 : ClosedState 218 (0x4502000040000000000000000000000000, 0x2000000000000000001200011fff510000000000000000000000000) := (k 6 10 0x42e7222e529124642e7294ac453e4626c8b2b7418fa244967657c92b165e294b33044fa245654ac5092d6d2e6093b2ae7ed301273f48db6522c4f213e6144a6e3ef7)
set_option maxHeartbeats 0 in
private theorem b162 : ClosedState 218 (0x8008000502000048000000000000000000000000, 0x2000000000000000001004011fff510000000000000000000000000) := (k 6 9 0x22ca52ac1de72bd11134911948bd5acb5aad1b3ee72a1156238ab5a9f61373d4f6b5949631c56b28f1b25afb9cac41ed653e9f617349d2d1b4f9411f6458fbb198d7ab9)
set_option maxHeartbeats 0 in
private theorem b163 : ClosedState 218 (0x8000502000048000000000000000000000000, 0x2000000000000008001004011fff510000000000000000000000000) := (k 6 8 0xa52c424b614b8b524a9152da44590b92cc49c813f0bc7ce64a5d69f0717245a5a6156658451cf74f919452162a6afc2d3e55ce60f5d)
set_option maxHeartbeats 0 in
private theorem b164 : ClosedState 218 (0x2502000048000000000000000000000000, 0x2000000000000000009004011fff510000000000000000000000000) := (k 3 3 0x2735b26f5d)
set_option maxHeartbeats 0 in
private theorem b165 : ClosedState 218 (0x50200004c000000000000000000000000, 0x2000000000000000009006011fff510000000000000000000000000) := (k 6 10 0x44450a6e5265f1d15692c8c08758e66722057251c4fe9e3ed7f23a4c54508810f75d5c85f106459b5561294e67e810f62723495f6191d741ee9e1ddf648cf55ad25621539c8bf51c6ba4bed4b1b)
set_option maxHeartbeats 0 in
private theorem b166 : ClosedState 218 (0x502000048000000000000000000000000, 0x2000000000000000009006011fff514000000000000000000000000) := (k 4 5 0x91a8448e7213e5917a34a869315)
set_option maxHeartbeats 0 in
private theorem b167 : ClosedState 218 (0x100000200502000040400000000000000000000000, 0x2000000000000000001004011fff518000000000000000000000000) := (k 6 8 0x1394d9174f19e97bec588b70fb2ca6d9e26c8b25afb0e74144a444f8a112eb17d8d33488b2a22dbed4144d5c1513599e912c4b2039a8a6cd308b4dadd12b5)
set_option maxHeartbeats 0 in
private theorem b168 : ClosedState 218 (0x100000000502000040400000000000000000000000, 0x2000000000000000001204011fff518000000000000000000000000) := (k 6 8 0x4f96b231139683ead64634c9fa4496dbd5634c48e5afb7fc541571f50497a83573e8a122516157232c3154742c32347a256af7)
set_option maxHeartbeats 0 in
private theorem b169 : ClosedState 218 (0x8000000502000040500000000000000000000000, 0x2000000000000100001004011fff518000000000000000000000000) := (k 5 8 0x15f413ec46c46eba8b9c9270891aa2c9396634d12299f682156d346c46cee83c9e4a91)
set_option maxHeartbeats 0 in
private theorem b170 : ClosedState 218 (0x9000000502000040440000000000000000000000, 0x2000000000000100001004011fff518100000000000000000000000) := (k 5 7 0x1ec69a4e6b0714dac426cfe58d153587f508d3157072c28d93791a6d625908f938ff8aa3689)
set_option maxHeartbeats 0 in
private theorem b171 : ClosedState 218 (0x9000000502000040400000000000000000000000, 0x2000000000000100001004011fff518140000000000000000000000) := (k 6 9 0x12320e91b4bdd1b07bd6d365586799e3649d2515653d258da447fbdaae7d0a13f84ea844f9564d488419423fd05128b)
set_option maxHeartbeats 0 in
private theorem b172 : ClosedState 218 (0x8000000502000040400000000000000000000000, 0x2000000000000101001004011fff518100000000000000000000000) := (k 5 7 0x60d3ca7c75410b58e88dd051da88ff0e247c6d618a88ebdc102b5a9c9ed289)
set_option maxHeartbeats 0 in
private theorem b173 : ClosedState 218 (0x8000502000040400000000000000000000000, 0x2000000000000108001004011fff518000000000000000000000000) := (k 6 9 0x14350441d232528213e27e828b11eb5b4a241bd2e113410478736983c9522b92d22464a41cfa07f59a6d0711e8912e699072c9127b5a836d1c50d9483ae4284f61fe825aa251739)
set_option maxHeartbeats 0 in
private theorem b174 : ClosedState 218 (0x502000040400000000000000000000000, 0x2000000000000108009004011fff518000000000000000000000000) := (k 5 7 0x8f8d3113518ebdc9d8915c8448a683106b524a859b6731b)
set_option maxHeartbeats 0 in
private theorem b175 : ClosedState 218 (0x100000000502000040000000000000000000000000, 0x2000000000000000001004011fff518400000000000000000000000) := (k 6 8 0x8ddec26d9e0ee8d5ba448f92d7f89107fcb63e7d7b85bdee37411562adee1648915624489b6a6e36b5)
set_option maxHeartbeats 0 in
private theorem b176 : ClosedState 218 (0x502000040040000000000000000000000, 0x2000000000000100001004011fff518400000000000000000000000) := (k 5 7 0x93a8c4087f49cf6a116d1432540a943f94241d729f09a26cd6ab)
set_option maxHeartbeats 0 in
private theorem b177 : ClosedState 218 (0x502000040000000000000000000000000, 0x2000000000000100001004011fff518440000000000000000000000) := (k 6 8 0x5cd149385cc9e8b5d09225d2251a0416ea31fc4d9ea91408a596b5b85f55c9c49e8b1baea2c45a7241c83a8d721368b8d83fcf369129509fca591141ca64e529369692d31140a45ef25)
set_option maxHeartbeats 0 in
private theorem b178 : ClosedState 218 (0x48000132000040000000000000000000000000, 0x2000000000000000000000401fff410000000000000000000000000) := (k 6 9 0x53caf246ab2462f423cb4a925dbaac68ec70638b73fdbe8627663dbe6e2d76f28a93a7c749ea6f0b)
set_option maxHeartbeats 0 in
private theorem b179 : ClosedState 218 (0x40008000132000040000000000000000000000000, 0x2000000000000000040000401fff410000000000000000000000000) := (k 6 8 0x5ac2e527650af24d1b49051d5d0a09d3fd3d2605f46d744690b3108ed3ee627279aba055eb706e5e4d69d8c72350a2a4c149844ad27913a1c48540a355ea5)
set_option maxHeartbeats 0 in
private theorem b180 : ClosedState 218 (0x8040132000040000000000000000000000000, 0x2000000000000040040000401fff410000000000000000000000000) := (k 6 8 0x9eaf42938938aac2f68260ae4579692eb415eb1c558558b9b2cfd2618e1f69e6f4fca091a8f5e93d27a9fc8c5592638d055f61)
set_option maxHeartbeats 0 in
private theorem b181 : ClosedState 218 (0x8400132000040000000000000000000000000, 0x2000000000000040040040401fff410000000000000000000000000) := (k 6 8 0xbd0ba91ac45a67a19479b2a142e6d26089bda6ca50c5a53b3dbaa542c4aba482acf349ae899aaea2c529ea18c72743ca14c19e8639e692a5)
set_option maxHeartbeats 0 in
private theorem b182 : ClosedState 218 (0x8000132000040000000000000000000000000, 0x2000000000000040040440401fff410000000000000000000000000) := (k 6 7 0xb12f58e4dc58b1eca850b79b8af55a544fe92274b0a4e5e274c7a38ab31e2e53d2f15663abe16a5)
set_option maxHeartbeats 0 in
private theorem b183 : ClosedState 218 (0xc0132000040000000000000000000000000, 0x2000000000000000008000401fff410000000000000000000000000) := (k 4 5 0x9ea8628b559fc8428e7e4fd8f23)
set_option maxHeartbeats 0 in
private theorem b184 : ClosedState 218 (0x8200040132000040000000000000000000000000, 0x2000000000000000008080401fff410000000000000000000000000) := (k 6 9 0x26e22af28ebd29457d5eab2830d2224454b45182444cb24d6255852b14d3bf8c1222ab2f4c211169ddcacd7d5f61)
set_option maxHeartbeats 0 in
private theorem b185 : ClosedState 218 (0x200040132000040000000000000000000000000, 0x2000000000000008008080401fff410000000000000000000000000) := (k 6 11 0x1612aa4d8cbb085b97a9b052a2d976147dbc22d6e445375f17b0bd4d9562716e2790d166385e9435ba2c54b1d1e18eb104990cc612a4345adcfe071b3a0440d7d5f4f)
set_option maxHeartbeats 0 in
private theorem b186 : ClosedState 218 (0x40132000040000000000000000000000000, 0x2000000000000000208080401fff410000000000000000000000000) := (k 5 8 0xab8a3d5d8e51cc485dba95160c3428cc7a387312139abc19552a349d867f23)
set_option maxHeartbeats 0 in
private theorem b187 : ClosedState 218 (0x132000040000000000000000000000000, 0x2000000000000000008040401fff410000000000000000000000000) := (k 6 12 0x8f5ba7445cdc9fa6f1127e294b9a635516260d962e2944deca512cabe9949e899d4499d0e5e55c33c14a8b35d7ec2bd9bd563a1966512fb9832a95964beaf55a295550c4dcdca2c2e5b21)
set_option maxHeartbeats 0 in
private theorem b188 : ClosedState 218 (0x240000112000040002000000000000000000000, 0x2000000000000000000000421fff410000000000000000000000000) := (k 6 9 0x4455d1a66b0bacc469d3d7a638491c4935ba441d4ca254c21bd6b06ab7a69153de221bc9b3d41bed65bd347bc441fa9aae8f51e8639bccb8938aa448d2a5896ed1)
set_option maxHeartbeats 0 in
private theorem b189 : ClosedState 218 (0x200000112000240002000000000000000000000, 0x2000000000000000040000421fff410000000000000000000000000) := (k 6 8 0x13f8ebdd1523a8a9156595f8101dd2a58a062b492420b0d9e47278abd457e3a2f4a1c7457e72102c52c53f459392713d40c5e2b11)
set_option maxHeartbeats 0 in
private theorem b190 : ClosedState 218 (0x10200000112000040002000000000000000000000, 0x2000000000000000040000421fff610000000000000000000000000) := (k 6 8 0x47c0f2814e922216f59e87a8bad7efe07e9f1ef679bc468b2724ea193a222a93a9273584f62e93c4462bd4316c25864e7ac7d0315)
set_option maxHeartbeats 0 in
private theorem b191 : ClosedState 218 (0x200000112000040002000000000000000000000, 0x2000000000000010040000421fff610000000000000000000000000) := (k 6 9 0x3d51f2a69e8a8c468a08ba2c463b2709b8f91d09fa2c9e22f70a97a8444ca5e8bd37c75ee2baf59388fa7406551986c33f2aa4b8478e29b40abe2b23)
set_option maxHeartbeats 0 in
private theorem b192 : ClosedState 218 (0x10008000116000040002000000000000000000000, 0x2000000000000000200000421fff410000000000000000000000000) := (k 6 8 0x16ca32545ad2338a74345454a88ba17450d138b1d3a810c1c44ea47d26358889d4a7a4c639af2a3446f0df6709337a5cd291)
set_option maxHeartbeats 0 in
private theorem b193 : ClosedState 218 (0x50008000112000040002000000000000000000000, 0x2000000000000000200000425fff410000000000000000000000000) := (k 5 7 0x10b0f73bc4c5487121527654b4329675cc54c4cea17248d947e27f1327e5ad3f370af16d3d1b11)
set_option maxHeartbeats 0 in
private theorem b194 : ClosedState 218 (0x10008000112000040002000000000000000000000, 0x2000000000000040200000425fff410000000000000000000000000) := (k 6 7 0x584526ea5a491b2a148887d428a3222914acb4194de3894322cc70faa3b08a1aa4a331c3e838d3cca4da462315)
set_option maxHeartbeats 0 in
private theorem b195 : ClosedState 218 (0x8000112000140002000000000000000000000, 0x2000000000000010200000421fff410000000000000000000000000) := (k 6 8 0x11d06ba2d7c4468a9eda44f4a2c76c22ca9ec2e722de53d274588cdc1eb3d3588bcf51d49c8c4a9233890b9c8a5256232d)
set_option maxHeartbeats 0 in
private theorem b196 : ClosedState 218 (0x8000112000040002000000000000000000000, 0x2000000000000010200000421fff510000000000000000000000000) := (k 6 9 0x37a4c752be3d66e969f485a6e9186387b8fc639af2a9196888d748145d3c1c485a5829749a7d144aa7242d0b3db487a97d4e4859ea4e4717)
set_option maxHeartbeats 0 in
private theorem b197 : ClosedState 218 (0x11a000040002000000000000000000000, 0x2000000000000000208000421fff410000000000000000000000000) := (k 6 8 0x2be8fcdc4565e8f896a972f47d174f22a4c6262463e25f4523ea295157e2a913e848d8a8122745152c70658a9a64da44df41)
set_option maxHeartbeats 0 in
private theorem b198 : ClosedState 218 (0x1000112000040002000000000000000000000, 0x2000000000000000208000429fff410000000000000000000000000) := (k 6 9 0x8fcdc2bd2a48838b1c244d640946d228c2fd52c734cca0f51eaa43d4fab113f91a1469d3424d520ca7d58ce6ab17)
set_option maxHeartbeats 0 in
private theorem b199 : ClosedState 218 (0x112000040002000000000000000000000, 0x2000000000000000209000429fff410000000000000000000000000) := (k 6 10 0x4fd1142c24e7f232464586998e5867f23093548a1a4c7e15e934b8ad926f540cbc1f5471fa08d31b40e29354b1c9793f91a8c28e466b14b15f57d065e1c458e829fc4447efb3991a062f15)
set_option maxHeartbeats 0 in
private theorem b200 : ClosedState 218 (0x112000340010000000000000000000000, 0x2000000000000000000000421fff410002000000000000000000000) := (k 5 7 0x5193656c7b2fcfc26d1d818a29944ba165a7f085a151d5164e28a6522285a165a9f)
set_option maxHeartbeats 0 in
private theorem b201 : ClosedState 218 (0x112000240010000000000000000000000, 0x2000000000000000000000421fff510002000000000000000000000) := (k 6 8 0x85c9c8ac8caa927a293f53c4fc9e2b3307f4d827915c8a6cf224f4528b15468af15544a7c4cd5e205113fa6ca64f5394545362ac89e48aa349994590d54fb17)
set_option maxHeartbeats 0 in
private theorem b202 : ClosedState 218 (0x2112000240080000000000000000000000, 0x2000000000000000000000421fff410012000000000000000000000) := (k 5 8 0x4a44ceab2109ba7caf4a82dd5c4dd3e917a84487d4ea7cafa2c9c2533d93a6e5be672d)
set_option maxHeartbeats 0 in
private theorem b203 : ClosedState 218 (0x112000240080000000000000000000000, 0x2000000000000000000002421fff410012000000000000000000000) := (k 6 7 0x90ccd232424862e45c4c62f030de2751e4cc934fc9ed68b08b90a7aa453e22c99a3c8ba4c45e8a7a9332e5458aa2552cb)
set_option maxHeartbeats 0 in
private theorem b204 : ClosedState 218 (0x112000240400080000000000000000000, 0x2000000000000000000000421fff410092000000000000000000000) := (k 6 8 0xa922447515378f511715b0a749192d456670d0f5be87b0653fa929b91a220ca7accc8b12e489f423a7593b452737)
set_option maxHeartbeats 0 in
private theorem b205 : ClosedState 218 (0x112000240000080000000000000000000, 0x2000000000000000000000421fff410492000000000000000000000) := (k 6 10 0x68916c124642e2e0754193432e2e45995820818a85341116081bed162e17da29118ec9c1750315999958aa921a2751221442ccc1129d3d90a6f09d3d9f502af)
set_option maxHeartbeats 0 in
private theorem b206 : ClosedState 218 (0x112000240000000000000000000000000, 0x2000000000000000000000421fff410092080000000000000000000) := (k 6 10 0x954548aafc4cc8b4b93321a9b22a24699c35374f379175f93322290bd41bd2724f4b99c551ea913a4561a0968b8de9d25b0d44893d05174cd72af)
set_option maxHeartbeats 0 in
private theorem b207 : ClosedState 218 (0x112000140800000000000000000000000, 0x2000000000000000000000421fff610002000000000000000000000) := (k 5 7 0x18a9f08d9195126e5aa50255122358a9b5b8468c1aac7488ae65450b35cb54b03)
set_option maxHeartbeats 0 in
private theorem b208 : ClosedState 218 (0x80112000040800000000000000000000000, 0x2000000000000000000000421fff710002000000000000000000000) := (k 6 8 0x1522a69685b1c31eb624c498a53dabca3a5c549487124cb6aa2a32eaa6d2cd652d372965354b9ba4e164c5412462dea69fca427f31ba931a0d1430712a695953e7aa2cdd3703)
set_option maxHeartbeats 0 in
private theorem b209 : ClosedState 218 (0x112000040800000000000000000000000, 0x2000000000000000000080421fff710002000000000000000000000) := (k 5 7 0x13babd44c7054c8d7a1371f4fbdc4465a94a6e26f119190b2eaa6a6e3f03)
set_option maxHeartbeats 0 in
private theorem b210 : ClosedState 218 (0x40000112000040000008000000000000000000, 0x2000000000000000000000421fff610802000000000000000000000) := (k 6 9 0x48419642a909d598a95788aaa4938c78aa257b4117a2bc5786560a94112a9659534daf4de058e426560a940c1aa995521525d21512bd45ccc4f89b58966294b30a54eaf4446764dac64ed1)
set_option maxHeartbeats 0 in
private theorem b211 : ClosedState 218 (0x112000040000008000000000000000000, 0x2000000000000000040000421fff610802000000000000000000000) := (k 6 9 0x49c16d525cc54938cb8aa7c2bdee22b4b9387ac9c125122249b5497544573155e9bc242f52ab15548b932d3e09dbfa966b32c9b37ccc8893647488bd64ed1)
set_option maxHeartbeats 0 in
private theorem b212 : ClosedState 218 (0x40112000040000000000000000000000000, 0x2000000000000000000000421fff610802008000000000000000000) := (k 5 7 0x53ea22677d9ec4415e6fa08732bc4fa7e16c6157a3c4d93d30a766761)
set_option maxHeartbeats 0 in
private theorem b213 : ClosedState 218 (0x112000040000000000000000000000000, 0x2000000000000000000040421fff610802008000000000000000000) := (k 6 9 0x314d109da739552cf52d2529ea5af52c2aa8aad8423d33b0b463a3055d060d86ab519e8aab065b031365565a3443053f550b368a967af7)
set_option maxHeartbeats 0 in
private theorem b214 : ClosedState 218 (0x400142000040440000100000000000000000, 0x2000000000000000000000411fff410000000000000000000000000) := (k 6 9 0xa52d2a482dc6c54e1375aca544deb250426cadd866f59ba85866f59b2994106a9d2d37b488dc556916681b589b116a95b83901c9d4669716129a6eb355)
set_option maxHeartbeats 0 in
private theorem b215 : ClosedState 218 (0x100000000400102000040440000100100000000000000, 0x2000000000000000000000451fff410000000000000000000000000) := (k 5 6 0xd51e5a4caa5266436e623d0d35927526369b06d0f6aa0fbaaa04caa9)
set_option maxHeartbeats 0 in
private theorem b216 : ClosedState 218 (0x400102000040440000100100000000000000, 0x2000000000100000000000451fff410000000000000000000000000) := (k 6 8 0x4dc6c8d9cc2a31baaa3ca8a92cac344a836dc4a9897d4f2e5fda6aa81152267418688b49cf79b89b14a23c2f12537491164daa63789)
set_option maxHeartbeats 0 in
private theorem b217 : ClosedState 218 (0x400102000040440000100000000000000000, 0x2000000000000000000000451fff410000000000100000000000000) := (k 6 9 0x1233ee6e9b0f65b8486b2655292e26d3724d8423c8618e9746ef6168146d33d8694112f5128249ea3691669bd66ea2dc6105bbee7a81a4f69236a58862cd21bdd671285)
set_option maxHeartbeats 0 in
private theorem b218 : ClosedState 218 (0x10000000102000040440000110000000000000000, 0x2000000000000000000400411fff410000000000000000000000000) := (k 6 8 0x3d92f3d0b659c541d4959edd4868a24351524ce4435154a9c48a88bdf65e5551519e196db099395b55453127aac54526da292cfbac2636fd)
set_option maxHeartbeats 0 in
private theorem b219 : ClosedState 218 (0x100000001020000404c0000100000000000000000, 0x2000000000000000000400411fff410000000010000000000000000) := (k 5 8 0x11b106478730413995d16a90454af471ad1e42e1a22c2493f2b99c9b9ce369b)
set_option maxHeartbeats 0 in
private theorem b220 : ClosedState 218 (0x10000000102000040440000100080000000000000, 0x2000000000000000000400411fff410080000010000000000000000) := (k 6 8 0x7b1cc32d5248d154d92e8f097658ae3db1c3d92e26c7b1fc34599634789b38833a6c4dcce732b8a11ee9b3d8611c40c4634d9251b1b)
set_option maxHeartbeats 0 in
private theorem b221 : ClosedState 218 (0x10000000102000040440000100000000000000000, 0x2000000000000000000400411fff410080000010080000000000000) := (k 6 9 0xf63f47c9c38a6f1b10d8aa5a2065b9380ae9b38abc26cb68f8dd1c24823c7f6146831254f612e47c6cc7434c633c26e1a6388f8d98c125274d9ec4e2c30d07157c6c18c38a35363da3c9723)
set_option maxHeartbeats 0 in
private theorem b222 : ClosedState 218 (0x10000000000102000040440000102000000000000000, 0x2000000000000010000400411fff410000000000000000000000000) := (k 6 8 0xa5c5445e7a31e2b2727a07147d862a4561b2327231e2a0e29b868478de9b1f6a57ec8409267246af4d847a6c2babda64545565e9f82f9bc85fb1b)
set_option maxHeartbeats 0 in
private theorem b223 : ClosedState 218 (0x10000000000102000040440000100000000000000000, 0x2000000000000010000400411fff410000000002000000000000000) := (k 6 9 0x65c547108ba59f6fd123318de9b13d4d90a11b4dc54e22369ba6dfa2841f73f479554353d3aa6ea612afd0de9b9795c4b89e8639c92415c7211f15259c536b1)
set_option maxHeartbeats 0 in
private theorem b224 : ClosedState 218 (0x400001000000102000040440000100000010000000000, 0x2000000000010010000400411fff410000000000000000000000000) := (k 4 6 0x24e5715e2dcae0de572dc6c4bbfc22e4ec7)
set_option maxHeartbeats 0 in
private theorem b225 : ClosedState 218 (0x400001000000102000040440000100000000000000000, 0x2000000000010010000400411fff410000000000000010000000000) := (k 6 10 0x1370f71b2dc46bfc3da944f447d27a3a366f2b8714686f42c8da4e22f472b71b3795c36847a369b38a37123904d886361362126891a6c720d38d9fe8d8a8329372ccfe5ab1)
set_option maxHeartbeats 0 in
private theorem b226 : ClosedState 218 (0x400000000000102000040440000100000000000000000, 0x2000000000010011000400411fff410000000000000000000000000) := (k 6 8 0x162b4c847f94b90c2449c7dc86d26518e91a3e908ff84cb4b481cd271231245ed3512c3498a8652a64871369969c4a4814726d2712392aa8494642fd)
set_option maxHeartbeats 0 in
private theorem b227 : ClosedState 218 (0x102000040440000100100000000000000, 0x2000000000410010000400411fff410000000000000000000000000) := (k 5 7 0x2930d2a24cc8dcec58c8e931524ea4ac2243435544692a46e5f492a7132d)
set_option maxHeartbeats 0 in
private theorem b228 : ClosedState 218 (0x102000040440000100000000000000000, 0x2000000000410010000400411fff410000000000100000000000000) := (k 6 9 0x1172d12e28c25491496267a13d526c7230de424f72796891c548acf425e121f4b154cb6c249090da67a0f6589379093731e4f695265a85)
set_option maxHeartbeats 0 in
private theorem b229 : ClosedState 218 (0x1020000c0441000800000000000000000, 0x2000000000000000000000411fff410000000100000000000000000) := (k 4 5 0x411026524e196364fd3d07)
set_option maxHeartbeats 0 in
private theorem b230 : ClosedState 218 (0x102000040441000800000000000000000, 0x2000000000000000000000411fff490000000100000000000000000) := (k 6 9 0xcb20d3c3ebd50708d398445566540a5c2d90729516246f5659367f0dab28889b49a23446ac4b22941c91d409b4ca0b12e88a2768bc460e430554831d409b4154458ea94e26b)
set_option maxHeartbeats 0 in
private theorem b231 : ClosedState 218 (0x102000040441020000000000000000000, 0x2000000000000000000000411fff410000000900000000000000000) := (k 5 8 0xb10de7d1fc0fd889d4ce4fc730755dce71b2acba9712e45838c34fea5)
set_option maxHeartbeats 0 in
private theorem b232 : ClosedState 218 (0x102000040441000000000000000000000, 0x2000000000000000000000411fff410000020900000000000000000) := (k 6 8 0xab22cbf116a10c74b883a448d20e1bc88a7cd6975584bc5507088cdd3e283655bb3d167d0754b89717e6b1fcce1221ac1c22ceaa55b883a2ce283)
set_option maxHeartbeats 0 in
private theorem b233 : ClosedState 218 (0x1102000040440100000000000000000000, 0x2000000000000000000000411fff410001000100000000000000000) := (k 6 7 0x22c8d98d0b11e42d2e23d36b10f64086d20452564b21948ea05fa1fe40cf47fd947fa06a9d664a7f)
set_option maxHeartbeats 0 in
private theorem b234 : ClosedState 218 (0x1102000040440000000000000000000000, 0x2000000000000000000000411fff410001100100000000000000000) := (k 6 7 0x26c8d0fa4d83dd2d2e7f0aca167a7504691e6b5592e810834f8814b857d568d07b4b88155c9d1e0968f1748d24a2e9f536b1)
set_option maxHeartbeats 0 in
private theorem b235 : ClosedState 218 (0x10001000000102000040440000000000100000000000, 0x2000000000000000000001411fff410001000100000000000000000) := (k 5 8 0x93a364dd5324e34e367b27d226b24e2462a7f0d38d84db4e2ab1)
set_option maxHeartbeats 0 in
private theorem b236 : ClosedState 218 (0x1000000102000040440000000000100000000000, 0x2000000000010000000001411fff410001000100000000000000000) := (k 6 8 0x510973fca27f12e24e27f42390ff9f927a9944fea108da38de34c69c9f4249c93e84fe0e66b18e49ea69f9fca29123611f2326e19c8f91c6e7a0cf8dd4c48e4f3f96834dff0708db1a6e2ab1)
set_option maxHeartbeats 0 in
private theorem b237 : ClosedState 218 (0x1000000102000040440000000000000000000000, 0x2000000000000000000001411fff410001000100000100000000000) := (k 6 9 0x9a970f6a10854d92a408af9ec9f11b9b90b49e5a26da7112360aebe9989b1661f14caf41489ac1ec38cb51e2467b4d92734c9bac8508e32d45622b1)
set_option maxHeartbeats 0 in
private theorem b238 : ClosedState 218 (0x102000040440000000000000000000000, 0x2000000000000001000001411fff410001000100000000000000000) := (k 6 8 0x38b3c8e9fa7f0c4c6c48eeb0d2c27ec56b2910b2c54ba161468839ea7b93a3c1d52e51c27aeb233da6c92b1)
set_option maxHeartbeats 0 in
private theorem b239 : ClosedState 218 (0x40102000240500000000000000000000000, 0x2000000000000000000000411fff410040000000000000000000000) := (k 6 9 0x92c0c8b96324aacd367e49517b49b445cee2255e24d42fd08b32e2e1564f17c2a51aa0adc23488d07123128dc0a3e7f330b12ca1d63a29aa84bac54321)
set_option maxHeartbeats 0 in
private theorem b240 : ClosedState 218 (0x10000040102000240400000100000000000000000, 0x2000000000000000000000411fff410140000000000000000000000) := (k 6 8 0x13313f2ff2799d25030afc7cfe2b33f99899cfec29d0814d87f3887f4e9172d8389fcfd39c3445c54cfe671b)
set_option maxHeartbeats 0 in
private theorem b241 : ClosedState 218 (0x400000040102000240400000100000000000000000, 0x2000000000000010000000411fff410140000000000000000000000) := (k 5 8 0x4b5232ef332747e8b147d4f4fd1799c6c45d1a46d3eff)
set_option maxHeartbeats 0 in
private theorem b242 : ClosedState 218 (0x40102000240400000100000000000000000, 0x2000000000000410000000411fff410140000000000000000000000) := (k 6 8 0x424a484f9852b33095389833b13304a7dbb87d58d1c4f88d9fe752b91b1179cbfce609f284d22547d94908c67e90db483496229aa84eb0413e358bce54359)
set_option maxHeartbeats 0 in
private theorem b243 : ClosedState 218 (0x40102000240401000000000000000000000, 0x2000000000000000000000411fff410140000100000000000000000) := (k 6 9 0x8d1064790c24d4232c8f4687fc5ed26d143210718e89313a1acfa97a08ba9f50d1feba8933f968ff05d3ba754214d7fd2460cfd1a1a43896136a4c86941236fe5048ba59ad1f33)
set_option maxHeartbeats 0 in
private theorem b244 : ClosedState 218 (0x40102000240400000000000000000000000, 0x2000000000000000000000411fff410141000100000000000000000) := (k 6 10 0x514a91a9f0b4a6e2e137497d89d24c9ca6ce21a42be67093eac47d83fc5c1fc458b8fa499c840aad1b2ca27699c84485333bcfeb21fe92ff3488d9234cdff49099bfd263fc5e12a1)
set_option maxHeartbeats 0 in
private theorem b245 : ClosedState 218 (0x4000102000240500002000000000000000000, 0x2000000000000000000040411fff410040000000000000000000000) := (k 5 7 0x26ebf0fa082914ccbf2327e5f88d2427e9955e7b08d228d14290b1249f91a50bf4ca97)
set_option maxHeartbeats 0 in
private theorem b246 : ClosedState 218 (0x4000102000240500040000000000000000000, 0x2000000000000000000040411fff410040002000000000000000000) := (k 5 8 0x17e5ba444592e359062625f1fe973b95337cccb888f2c6b321)
set_option maxHeartbeats 0 in
private theorem b247 : ClosedState 218 (0x4000102000240500000000000000000000000, 0x2000000000000000000040411fff410040042000000000000000000) := (k 6 9 0x27eab1612fd2e1ec2351e6d2421fe8d99a5c0e6956897c0ff4bccd1a45559ac212b4a668d245562d299a3491109b4922194258c68d99a152eb1)
set_option maxHeartbeats 0 in
private theorem b248 : ClosedState 218 (0x4000102000240401000000000000000000000, 0x2000000000000000000040411fff410140000000000000000000000) := (k 6 12 0xd68ea3c23cd24e9621699fa4533888d49881ff71444ca771f4ba11a6b4786b4885fe9a20ecaff069479712ed1e429709b9f88310620d1a655886511e8d3589fa3c47cdc9fbfd266d)
set_option maxHeartbeats 0 in
private theorem b249 : ClosedState 218 (0x4001102000240400000000000000000000000, 0x2000000000000000000040411fff410141000000000000000000000) := (k 5 7 0x1cc611234fa1455a3420cc60ee9f6884dcb4fa5ac7d3451ab104cdff4d1ff59908971fea6a1)
set_option maxHeartbeats 0 in
private theorem b250 : ClosedState 218 (0x4000102000240400000000000000000000000, 0x2000000000000000000041411fff410141000000000000000000000) := (k 6 9 0x4bac44aa82912068d88dc0e4629647d4e0e46c22d3b214ba844884fa44a13f92d5a5622ac25dfea120eb13489d2440935524268da4cab110720e6990a86b251caca8e9748c25d2350923489a68339)
set_option maxHeartbeats 0 in
private theorem b251 : ClosedState 218 (0x1000106000240400000000000000000000000, 0x2000000000000000004040411fff410040000000000000000000000) := (k 5 9 0x574cb09046d3e8999a121a484a86ba27c2369f44b46ab591525088968a1365)
set_option maxHeartbeats 0 in
private theorem b252 : ClosedState 218 (0x106000240400000000000000000000000, 0x2000000000000000005040411fff410040000000000000000000000) := (k 6 8 0x4e5030ab282506bb3784c8c9e88f13948aaeca2d268d2454d76221a5091394ea2683271129c93f08946d266609f44cf539688fd13d2928da6cdc9cc8e131b)
set_option maxHeartbeats 0 in
private theorem b253 : ClosedState 218 (0x4000000000102000240400000040000000000000000, 0x2000000000000000004040415fff410040000000000000000000000) := (k 6 9 0xb10a63e89f6089f689a43d92e23a979987b2d8ab474da2e6ab7eae45de1a4e43ee3613e5b8bcf4ca47d3111b4fa173d09cd6541bbc34520fb1493e8e4b124d348dad299dc65a89)
set_option maxHeartbeats 0 in
private theorem b254 : ClosedState 218 (0x4000000000102000240401000000004000000000000, 0x2000000000000000004040415fff410040000040000000000000000) := (k 5 8 0x9088faa690cce9a12733236fbb8cb44b8499b4e31d)
set_option maxHeartbeats 0 in
private theorem b255 : ClosedState 218 (0x4000000000102000240400000100004000000000000, 0x2000000000000000004040415fff410041000040000000000000000) := (k 6 8 0x24cf49e8fb24ed1968fdb29172433d0ff90cb69b6905b3f62e4ccd111b2d9fb17a6ce446e6227e421f73f117bbce61a30499ce67b59)
set_option maxHeartbeats 0 in
private theorem b256 : ClosedState 218 (0x4000000000102000240400000000004000000000000, 0x2000000000000000004040415fff410041000140000000000000000) := (k 6 8 0x7ec841f5425894d34ce48fa620f69390890d348b9267a09d236c235242626ea4907b1429749bf63ab9)
set_option maxHeartbeats 0 in
private theorem b257 : ClosedState 218 (0x4000000000102000240400004000000000000000000, 0x2000000000000000004040415fff410040000040004000000000000) := (k 5 7 0x102d11a4308ab9192e284f6b9045add3a11a491c4469bd5e0f69d1253e89)
set_option maxHeartbeats 0 in
private theorem b258 : ClosedState 218 (0x4000000000102000240400000000000000000000000, 0x2000000000000000004040415fff410040004040004000000000000) := (k 6 9 0x25d635923a126c138815733a6cb4faa908d3d88d05b2fa4c4ea3e46b904fd64521f721504a09ce1a23456497248a67a027d5337cccfb24d365a89)
set_option maxHeartbeats 0 in
private theorem b259 : ClosedState 218 (0x400000000000102000240400004000000000000000000, 0x2000000000004000004040415fff410040000000000000000000000) := (k 5 8 0x21a633446897225ad19b8c186da43061242491cb5127f27a96a445ca72224e227a512258321)
set_option maxHeartbeats 0 in
private theorem b260 : ClosedState 218 (0x40000000000000102000240400004000000000000000000, 0x2000000000404000004040415fff410040000000000000000000000) := (k 6 9 0x93a373d112608fe34491d250924cb559123112329431b9e909236890d146d23489a65b4d2d246d7246d27849091a42a7694ea265a2631b7ed0407b3fa844f942c184885068d5d33c492450bf5731d)
set_option maxHeartbeats 0 in
private theorem b261 : ClosedState 218 (0x102000240400004000000000000000000, 0x2000000040404000004040415fff410040000000000000000000000) := (k 6 9 0x47c8dcc4123274ce2e45e461a25b172235a237ccc50a46373d312424a21133323e9134909b886942489a0cb43483fa844b53e50b061216c493f5731d)
set_option maxHeartbeats 0 in
private theorem b262 : ClosedState 218 (0x400000000000102000240400000040000000000000000, 0x2000000000004000004040415fff410040004000000000000000000) := (k 6 11 0x891fa84c344f6ae7e88bcf51d0b916e7b2727a98c2444a3afdb49943490d236734485ccf4849fb0d14d041963a3444896448ae67a8d21a436d20d1b4a25093f868a25232d)
set_option maxHeartbeats 0 in
private theorem b263 : ClosedState 218 (0x102000240400000040000000000000000, 0x2000000000404000004040415fff410040004000000000000000000) := (k 6 8 0x1a27fcf4476130d1714467a2e63a29b3d13f5cc76d2650a989714ae44c63691a267b410b22c4d124468da67227c3e8c6b1346125a5334248fa374d2a68dd05132d)
set_option maxHeartbeats 0 in
private theorem b264 : ClosedState 218 (0x102000240400000000000000000000000, 0x2000000000004000004040415fff410040004040000000000000000) := (k 6 7 0x90977a09c42a6d246c74485122369f60cf447c4fd3732c8512fd04d9f562244c15490d282912d284c85132d)
set_option maxHeartbeats 0 in
private theorem b265 : ClosedState 218 (0x122000048400000000000000000000000, 0x2000000000000000000000411fff610040000000000000000000000) := (k 6 11 0x224586922bc8344c5412e7b5897208950a3c19489b7822d1e7e973188ad240fe2a8938c9c28445a9512fd052c9d5f0b03b840a94ca6b23a5286f8aa251e0fa97245561dc479b418d1e9722506a9)
set_option maxHeartbeats 0 in
private theorem b266 : ClosedState 218 (0x1000122000040408000100000000000000000, 0x2000000000000000000000411fff618040000000000000000000000) := (k 6 8 0xa69951515b4fe5a4f56927f2d32d947e8ca23a65184b2a9a29b494d0a69224e97aca4c4a5cbee6650b74991b4d8a6b355)
set_option maxHeartbeats 0 in
private theorem b267 : ClosedState 218 (0x122000040408000100000000000000000, 0x2000000000000000001000411fff618040000000000000000000000) := (k 6 10 0xa54540de42a6ef63b87345c6c4ce2a1fa99c56c229afd8dcfc8dad22372f7ec5c2169796eae47448e7f419981c65f5917d97d05fb0d)
set_option maxHeartbeats 0 in
private theorem b268 : ClosedState 218 (0x122000040508000000000000000000000, 0x2000000000000000000000411fff618040000100000000000000000) := (k 6 8 0x929fa1fa99c951b3f03f67e838a8234fd9fc54a74f116b092353e2e07b40a2249bf67e6511a3d89fbf526bf)
set_option maxHeartbeats 0 in
private theorem b269 : ClosedState 218 (0x122000040408000000000000000000000, 0x2000000000000000000000411fff618140000100000000000000000) := (k 6 9 0x14912b0909b8488da4b3c84c343488d0ee4967e9b84ac43e897478cf45838a04389d53613f32a9f6f24a8a8c11c4ea1c53b3321b0b4193f0a586865b0a3c1950d9fa6d26a9)
set_option maxHeartbeats 0 in
private theorem b270 : ClosedState 218 (0x8000000162000040400008000000000000000000, 0x2000000000000000000000411fff618048000000000000000000000) := (k 5 9 0x14734922ab1362c94132aa456446c46664cc455368e6b14926d52cf0835ca4c5494289)
set_option maxHeartbeats 0 in
private theorem b271 : ClosedState 218 (0x8000000122000040400008000000000000000000, 0x2000000000000000000000451fff618048000000000000000000000) := (k 6 10 0x16518c125a8ccd568d16d286368a8b14488ad6467c8c99d1e129b09b3a9413487524248a965a0bdc8ec28d07d46c456512299d062a50448a0c8491b426ca889b4a3a2298cce4aa9)
set_option maxHeartbeats 0 in
private theorem b272 : ClosedState 218 (0x8000122000040400008000000000000000000, 0x2000000000000008000000411fff618048000000000000000000000) := (k 5 6 0x1166b2868e831917498adbc123aac764246c90aae932f)
set_option maxHeartbeats 0 in
private theorem b273 : ClosedState 218 (0x200000122000040400008000000000000000000, 0x2000000000000008008000411fff618048000000000000000000000) := (k 5 11 0x7e88b54eff4708549afc12165d84bf54936a592a2ac93225fb2f152ff)
set_option maxHeartbeats 0 in
private theorem b274 : ClosedState 218 (0x122000040400008000000000000000000, 0x2000000000000008208000411fff618048000000000000000000000) := (k 6 8 0x899fe3f41ff6554c865e77049c865e242a967a2c55d090cf50d45362932d5445265e496a32125e09248cb68f7b548136cf45cdc26d52448a3aa4a567cbdfb1b)
set_option maxHeartbeats 0 in
private theorem b275 : ClosedState 218 (0x8000000122000040400000200000000000000000, 0x2000000000000000000000411fff618048008000000000000000000) := (k 5 7 0x1421425f49b2c4959e44832a3c32b3d529b0999dc4f23cea1dc5c97d26ab)
set_option maxHeartbeats 0 in
private theorem b276 : ClosedState 218 (0x200000122000040400000200000000000000000, 0x2000000000000008000000411fff618048008000000000000000000) := (k 6 7 0x294869bc2a4de8f0a14785d23c449522737a6c3b86f17d26ab03bd4e9e0d2a524e32a251e18252d4c6094a44c75feb7)
set_option maxHeartbeats 0 in
private theorem b277 : ClosedState 218 (0x122000040400000200000000000000000, 0x2000000000000008200000411fff618048008000000000000000000) := (k 6 9 0x12f7e9d42dacf848478a9914decf54a6c52531218a09fb4f4793d7f8a50ee4491a2629bbf52132aa59eb70ab2f94753c4e89da790c0e22f13a6c8aaacde28f3114229347a1c551f27)
set_option maxHeartbeats 0 in
private theorem b278 : ClosedState 218 (0x122000040400000000000000000000000, 0x2000000000000000000000411fff618048008200000000000000000) := (k 6 9 0x41837a449d1fa489ad560b744dbc2433fb79ad361722446d5484aafc9f9adfaab11213f92db4fd848c108917ccc6b0a99be5a23ccacf54a6ce71b)
set_option maxHeartbeats 0 in
private theorem b279 : ClosedState 218 (0x102000040c01020000000000000000000, 0x2000000000000000000000431fff610040000000000000000000000) := (k 6 10 0x4243fc943f8da1ee6d195028b892b3e1211233c0cf737a3c196aa5294125aa0d7c4fa837b8a8911fc32a064a5d14a33c3fa943694a61928892962e33cde71)
set_option maxHeartbeats 0 in
private theorem b280 : ClosedState 218 (0x102000040c01000000000000000000000, 0x2000000000000000000000431fff610040020000000000000000000) := (k 6 9 0x3a83a94b2d504d6910da8d23c3a8e21c51223c4494a7105b8a837a74e261998a514b231b4408fe5309d218da619288d0da2265a226831506d46c961283)
set_option maxHeartbeats 0 in
private theorem b281 : ClosedState 218 (0x1102000040c00100000000000000000000, 0x2000000000000000000000431fff610041000000000000000000000) := (k 5 7 0x2be731214bc2c4487325d26fd06737846e7e814b8499248939a6c638f5103a6951acc966e7f)
set_option maxHeartbeats 0 in
private theorem b282 : ClosedState 218 (0x1102000040c00000100000000000000000, 0x2000000000000000000000431fff610041100000000000000000000) := (k 6 8 0x9f12d86a6c478b9a08ff434a20f64dabc4ba7ccb6513e051506eafd3781d3f56530a548d88692a9baf84dce44e8d6a315)
set_option maxHeartbeats 0 in
private theorem b283 : ClosedState 218 (0x1102000040c00000000000000000000000, 0x2000000000000000000000431fff610041100100000000000000000) := (k 6 8 0x11ba6a728d0559a51a4cd6940c945ba5424a8d13b2d59891bdd3e85049a55fa282858585067b1513f7e8a6cfd0399c951ab9)
set_option maxHeartbeats 0 in
private theorem b284 : ClosedState 218 (0x200102000140c00000000000000000000000, 0x2000000000000000000001431fff610041000000000000000000000) := (k 6 9 0xb70671cd6e0974fd55fa890b346896aaa8516e9529513490971ed3e1cd56b915142d2242d3a09baaa149509133a951339)
set_option maxHeartbeats 0 in
private theorem b285 : ClosedState 218 (0x102000140c00000000000000000000000, 0x2000000000000000000201431fff610041000000000000000000000) := (k 5 9 0x1361373f7ea5c1618ed5459d0426ccf6944973030695286b1ed51469fa0b33922536f7)
set_option maxHeartbeats 0 in
private theorem b286 : ClosedState 218 (0x80102000040c00000000000000000000000, 0x2000000000000000000001431fff710041000000000000000000000) := (k 6 8 0x1fb411418dd2463a3631c35c6ca7390d231c4d98e7f9ca845b8d6578f6216af49ae43587fa589b4e848ec6a59ed5e15e9b8d8850afb49446927a8a9fb5908da167a7e85d1c4fd8ad04c289)
set_option maxHeartbeats 0 in
private theorem b287 : ClosedState 218 (0x4000102000040c00000000000000000000000, 0x2000000000000000000081431fff710041000000000000000000000) := (k 6 8 0x11b9fa84a7412822dc7ed06b20a739509a412b55285fa468fd13b0b093818559ac939fa34a640c41a06b713e50bf4c2b9)
set_option maxHeartbeats 0 in
private theorem b288 : ClosedState 218 (0x200000102000040c00000000000000000000000, 0x2000000000000000004081431fff710041000000000000000000000) := (k 6 10 0x3ded246a92591566907f9ca847eae43584e9ad060933d0e68d4da2422259286923f48aa06b75c86b10a216aa2de2a832428aa8211b8ad06924f515aca6d1261)
set_option maxHeartbeats 0 in
private theorem b289 : ClosedState 218 (0x102000040c00000000000000000000000, 0x2000000000000000204081431fff710041000000000000000000000) := (k 5 7 0xf52847e895489a4b918e2467b26dee2a32347c26e468fda6061229b09b48adc234a1a4bf63689)
set_option maxHeartbeats 0 in
private theorem b290 : ClosedState 218 (0x10000000102000040403000000000000000000000, 0x2000000000000000000000431fff610840000000000000000000000) := (k 5 7 0xe229046ef73f4898f4f0ee2289b1621a9de2a0fa9b3a87ed547ec94ca97)
set_option maxHeartbeats 0 in
private theorem b291 : ClosedState 218 (0x10000000102000040502000000000000000000000, 0x2000000000000000000000431fff610841000000000000000000000) := (k 5 8 0x24d5e45c566622b2746d22b703ded32545522456668d)
set_option maxHeartbeats 0 in
private theorem b292 : ClosedState 218 (0x10000000102000040402000000000000000000000, 0x2000000000000000000000431fff610941000000000000000000000) := (k 6 10 0x204299a2b11a24ce4623f253d49fc54a6910e61bd3aa1155495159396e1a2917e858da4610718a9a2117157aa46920e25328414ce2b19c9a412f334d91a22a7a9248b2754309)
set_option maxHeartbeats 0 in
private theorem b293 : ClosedState 218 (0x40000102000040403000000000000000000000, 0x2000000000000010000000431fff610840000000000000000000000) := (k 6 10 0x1119fd3c92831d073f554ca554ea22b490751ae9b3f1ac1c1164a4cc41c6b25266753e848e67550931a48258c94ca97088994309c6660d265093329c64aa5)
set_option maxHeartbeats 0 in
private theorem b294 : ClosedState 218 (0x40000102000040402000000000000000000000, 0x2000000000000010000000431fff610841000000000000000000000) := (k 5 8 0x4cc8e88d2de9a691a20fab16388b0b12cc94d148ce44e92a099a364a650e6429f5622354309)
set_option maxHeartbeats 0 in
private theorem b295 : ClosedState 218 (0x2000102000040402000400000000000000000, 0x2000000000000010040000431fff610840000000000000000000000) := (k 6 8 0x68c9cf715e2be122be4e495ee1eeb1212689d4548af84a4ef66d24e24e6b8d9ee9111e3989f0389b6373f162a6c5d5e27c65cfd2f33)
set_option maxHeartbeats 0 in
private theorem b296 : ClosedState 218 (0x2000102000040403000000000000000000000, 0x2000000000000010040000431fff610840000400000000000000000) := (k 5 7 0x1174948ba4a23a810fab114d548389b8a9eaa11098e9ea2671b0971ac99af69b9fbde4a65)
set_option maxHeartbeats 0 in
private theorem b297 : ClosedState 218 (0x2000102000040402000000000000000000000, 0x2000000000000010040000431fff610841000400000000000000000) := (k 6 8 0x23a2aa509a6929cc9c48491b284aae63ab709f4bc92ac427cd65651558966725a43d64e196d2b1286129b)
set_option maxHeartbeats 0 in
private theorem b298 : ClosedState 218 (0x1102000040402000000000000000000000, 0x2000000000000010042000431fff610840000000000000000000000) := (k 6 7 0x172b49421a369286ea9526211b1ba6bd4344a214c9b5091b2be99cfd1a31d6916959d6463d371e2d3712d2a9d35eb25)
set_option maxHeartbeats 0 in
private theorem b299 : ClosedState 218 (0x200102000040402000000000000000000000, 0x2000000000000010042001431fff610840000000000000000000000) := (k 5 9 0xfd0a1234d34924e0b35142e9a234d658ce4858329adfab918e8b9259f9254b81fd554aa9)
set_option maxHeartbeats 0 in
private theorem b300 : ClosedState 218 (0x102000040402000000000000000000000, 0x2000000000000010042201431fff610840000000000000000000000) := (k 6 9 0x2a454b1c5b832a5d528b13f31cce2a40bf3f5ca4d16fd033b452e126b92a517270658e9274769e23e8ea5c8ea966623a0ca4b94aa988cfc4dc364af7)
set_option maxHeartbeats 0 in
private theorem b301 : ClosedState 218 (0x804000102000040400120000000000000000000, 0x2000000000000000000000431fff610842000000000000000000000) := (k 5 6 0x1bc4522f59117ac9247b92e4859ea90b5a6333a696b1343da3eb309)
set_option maxHeartbeats 0 in
private theorem b302 : ClosedState 218 (0x800000102000040400120000000000000000000, 0x2000000000000000004000431fff610842000000000000000000000) := (k 6 9 0x4b433d1633e9ea91399e90345e9e891038b91b486b211b8bcc521548a9ccc505128b9c92748c90a7b591338ba374d84bd422d12a5)
set_option maxHeartbeats 0 in
private theorem b303 : ClosedState 218 (0x800000102000040400100200000000000000000, 0x2000000000000000000000431fff610842020000000000000000000) := (k 6 9 0x49c46a1633c639169e5294c4b8b91a58e1ec5d25a530a689cf5734f99429a864f54d3f54352a2490a4e11f092258e0a4449529104c6d6897e9753ef5)
set_option maxHeartbeats 0 in
private theorem b304 : ClosedState 218 (0x800000102000040400100000000000000000000, 0x2000000000000000000000431fff610842020200000000000000000) := (k 6 9 0x4b8897e8f50da22994fe9f12e42c22d3ca50baf50ba52a253e8312511232d2c16e070b04b91dfa424fe7b4f9171094e4fe4fc2d8e932a285912b3)
set_option maxHeartbeats 0 in
private theorem b305 : ClosedState 218 (0x2000102000040400100000000000000000000, 0x2000000000000000800000431fff610842000000000000000000000) := (k 6 9 0x4e4950a929c54658f78b025d3f4b2d996ff07b4f867c9d6627c5b6b6998bcf70814bb3d371b13d225262263626649c9c13f154486522526a927214d1aa262a20f09929fd96c7)
set_option maxHeartbeats 0 in
private theorem b306 : ClosedState 218 (0x102000048400100000000000000000000, 0x2000000000000000802000431fff610842000000000000000000000) := (k 6 8 0x319127f0fe9723c2252565a36831121525314a65225964be169312a22b393f819ca2349fe124543f87f99a95128b)
set_option maxHeartbeats 0 in
private theorem b307 : ClosedState 218 (0x102000040400100000000000000000000, 0x2000000000000000802000431fff618842000000000000000000000) := (k 6 9 0x7f1168f2baa3974599bc494ba26cde0bb09089999bc51e42998fe8b47d4c8ea429d8932cd96213891674725d16ff1224971215c839c8a0893d06ae99c5499a96931b)
set_option maxHeartbeats 0 in
private theorem b308 : ClosedState 218 (0x40000102000040400008100000000000000000, 0x2000000000000000000000431fff610842100000000000000000000) := (k 6 9 0x9349594a4a7f1528e8b152a988a924c7246926f22a0ea32aa4a9a426fb484da149528715a4ccc1fc9b42b442e9822d85d6386523c47d950a10a7fa2c4d9bd2a3fcc71370d26663cfe2b09)
set_option maxHeartbeats 0 in
private theorem b309 : ClosedState 218 (0x40000102000040401008000000000000000000, 0x2000000000000000000000431fff610842100100000000000000000) := (k 6 10 0x8f26c8ac244193725222839361a81373f229fc89863d7e7e6b8a89b3a9f4848ba28e91cceaa26ca19828b52899a2c4448b479061ac7f3ed849088b32e7f0726e4a65)
set_option maxHeartbeats 0 in
private theorem b310 : ClosedState 218 (0x40000102000040400008000000000000000000, 0x2000000000000000000000431fff610843100100000000000000000) := (k 6 10 0xd11645887d03f8ff29cfcb21f68325488889fc939364968ce44f88509f358fe952758229685216121a5a16ca136491234d84d926e29d10685929956309)
set_option maxHeartbeats 0 in
private theorem b311 : ClosedState 218 (0x102000140400008000000000000000000, 0x2000000000000000040000431fff610842100000000000000000000) := (k 5 7 0x42a0c8d8852aacc11b92a15668d04f07bded1e6358897c6c81275669b)
set_option maxHeartbeats 0 in
private theorem b312 : ClosedState 218 (0x1102000040400008000000000000000000, 0x2000000000000000040000431fff710842100000000000000000000) := (k 6 10 0xcb1fc58a6c32c9f9fc9fa6ed2512425461a24ab2aa48d99e9b197699f994044d862a23deb27a4a1a0cb63c9e7f4111b18d3ed862a585ea46e7e8d)
set_option maxHeartbeats 0 in
private theorem b313 : ClosedState 218 (0x102000040400008000000000000000000, 0x2000000000000000040001431fff710842100000000000000000000) := (k 6 9 0x9c915a4a2446ae40d62da249b8aaa42862ce4e89047e9a898aaa6926f0a091b492824b5486b32d3e1826b242cb26cdf3309b46e1a12365236b0ae44d9618aa36a91723d49b549f67f25)
set_option maxHeartbeats 0 in
private theorem b314 : ClosedState 218 (0x200102000040400000000000000000000000, 0x2000000000000000000000431fff610842108000000000000000000) := (k 6 10 0x9f0cf9c897d6ccf84a6c4545496349c9341112d1a48a4a7f1584d5c26c839c89ba4a444f95e0a7abe7f0918211eaf16e7344d253733)
set_option maxHeartbeats 0 in
private theorem b315 : ClosedState 218 (0x102000040500000000000000000000000, 0x2000000000000000000200431fff610842108000000000000000000) := (k 5 7 0x9d24b092d8932dccf03166f70de2d94724cf6af)
set_option maxHeartbeats 0 in
private theorem b316 : ClosedState 218 (0x102000040400000000000000000000000, 0x2000000000000000000200431fff610942108000000000000000000) := (k 6 10 0x39cfc49613030af1fef606f54a1303b485897c1ad526d1038aa26668f026d3e59d7c26e4b517b92524b5181881a6d3b93cdc4f89f13f3b2cdeeff)
set_option maxHeartbeats 0 in
private theorem b317 : ClosedState 218 (0x102000340010080000000000000000000, 0x2000000000000000000000411fff410400000000000000000000000) := (k 6 10 0xab26c9ba2e081a7d6c53eaf0b8d92145cadc6e7e14fada8c9b919ec1219d92434c6cf61ecee9706924c49cb42dd14ca25c793a82a96c516b228a49a6c6d0a89)
set_option maxHeartbeats 0 in
private theorem b318 : ClosedState 218 (0x182000340010008000000000000000000, 0x2000000000000000000000411fff410400080000000000000000000) := (k 5 6 0x153106444933891b42cfc3d9338484e4f73f8d8650ea32d564277)
set_option maxHeartbeats 0 in
private theorem b319 : ClosedState 218 (0x102000340010008000000000000000000, 0x2000000000000000000000491fff410400080000000000000000000) := (k 6 10 0x21483d7c3b863c7eaf9dcbe10246e8e772368511b5950a24f8f9292746e8b1127cfc8e8aba290a0535590a7708927d1c2acee4d8fefe1dc9b2ac8e2e46b26c90aaecb1f)
set_option maxHeartbeats 0 in
private theorem b320 : ClosedState 218 (0x102000340010020000000000000000000, 0x2000000000000000000000411fff410400088000000000000000000) := (k 4 6 0x6d0e22e8f67715519cda44c7c40c933d9127f)
set_option maxHeartbeats 0 in
private theorem b321 : ClosedState 218 (0x102000340010200000000000000000000, 0x2000000000000000000000411fff4104000a8000000000000000000) := (k 6 9 0x8392da79fc1f6b6cb50e1ec6b10b4921afb3b849c84fe4b4526362cb0d96a148ba4c468692e50b112fcfc2265ac4a760ce8d558bfa26371f)
set_option maxHeartbeats 0 in
private theorem b322 : ClosedState 218 (0x102000340010000000000000000000000, 0x2000000000000000000000411fff4104002a8000000000000000000) := (k 5 7 0x891129323e4fc47e465b06d9f9331b60e77468711fe2fc8d26ab)
set_option maxHeartbeats 0 in
private theorem b323 : ClosedState 218 (0xa000102000140010008000000000000000000, 0x2000000000000000000000411fff610400000000000000000000000) := (k 5 7 0x51ca397c8d8c65591b2fcbc4d84ddfcc64fd568f1124088d96d0a9f)
set_option maxHeartbeats 0 in
private theorem b324 : ClosedState 218 (0x8000102000140010008000000000000000000, 0x2000000000000000002000411fff610400000000000000000000000) := (k 6 10 0x12688cb50704ec7d11a0888d054b5a9f611f1106549a2365136a4a965b6926e27292d96da46c20e8f9d9572d3ec9e035cee5a7da8c24c774686917ce2ab3291d5648dd1c5a8468e45355c46833f)
set_option maxHeartbeats 0 in
private theorem b325 : ClosedState 218 (0x20000000102000140010008000000000000000000, 0x2000000000000000008000411fff610400000000000000000000000) := (k 5 7 0x2469d0e2a6a532d23a26d4a9187d9c6b33f125499237a94727e63c8e5b090b591888a6e5af7)
set_option maxHeartbeats 0 in
private theorem b326 : ClosedState 218 (0x80000000000102000140010008000000000000000000, 0x2000000000000020008000411fff610400000000000000000000000) := (k 5 8 0x5953b09f96d2e426b2ac3b9ee8d24611f7f999ee9b)
set_option maxHeartbeats 0 in
private theorem b327 : ClosedState 218 (0x102000140011008000000000000000000, 0x2000000000080020008000411fff610400000000000000000000000) := (k 6 8 0x2d490bec8888dced1192894c244ceff1b7ac8c97889235460c655a3469478a50cb6538cb41c496d34968ab154679fd96424b44bcff21c743feb691d06377b)
set_option maxHeartbeats 0 in
private theorem b328 : ClosedState 218 (0x102000140010008000000000000000000, 0x2000000000080020008000411fff610401000000000000000000000) := (k 5 7 0x12d3bcce8e8f2361f71b3bcfc11a52cb4ee425eb2f)
set_option maxHeartbeats 0 in
private theorem b329 : ClosedState 218 (0x102000140012000000000000000000000, 0x2000000000000000000000411fff610400008000000000000000000) := (k 6 8 0x27e463d88f1663da6c1de7e91a34cf1b0f63d53a3fd26c704f3690716a7ac8e4e212a294d969f44e4b284a358aa3)
set_option maxHeartbeats 0 in
private theorem b330 : ClosedState 218 (0x102000140050020000000000000000000, 0x2000000000000000000000411fff610402008000000000000000000) := (k 6 9 0x3f91e4b2dca396e134da40d470f3113dcfc1710e4e25b47a947b80ae4d9fca50d2793e28cf51034496d1f23)
set_option maxHeartbeats 0 in
private theorem b331 : ClosedState 218 (0x102000140050200000000000000000000, 0x2000000000000000000000411fff610402028000000000000000000) := (k 6 8 0x294f511f031123ec5296d1f7b0be838a511b4f97d061acfb46d12b70ba51d113da0e08d94c244f91f1b91b14338419f66b9f94b8385b4dc9dca44f4d6a3c6e4727)
set_option maxHeartbeats 0 in
private theorem b332 : ClosedState 218 (0x102000140050000000000000000000000, 0x2000000000000000000000411fff610402228000000000000000000) := (k 5 7 0x103449fca90671fd4ab7039c6cf7628c52dc35c1c7b295069f)
set_option maxHeartbeats 0 in
private theorem b333 : ClosedState 218 (0x122000140010000000000000000000000, 0x2000000000000000000000411fff610442008000000000000000000) := (k 5 8 0x1273fa6c41b1c48c96cfd8a0f73f5291b236a52151a48493c7429552b6891c258a93cb4caa3)
set_option maxHeartbeats 0 in
private theorem b334 : ClosedState 218 (0x102000140010000000000000000000000, 0x2000000000000000000000431fff610442008000000000000000000) := (k 6 7 0x5b05f2dacc3d45b27844ccd1e9b04f40d1e4244dc9e6e47cb6a3c47c249f86b26d1f279485f0f544a3e36a3)
set_option maxHeartbeats 0 in
private theorem b335 : ClosedState 218 (0x102000040051420000000000000000000, 0x2000000000000000000000411fff510400000000000000000000000) := (k 5 7 0x4fd2e4f83c91140e5a3f3f99416ccb207652861fc44e28f)
set_option maxHeartbeats 0 in
private theorem b336 : ClosedState 218 (0x102000040051020000000000000000000, 0x2000000000000000000000411fff510400400000000000000000000) := (k 6 8 0x11f0872793f112465b32cb2820671b2a3c9627e570ae871fc1c4ae594c68f91a245965a91a1a3d4595eb2307e594e211f7f11f6526c467e97)
set_option maxHeartbeats 0 in
private theorem b337 : ClosedState 218 (0x102000060051000800000000000000000, 0x2000000000000000000000411fff510400020000000000000000000) := (k 6 9 0x28e1ac4fecb47b099488bd41c48108163d84caa50329c63aa0a964b41fce31d7d851d8e63918294c6c70e21ac0cb689)
set_option maxHeartbeats 0 in
private theorem b338 : ClosedState 218 (0x102000040051000800000000000000000, 0x2000000000000000000000411fff530400020000000000000000000) := (k 6 9 0x1114099507081c44caa50ca6393e27d4a4bd954b2829086788152d3d078884b24e6b0cf329125b8181ae7f3b1658ac6deaa309741e2228d0725deaab)
set_option maxHeartbeats 0 in
private theorem b339 : ClosedState 218 (0x102000040051000100000000000000000, 0x2000000000000000000000411fff510400020800000000000000000) := (k 5 7 0xe67f8fe8325c22f1f2d8717a8cf043b3c936119e3f9c606a3)
set_option maxHeartbeats 0 in
private theorem b340 : ClosedState 218 (0x102000040051000000000000000000000, 0x2000000000000000000000411fff510400020900000000000000000) := (k 6 9 0x13e38b145591a33c8751855974174d643a8d3e7d0650b67aa8d3e2229127c3583883a7cda02da8dfe194feb70fe195469f5287103f12cca7aa8d2e83)
set_option maxHeartbeats 0 in
private theorem b341 : ClosedState 218 (0x2102000048050000000000000000000000, 0x2000000000000000000000411fff510401000000000000000000000) := (k 3 5 0x39a847d92e4f9ecab)
set_option maxHeartbeats 0 in
private theorem b342 : ClosedState 218 (0x10200004c050000000000000000000000, 0x2000000000000000000002411fff510401000000000000000000000) := (k 4 7 0x106a106d8d88555832a6e491ea59424f69f)
set_option maxHeartbeats 0 in
private theorem b343 : ClosedState 218 (0x102000048050000000000000000000000, 0x2000000000000000000002411fff514401000000000000000000000) := (k 6 10 0x658484c6890892d9ed4a8f0863ee12970224af3190ea1658328b28f1032bd4a893d9fc4485b12c4494948c6b5298d1e55835d94af11e7112e4f9fd0607aa5d1e4f9ac20459478af449fcf727)
set_option maxHeartbeats 0 in
private theorem b344 : ClosedState 218 (0x1000102000040050080000000000000000000, 0x2000000000000000000000411fff518401000000000000000000000) := (k 5 6 0xf55964a312290e50b090ba0f52ed865234c8d9a6a1081a591591abe7259)
set_option maxHeartbeats 0 in
private theorem b345 : ClosedState 218 (0x4102000040050080000000000000000000, 0x2000000000000000001000411fff518401000000000000000000000) := (k 6 10 0x139283090753e939424833d11e0811034f629243a965061d4fa53016d5eb70f68ab4d064258a6514a9e80ea4d3d9e6229b)
set_option maxHeartbeats 0 in
private theorem b346 : ClosedState 218 (0x10000302000040050080000000000000000000, 0x2000000000000000001004411fff518401000000000000000000000) := (k 6 8 0x311eb612e997929643688f0f636a0cea48850cf5074092492a2226c419365d2224d865419ec3a24a88a6caa79)
set_option maxHeartbeats 0 in
private theorem b347 : ClosedState 218 (0x302000040050080000000000000000000, 0x2000000000000000011004411fff518401000000000000000000000) := (k 6 9 0x1225d12426f25474b2106654080ea0c41d427b0e647a6e9206588a6c3d9114d8e414b254f66e2832524667d75158d876b2790d63d87b4089ed063648e6f09)
set_option maxHeartbeats 0 in
private theorem b348 : ClosedState 218 (0x102000040050080000000000000000000, 0x2000000000000000001004611fff518401000000000000000000000) := (k 6 11 0x7a964699e44568a94a167ac9cb2a9248d27215eb091424e62a08e9ed42b2915889969e10f6523c8587b69a867a12962c8dea222732bd371b)
set_option maxHeartbeats 0 in
private theorem b349 : ClosedState 218 (0x302000040050000010000000000000000, 0x2000000000000000000000411fff518401080000000000000000000) := (k 5 6 0xa52dc418831ee460ae7b11e3dca542af236106cf4dc1267a7ac8e4ea3)
set_option maxHeartbeats 0 in
private theorem b350 : ClosedState 218 (0x102000040050000010000000000000000, 0x2000000000000000000000611fff518401080000000000000000000) := (k 6 9 0x894bc6c48b145288951adc13f57a2546d304e5127b03da3e52a15781c47d3da343142d8be8d57a3d562244787dae6af3d513270af44b4d4717)
set_option maxHeartbeats 0 in
private theorem b351 : ClosedState 218 (0x102000040050000000000000000000000, 0x2000000000000000000000411fff518401080010000000000000000) := (k 5 7 0x41a52a126e4952929294c8d3762a8c868fe4a6d22bc2bc6c3f8909ed5f2991a6e9b)
set_option maxHeartbeats 0 in
private theorem b352 : ClosedState 218 (0x122000048018000000000000000000000, 0x2000000000000000000000411fff510440000000000000000000000) := (k 6 8 0x1150c599a2b2346c4f64223c7f8ac5c998fe2858a1068f54cfc32c835094124b31455024ce4623ca31ed4b27)
set_option maxHeartbeats 0 in
private theorem b353 : ClosedState 218 (0x122000048010000800000000000000000, 0x2000000000000000000000411fff510448000000000000000000000) := (k 6 8 0x4ec543d9fc3b8c618d11328654183199490a948965aa4089295536565852cf450c569222a2135db2d1e5b27)
set_option maxHeartbeats 0 in
private theorem b354 : ClosedState 218 (0x122000048010000000000000000000000, 0x2000000000000000000000411fff510448000800000000000000000) := (k 6 9 0x13a62cfc1dd8a54bfc14743dcc7722e4b68f279f97b1334b4ca3bb15fea3018e8f271067f9f87f2a5fe97)
set_option maxHeartbeats 0 in
private theorem b355 : ClosedState 218 (0x8000010122000040011000000000000000000000, 0x2000000000000000000000411fff518440000000000000000000000) := (k 5 7 0x25ca0c6c10f1b13932bfeea1471bb29330e2652934f18991d8ec315)
set_option maxHeartbeats 0 in
private theorem b356 : ClosedState 218 (0x18000000122000040011000000000000000000000, 0x2000000000000000000010411fff518440000000000000000000000) := (k 6 9 0xea62c2462cb5251965788fb085d0be1a32c28cfa777f824ccc7f4e8c5438b0ccc869fe7f26624d477708a25cbab29cce315)
set_option maxHeartbeats 0 in
private theorem b357 : ClosedState 218 (0x8000000122000040011000000000000000000000, 0x2000000000000010000010411fff518440000000000000000000000) := (k 6 8 0x155237311832115e49cfe14a83315472d242243232464bc34ff3f8969dc44a4d47151fe1961a48451a42771153f89351a4265b092d1e49695e499953725)
set_option maxHeartbeats 0 in
private theorem b358 : ClosedState 218 (0x1000122000040011000000000000000000000, 0x2000000000000008000000411fff518440000000000000000000000) := (k 5 7 0x1150ea13671225825e6c35502a8ea29aa87fd2d37968b3aa73b0a35287749d2ccb65)
set_option maxHeartbeats 0 in
private theorem b359 : ClosedState 218 (0x122000040011000000000000000000000, 0x2000000000000008001000411fff518440000000000000000000000) := (k 6 11 0x93a722be364e5ff1515e5561245457c6c3b8fe1dd7b51cb6ca25a4b54a62c6e2222233eba28d253165b1b0ea62c244cece29258cff3346d4f14999bfef624b658bc56830d)
set_option maxHeartbeats 0 in
private theorem b360 : ClosedState 218 (0x4122000040010000000800000000000000, 0x2000000000000000000000411fff518441000000000000000000000) := (k 6 10 0x3fd2faba8ca5885cbeaeaf1217fa2ed314f51e7225eaf848a7abd6e2bca36294f69c6c88915a0ccc2b26557845164a0c26da565091593c8a3a0c6d8a2d64b5ff414448dd65a73f)
set_option maxHeartbeats 0 in
private theorem b361 : ClosedState 218 (0x4122000040010000000000000000000000, 0x2000000000000000000000411fff518441000000800000000000000) := (k 6 8 0x849d484925486b22921223690a1359aa99462a721258ed56124962a7918a44672216124fc698c59fa4c38abe2b41)
set_option maxHeartbeats 0 in
private theorem b362 : ClosedState 218 (0x122000040010000000000000000000000, 0x2000000000000000000004411fff518441000000000000000000000) := (k 6 11 0x5bc49546555259cc6c928d323a65996ab21146242a6a823e947391c55e4c4236db391a785888af3fc5bd8d51c6e9315)
set_option maxHeartbeats 0 in
private theorem b363 : ClosedState 218 (0x102000240010080004000000000000000, 0x2000000000000000000000431fff510440000000000000000000000) := (k 6 9 0x10d46d211363290245d213dd3426f11b28a9a689b20465448909a4893dcfc586ba8d888d9451d561a5651129ea392933575491658bce67b2321a274abb98aa28436995021e46d4cc2761a8ba8e3715)
set_option maxHeartbeats 0 in
private theorem b364 : ClosedState 218 (0x102000240011000004000000000000000, 0x2000000000000000000000431fff510440080000000000000000000) := (k 5 8 0x26c3ba8c45d464d89b07ea33b81fa8d6f1f0775583bcfd46ff0812191a1b536af)
set_option maxHeartbeats 0 in
private theorem b365 : ClosedState 218 (0x302000240010000004000000000000000, 0x2000000000000000000000431fff510441080000000000000000000) := (k 5 7 0x1fd26b703c9de3e0f2a4a126d3fa6c26cfe9090224c5ca84daaf)
set_option maxHeartbeats 0 in
private theorem b366 : ClosedState 218 (0x102000240010000004000000000000000, 0x2000000000000000000000631fff510441080000000000000000000) := (k 6 8 0x222914867f451498494d9091f4849d242af0af3d886a39cc54554ca0bb555062a10ac111724b3bac92508a2ece6831522eaca222243ca7315a0cfcef0d)
set_option maxHeartbeats 0 in
private theorem b367 : ClosedState 218 (0x102000048012000004000000000000000, 0x2000000000000000000000431fff710440000000000000000000000) := (k 5 7 0x54c49893578bf2713e59a0f0b0329b4854f86d45526c50ff2bd3a489071b53ea9)
set_option maxHeartbeats 0 in
private theorem b368 : ClosedState 218 (0x102000040013000004000000000000000, 0x2000000000000000000000431fff718440000000000000000000000) := (k 5 11 0x9fc444f832cafa0cfec2111a0c5c88cfe9e653d48b8536233f96c1c27e466d23e245eeb3)
set_option maxHeartbeats 0 in
private theorem b369 : ClosedState 218 (0x102000040012000004000000000000000, 0x2000000000000000000000431fff718441000000000000000000000) := (k 6 9 0x1473f14218b4daa84897d1b23057c54be28cf7411153ba170d1075783d9cd360ca42a8d8a9f13626deeb3)
set_option maxHeartbeats 0 in
private theorem b370 : ClosedState 218 (0x102000040010100004000000000000000, 0x2000000000000000000000431fff710442000000000000000000000) := (k 6 10 0x2145193e63bd43d99e49e7a7ac9416645ae8a6c56921eab2c252590cb431e8627b390c716663cf6ca85252f518e88c564e494f513e273152662dc26db1b1ea92ca53723)
set_option maxHeartbeats 0 in
private theorem b371 : ClosedState 218 (0x102000040010000004000000000000000, 0x2000000000000000000000431fff710442100000000000000000000) := (k 5 7 0x519ec8912284c0c13d223fcfe20546b3035bd54657851967032d88f27e819fd96a9)
set_option maxHeartbeats 0 in
private theorem b372 : ClosedState 218 (0x1102000240010000000000000400000000, 0x2000000000000000000000431fff510440000004000000000000000) := (k 6 9 0x508f315049c5cef0d04dcf2949b5361264d9b55f0324a8b88326d5ea914249d362867a46d0d4846087f283338ac5cee9f)
set_option maxHeartbeats 0 in
private theorem b373 : ClosedState 218 (0x1102000040012000000000000400000000, 0x2000000000000000000000431fff710440000004000000000000000) := (k 6 8 0x24d0715e9b24a3d43d682af8b8c586ccc7a8af50838a5e5b2103399552284870da93628971413ba4ce2c7)
set_option maxHeartbeats 0 in
private theorem b374 : ClosedState 218 (0x1102000040010000000000000400000000, 0x2000000000000000000000431fff710442000004000000000000000) := (k 6 10 0x4a55e9b36c0ca90feb32968d859bd53641d5f1662ccb74b42c59a469b96a5c31c27d2e41936817a8ff9290331d4913e63c865a46c93b2c25d029285b23e363d52594a6e46a1)
set_option maxHeartbeats 0 in
private theorem b375 : ClosedState 218 (0x1102000240010080000000000008000000, 0x2000000000000000000000431fff510440000004000000400000000) := (k 5 7 0x6d1fe242a19295436b146098a1034d449d42060627a5b4de1a494a6d564265)
set_option maxHeartbeats 0 in
private theorem b376 : ClosedState 218 (0x1102000240010000000000000008000000, 0x2000000000000000000000431fff510440080004000000400000000) := (k 6 8 0x7f2bd491fe57899abc38bfe93150938b8650e31540c34204369035f4d87f1294d9266d57c0c49652868a59acab32dfea9)
set_option maxHeartbeats 0 in
private theorem b377 : ClosedState 218 (0x1102000040012000000000000008000000, 0x2000000000000000000000431fff710440000004000000400000000) := (k 6 8 0x20459a34a92e47a8f52cd1aa1086a153e1d46d54836a4d8ec508babc42bd50221ac50da9b4f84790c6d07747a5d5209f54a0d8e65)
set_option maxHeartbeats 0 in
private theorem b378 : ClosedState 218 (0x2001102000040010100000000000008000000, 0x2000000000000000000000431fff710442000004000000400000000) := (k 6 8 0xb318e31c634910a7ac842cd0a0b3b2ce54d8a8a7d764a6d24e4687a96e36237273d881d341969b5908f51959b6dec4f9753681)
set_option maxHeartbeats 0 in
private theorem b379 : ClosedState 218 (0x1102000040010100000000000008000000, 0x2000000000000000002000431fff710442000004000000400000000) := (k 5 6 0x63d2451d372124e0b7418d862a7c42accf62cc1ccba9f24a2be5d7aa053737)
set_option maxHeartbeats 0 in
private theorem b380 : ClosedState 218 (0x1102000040010000000000000008000000, 0x2000000000000000000000431fff710442100004000000400000000) := (k 6 10 0x44bd435aa410affa48f59facc11b57a6cda29af52dabdc95023d53754c0c2a49f2ce968d859bd5362cca39234d9214ccc7afa875b03ba7e6b5489d59d2c90c2e5a97)
set_option maxHeartbeats 0 in
private theorem b381 : ClosedState 218 (0x1102000240010000000000000000000000, 0x2000000000000000000000431fff510440000004000000408000000) := (k 6 9 0x9b08d9dd2f0d0814dc0c91aa4455024193640d2193828333869ff850fe85d3cee1968a8a142a067a9f)
set_option maxHeartbeats 0 in
private theorem b382 : ClosedState 218 (0x1102000040012000000000000000000000, 0x2000000000000000000000431fff710440000004000000408000000) := (k 6 7 0x45c8b8f7bda6e6d0af8b8a7b161b3307aa5e6e21442d5438bd6472104f995522aa7519621d42650f2f5388870ca36a4d8ac7)
set_option maxHeartbeats 0 in
private theorem b383 : ClosedState 218 (0x1102000040010000000000000000000000, 0x2000000000000000000000431fff710442000004000000408000000) := (k 6 10 0x2cc8d8579b5370313e59a167f82253e59d2e46970c7a48ff908c718f2d03f9ed3e59a145355981c944f88590c2d98e5d40bd66e236af09b81a041eb034864e9f1fe1fe5bbdacc2bf2765b1e46a1)
set_option maxHeartbeats 0 in
private theorem b384 : ClosedState 218 (0x80102000240010000000000000400000000, 0x2000000000000000000001431fff510440000004000000000000000) := (k 6 11 0x11a3c8912520e7227923696a09dc24ca0a7ceec50af22b0d3b89108d194be9340ae405f55c55021e5254553ea10f24f84f9e48d608ac91b9b89993d1f919e4da9b)
set_option maxHeartbeats 0 in
private theorem b385 : ClosedState 218 (0x80102000040010000000000000400000000, 0x2000000000000000000001431fff710440000004000000000000000) := (k 6 8 0x57653030af4dc6c599361665b09ec9d8ecb0af8da529b91a8426c63c5463c9c3c899abd1a26d431b918b2a931b172548af478af3cc5682ab)
set_option maxHeartbeats 0 in
private theorem b386 : ClosedState 218 (0x80102000240010000000000000000000000, 0x2000000000000000000001431fff510440000004000000400000000) := (k 6 8 0xcb0da4e88d54abc54899a7e8f97d02ab03fc44ae5485088a9ee227f40a6c288b25058a11532c45361025b2162dd04511958a995123fd2910a5f5248dc55429f)
set_option maxHeartbeats 0 in
private theorem b387 : ClosedState 218 (0x80102000040010000000000000000000000, 0x2000000000000000000001431fff710440000004000000400000000) := (k 6 11 0x49c5a55d94c0c35a671b1034d903a191b85849d3d63a4c409ec62a4ecb073316529b13699c6e46a107ad66364fcaf1fe4c6231b2364fd8e24d5f15a08f518f1518f2709b99c6e46ab)
set_option maxHeartbeats 0 in
private theorem b388 : ClosedState 218 (0x102000240010000000000000000000000, 0x2000000000000000000081431fff510440000004000000000000000) := (k 6 9 0xb4d16230702ea6e2297079236226d30a0ca50d667254c844fe224453e53c4ec548f84b976c22de9f3f3bc345486d4d89d2224d9b4a957850923292a53f03)
set_option maxHeartbeats 0 in
private theorem b389 : ClosedState 218 (0x102000040012000000000000000000000, 0x2000000000000000000081431fff710440000004000000000000000) := (k 6 10 0x136f708d249223fc4dc8cda9706db58b1c9c32cb458e4f4188847c93b0bdd1b91aa44d95e31499aa5ee4b51f8dc352124e4be162149311136a0ea162857a4c4fdaca086596c4488c8d52c7)
set_option maxHeartbeats 0 in
private theorem b390 : ClosedState 218 (0x102000040010000000000000000000000, 0x2000000000000000000081431fff710442000004000000000000000) := (k 6 9 0x8daa411f615a5522bd722ba62e24aedb6530309b273150f554c6e7e31c7facb391364993f436464ec4ee7f6988aa65a9718e9c8b31664fc0c85b1e6e5ec7f31caf9072374f62c0e46a1)
set_option maxHeartbeats 0 in
private theorem b391 : ClosedState 218 (0x10000102000040040400100000000000000000, 0x2000000000000000000000411fff410410000000000000000000000) := (k 5 7 0x1164798f2d29686a5a2172125b271ace42a6ca9e94223a8ba3d9621632a843dc0e6efd)
set_option maxHeartbeats 0 in
private theorem b392 : ClosedState 218 (0x10000102000040041400000000000000000000, 0x2000000000000000000000411fff410410000100000000000000000) := (k 6 7 0x1c9ac244d63525a31c8f8186b1d59659028d07113a82fe166b20d224d07f22281478751fd3625b651659bbf41e6ca4ddfa6b1fd0665)
set_option maxHeartbeats 0 in
private theorem b393 : ClosedState 218 (0x10000102000040040400000000000000000000, 0x2000000000000000000000411fff410411000100000000000000000) := (k 6 8 0x6b41a1a650b36789bbf496c2cd65910b678909021ee96fd0651fa9ca04f6793fa841fe7209b1f06b92c0cb2d1)
set_option maxHeartbeats 0 in
private theorem b394 : ClosedState 218 (0x10102000040041400000000000000000000, 0x2000000000000000010000411fff410410000000000000000000000) := (k 6 9 0x24a1a984968434b7372872d8581b68b0d8e9c4495454b6161d4914f9349c89296c0e33fa8c764628b0b24a4952746e8a9f28b1d9b81f9fc4fe6e0ff6538c748683fda6070b05d3ca7e5a65)
set_option maxHeartbeats 0 in
private theorem b395 : ClosedState 218 (0x10102000040040400000000000000000000, 0x2000000000000000010000411fff410411000000000000000000000) := (k 4 7 0x20c710c23fcc708aaa6453da04fea1)
set_option maxHeartbeats 0 in
private theorem b396 : ClosedState 218 (0x400102000040040400100000000000000000, 0x2000000000000000010010411fff410410000000000000000000000) := (k 6 8 0x40c2c8aa8b2a47e903688715499409bd9642657e83dc6c6b42b1c544ca544a88c6aa526c2514a8ad219c5b3a881da4ab55ce8bad65fa81)
set_option maxHeartbeats 0 in
private theorem b397 : ClosedState 218 (0x400102000040040400000000000000000000, 0x2000000000000000010010411fff410410000100000000000000000) := (k 5 8 0x6567892a04fe7925a11e455027107f0e6e240996060ca751ad96a9)
set_option maxHeartbeats 0 in
private theorem b398 : ClosedState 218 (0x102000040040400100000000000000000, 0x2000000000000000010410411fff410410000000000000000000000) := (k 6 8 0x22b4318e40bf49b13632ce22bdfa330af4588b47857bf502214429fc49d5e712368b86595f177dbf58e7b1214e51627afd1964355f3940893ce42bdfa1ed0b3d21a7ec858f0b)
set_option maxHeartbeats 0 in
private theorem b399 : ClosedState 218 (0x102000040040400000000000000000000, 0x2000000000000000010410411fff410410000100000000000000000) := (k 5 8 0x911215083da140ce8532e169135ce4358e232863925409fd4279)
set_option maxHeartbeats 0 in
private theorem b400 : ClosedState 218 (0x400122000040001400000000000000000000, 0x2000000000000000000000411fff410450000000000000000000000) := (k 6 9 0x54c90a36486d33108db887e8e481bc917b4d1455dfa0e64e18afd24f693c87ea551b49121664ca293272f260c86ae263178ad544dc9bd5cbdbfe432d)
set_option maxHeartbeats 0 in
private theorem b401 : ClosedState 218 (0x400122000040000400000000000000000000, 0x2000000000000000000000411fff410451000000000000000000000) := (k 6 9 0x2842371728721509214b47e87f638af2fe42a1306926915e639827910d0ca8b984d15b88b103174340f6c742877389855e89)
set_option maxHeartbeats 0 in
private theorem b402 : ClosedState 218 (0x10122000040000400000000000000000000, 0x2000000000000000000400411fff410450000000000000000000000) := (k 6 9 0xc73c93f54cc41951a27e28e6669638a29ff3f31e2f1511a2da6b12d3d91ac59c86286b46d244358b393484de92fd3c8b2aa72d2da7ea35531b)
set_option maxHeartbeats 0 in
private theorem b403 : ClosedState 218 (0x10000000000122000040000400000000000000000000, 0x2000000000000000000410411fff410450000000000000000000000) := (k 6 9 0x45c216c72cb458bc9c31e46998c7436ca48d0d0fd3155e306cb173dc5422a691e692578c750c6c508cb18285da4d6a490d0f46899555284d2144659949fa36bf1553296130abd1321)
set_option maxHeartbeats 0 in
private theorem b404 : ClosedState 218 (0x122000040000400000000000000000000, 0x2000000000010000000410411fff410450000000000000000000000) := (k 6 8 0x15f394543f6931b0c596b44524c53492d1532cce636237317eb1c50851194d642d3a286920cac11faa107a3f54349348c75246386f953443fcd2b70a127265caabd1321)
set_option maxHeartbeats 0 in
private theorem b405 : ClosedState 218 (0x40200102000140800400000000000000000000, 0x2000000000000000000000431fff410450000000000000000000000) := (k 5 7 0x524a993954c4425eb7291221a4f61ec72217294e8d642d134d)
set_option maxHeartbeats 0 in
private theorem b406 : ClosedState 218 (0x200102000140800400000000000000000000, 0x2000000000000000040000431fff410450000000000000000000000) := (k 6 9 0x1292248fa064749a65103a690b8e82a53a44d366e44481c9499c76468d23e9084750646c0c0e63a4e54d949dd5227c85a3b0311a54946772b28544854a931d1835929a90ca4d355)
set_option maxHeartbeats 0 in
private theorem b407 : ClosedState 218 (0x302000140800400000000000000000000, 0x2000000000000000000200431fff410450000000000000000000000) := (k 6 11 0x1172b28bc742a91d2d8a323a5b40cec4f4d22263a9188ed4432d7e5a12d3487f54db491d443fd7e764748d2da22469a89fc12d0649d7e966b12d8e84ea24b6ca51a9b0a992a2e8f8552066f0b)
set_option maxHeartbeats 0 in
private theorem b408 : ClosedState 218 (0x102000140800400000000000000000000, 0x2000000000000000000200631fff410450000000000000000000000) := (k 6 10 0x217471ac4d854cd23bd2c9b54a5c23cac994d225b6d4d8652ad6e18c5b43d194d66954a8c52cd21572d54894cb616c712d89a3e1371fac869136a988a52f7)
set_option maxHeartbeats 0 in
private theorem b409 : ClosedState 218 (0x280102000040800400000000000000000000, 0x2000000000000000000000431fff510450000000000000000000000) := (k 6 9 0x2cb471ac1ed5f0b051ccc6b4f83d887471aecb230b2a9f11a4ab25641ad1b11a8826eb30385cdc278a9638558f70b578a115ea92996d30485ca4c355)
set_option maxHeartbeats 0 in
private theorem b410 : ClosedState 218 (0x80302000040800400000000000000000000, 0x2000000000000000000200431fff510450000000000000000000000) := (k 5 7 0x930e2499461fc63a4ca3a59ac2466e2441133138995270b04fa99534ce5291842cb627e0e6e9b)
set_option maxHeartbeats 0 in
private theorem b411 : ClosedState 218 (0x80102000040800400000000000000000000, 0x2000000000000000000200631fff510450000000000000000000000) := (k 6 8 0x2ac578a9638c35b0ab5798f232922acaa9ed5f4b13651885a858e2a43d8c21ee970b57c844fd460d73f638a31261fc3ca4cab50b1e96fd)
set_option maxHeartbeats 0 in
private theorem b412 : ClosedState 218 (0x4000102000040801400000000000000000000, 0x2000000000000000000080431fff510450000000000000000000000) := (k 6 9 0x11111d1f8f794c352104888d3291446c550612c3fc453703122438e240c4790c2da748592e7f4193346c5dcff034d8c713aaf5594c196062a3039183291f039690b3f4aa9343f67e819965261)
set_option maxHeartbeats 0 in
private theorem b413 : ClosedState 218 (0x4000102000040800400000000000000000000, 0x2000000000000000000080431fff510451000000000000000000000) := (k 5 8 0x2342423de0769ac90d949a41ae1a8190310262c34a6790c22b321348c70c749c0cf2a1)
set_option maxHeartbeats 0 in
private theorem b414 : ClosedState 218 (0x102000040800400000001000000000000, 0x2000000000000000004080431fff510450000000000000000000000) := (k 6 9 0x2550d2364351591d24a2a4640c478ab9fa1b8996aa44f6368a84dc560690d6490a0621b5511b13e9b27eab54cb6da436164ddfb29)
set_option maxHeartbeats 0 in
private theorem b415 : ClosedState 218 (0x102000040800400000000000000000000, 0x2000000000000000004080431fff510450000000001000000000000) := (k 6 8 0x46cab38aa47f077548b4bde521699bbde230d09e3f894cde1642d263f43cb051113c7f4dc0c4a6162a556c7)
set_option maxHeartbeats 0 in
private theorem b416 : ClosedState 218 (0x2000102000140000400000000000000000000, 0x2000000000000000000000431fff410c50000000000000000000000) := (k 6 7 0xd64eb041a4a96088d86b40a8d6e09f7b96c27d3aa359a345365a11132c752d938a6cbc46c4636ab)
set_option maxHeartbeats 0 in
private theorem b417 : ClosedState 218 (0x2080102000040000400000000000000000000, 0x2000000000000000000000431fff510c50000000000000000000000) := (k 6 8 0x1a42374f54d943f88ab1eca1fd653d87f3043dabd3ea12a294a362662dcd71b9e86b099db5398d9657fd362a8d)
set_option maxHeartbeats 0 in
private theorem b418 : ClosedState 218 (0x2000102000040000400000000000000000000, 0x2000000000000000000080431fff510c50000000000000000000000) := (k 6 9 0xa693e1163b2111b03136475570d0a332d034682be1a4f04d93d533f23ac7559849488e9949b0ca8d54858d11b0aa454c6ca6236a9868a911b1a6b294a860725)
set_option maxHeartbeats 0 in
private theorem b419 : ClosedState 218 (0x40000102000040002400000000000000000000, 0x2000000000000000002000431fff410c50000000000000000000000) := (k 6 9 0x1e48b62b1c638534e64a0eab745a4494a7e1d4af314a9a1a536426f252889866622b3f313210530c28d9fc464aa9062c446293b292c94d0b73598b29348650ba54e236d12694a4552d1)
set_option maxHeartbeats 0 in
private theorem b420 : ClosedState 218 (0x40000102000040000400000000000000000000, 0x2000000000000000002000431fff410c52000000000000000000000) := (k 6 8 0x292c720611f290a4b1516c757ccc9cc9465a4a68845aa44851154c955e12990835c3494c8516650fe252a94eb458297)
set_option maxHeartbeats 0 in
private theorem b421 : ClosedState 218 (0x102000040000400000000000000000000, 0x2000000000000000042000431fff410c50000000000000000000000) := (k 6 9 0x88a2cc712529acca7890c945cdfb17b284fe4b613069b8f89b18a6399622a912627f6523b1f13f32c464e44636d103794c3c9958e11627c8b4d995820f27f26c22d0263a243f87b4dc9566a1)
set_option maxHeartbeats 0 in
private theorem b422 : ClosedState 218 (0x10000010102000040003000000400000000000000, 0x2000000000000000000000411fff410410400000000000000000000) := (k 6 8 0xa797f173322bd4d21c165348739cfc6893f4d93f578344727763a5c8f91b5f8bf13e7e49c33c6cf75c88d24e7b9891fb498dd74d6b3)
set_option maxHeartbeats 0 in
private theorem b423 : ClosedState 218 (0x10102000040003000000400000000000000, 0x2000000000000010000000411fff410410400000000000000000000) := (k 6 9 0x9fc9c45666524d14fe4f6912e8a91598bec3467e26d1724e8db45661a226ad52f3716a16da4c551a4c4f5046c874f9fc56ca4dc68a1b3316b3f8ec8c3ecb5ae9472ce1a0870716ab31f65aa5e7f2d)
set_option maxHeartbeats 0 in
private theorem b424 : ClosedState 218 (0x10102000040003000400000000000000000, 0x2000000000000000000000411fff410410400000400000000000000) := (k 5 8 0xee45cda59a4c698d127e11ed368ad4da494672d43b9a25acfd2e25d666b)
set_option maxHeartbeats 0 in
private theorem b425 : ClosedState 218 (0x10102000040003000000000400000000000, 0x2000000000000000000000411fff410410400400400000000000000) := (k 6 9 0x1419fc541071fcfcfa26ad4a08c79680a46b418a84325cca1224795c25cdf0b0fa8e90e9f5a9ac8aa1625cca9327e536464fe3a29ea1aeb1717e32cfe825a5238388711ea110e47ad4dac5)
set_option maxHeartbeats 0 in
private theorem b426 : ClosedState 218 (0x10102000040003000000000000000000000, 0x2000000000000000000000411fff410410400400400400000000000) := (k 6 9 0x874f90b16df413e36994d609f8a9946d62d346286d5a885d748dc343681fcdd3f3f32c748a8674a8f51222192e6512e59a54d6166950b94b995265349688391d534cb3f8a90c509b58a69)
set_option maxHeartbeats 0 in
private theorem b427 : ClosedState 218 (0x10102000140042000000000000000000000, 0x2000000000000000000000411fff410411400000000000000000000) := (k 6 9 0x409244f848e3648e4e3f2465b40896984699672d862b90678d93f699e51a6b07b26cf22471b107a2c9cb675)
set_option maxHeartbeats 0 in
private theorem b428 : ClosedState 218 (0x10102000140002000000000000000000000, 0x2000000000000000000000411fff410451400000000000000000000) := (k 6 11 0xa2ad24fc36a8e72591a413946d144ba4cca24f453aae44b91f4767e3f50b03f66e7ba6a7e919d44b4d2c58d811a6d9bcfd0723a96c8e4e95)
set_option maxHeartbeats 0 in
private theorem b429 : ClosedState 218 (0x14102000040102000000000000000000000, 0x2000000000000000000000411fff510411400000000000000000000) := (k 4 6 0x4bb4c5b9a62dc3bb4cea2d58b1b16afd)
set_option maxHeartbeats 0 in
private theorem b430 : ClosedState 218 (0x10102000040102000000000000000000000, 0x2000000000000000000004411fff510411400000000000000000000) := (k 6 8 0xfd16a5348d4111a2dce64dcb75193d698b29a42f9668d498d316e69d15270da4092b153a846a2c4dd166d09222a8d9ca543f5159c8d329aaf115a7a0e8ba8a058b17)
set_option maxHeartbeats 0 in
private theorem b431 : ClosedState 218 (0x10102000040002001000400000000000000, 0x2000000000000000000000411fff510511400000000000000000000) := (k 6 11 0x4aa1b4128246d24868a8a6d2727efdae90d3292a1342bb274549a811ef0d0b645a56d22cc5991e0f69f4d93445a56927908bbf53349e6e3d422f3d8da4f65918954365b29)
set_option maxHeartbeats 0 in
private theorem b432 : ClosedState 218 (0x10102000040002001000000000000000000, 0x2000000000000000000000411fff510511400000400000000000000) := (k 6 8 0x4689534d245256a63a1b29081869273dd6642d8e93236408939a6815a8812d61a42c8f97e5d0fa5aa5c2533f928795abdd660de6909f93c2d8e6b)
set_option maxHeartbeats 0 in
private theorem b433 : ClosedState 218 (0x10102000040002000000000000000000000, 0x2000000000000000000000411fff510511401000000000000000000) := (k 6 9 0x14931c12a8b5988122a3286f4a9a58e930da115a4da5392c88ec5424ce5294081de2b491157d89ba7c8397d173f3484590236d447ed252927e53c958ace62ec5)
set_option maxHeartbeats 0 in
private theorem b434 : ClosedState 218 (0x2010102000040040080010000000000000000, 0x2000000000000000000000411fff410412400000000000000000000) := (k 5 9 0x28cd30612bd0623da6194c54ccf733e365b1ee599463deb6147278d9ac0925cd6d8a1e4fe7b)
set_option maxHeartbeats 0 in
private theorem b435 : ClosedState 218 (0x10102000040040080010000000000000000, 0x2000000000000000002000411fff410412400000000000000000000) := (k 6 9 0x8a7b1531511b35895194d1284f219497146cf548b31273db3c3167f155cd04206793dc85c6d664359e1b43dd6c33d163d8f51463f35c6e7f37)
set_option maxHeartbeats 0 in
private theorem b436 : ClosedState 218 (0x10102000040040080000400000000000000, 0x2000000000000000000000411fff410412400010000000000000000) := (k 6 10 0x9a1c89b1aca2236a29fa4da4945b49e45250d2694918a7ec34920c50d1239491b1ae924a5492287e9367b86934f29123a9e8a2b450d9b83cb4485c3682b910604d3ea2c9b2e89b99546a9)
set_option maxHeartbeats 0 in
private theorem b437 : ClosedState 218 (0x10102000040040080000000000000000000, 0x2000000000000000000000411fff410412400010400000000000000) := (k 6 12 0x9fcb44291e79292912a435ae4508969f44b492a125a12d358fa311c923a4a46520453fd7467a845664a31cfed13c92528a369a337505720fb1b0dad311e1a283934fa33d428b26d525d)
set_option maxHeartbeats 0 in
private theorem b438 : ClosedState 218 (0x10102000040000180010000000000000000, 0x2000000000000000000000411fff410452400000000000000000000) := (k 5 8 0x14c6f266be892c0e526383db16372306d1758a494c55c89b5f92559cdc5797ed3)
set_option maxHeartbeats 0 in
private theorem b439 : ClosedState 218 (0x10102000040000180000000400000000000, 0x2000000000000000000000411fff410452400010000000000000000) := (k 5 8 0x153150a95fc9422c5cc0e4acf0b9ae8da54a2a7aa4c2c8e65c88722d52c5)
set_option maxHeartbeats 0 in
private theorem b440 : ClosedState 218 (0x10102000040000180000000000000000000, 0x2000000000000000000000411fff410452400010000400000000000) := (k 6 8 0xa92525c9338bb149495222d7293166549fcaea3633cb94590345c40e5a3d66e8b60863a53236582e64a316370307e8dc5cf669)
set_option maxHeartbeats 0 in
private theorem b441 : ClosedState 218 (0x10102000240000080000000000000000000, 0x2000000000000000000000411fff410452500000000000000000000) := (k 6 9 0x3c868a0cd228ad128d1ac107b5f82fc8cc15ba44608174f2c13446549832a04c11b58a4cd171b49711a46cee236d141b04eaa9)
set_option maxHeartbeats 0 in
private theorem b442 : ClosedState 218 (0x10102000140800080000000000000000000, 0x2000000000000000000000411fff610452500000000000000000000) := (k 5 6 0x2173717226d52f70d621737153413a846a5ac148d8b1b)
set_option maxHeartbeats 0 in
private theorem b443 : ClosedState 218 (0x10102000040800080000000000000000000, 0x2000000000000000000000411fff710452500000000000000000000) := (k 6 9 0xc740c7b89b2a6066389b9470304351a4420c860ea8323582a930ccc7b8f23de52235723dc67c0d53250a916660a6e062a33728b4113751cce3717)
set_option maxHeartbeats 0 in
private theorem b444 : ClosedState 218 (0x10102000040000080000000000000000000, 0x2000000000000000000000411fff610c52500000000000000000000) := (k 6 9 0x92a4468b043458263aa43464e16c345726b18ecb54840e764dcdc3d64e3149fc9607290f76890325c81d6cd62073365ae45c94f2b96d544d67b91718ad199c6d1b23)
set_option maxHeartbeats 0 in
private theorem b445 : ClosedState 218 (0x101020000400a0000400000000000000000, 0x2000000000000000000000411fff410412480000000000000000000) := (k 3 4 0x68a8c1ad464a4ff23)
set_option maxHeartbeats 0 in
private theorem b446 : ClosedState 218 (0x10102000040081000400000000000000000, 0x2000000000000000000000411fff410432480000000000000000000) := (k 6 8 0x22a25347a2b4c7f117699ac7d87d1941479f96a56ca0ca35c6c9fae62a06535917344ead311b68bee8ac1)
set_option maxHeartbeats 0 in
private theorem b447 : ClosedState 218 (0x10102000040080000400000000000000000, 0x2000000000000000000000411fff410433480000000000000000000) := (k 6 7 0x9b0fb49ae448cfb4ab045c81373391a5583032722d652314a29e58213f94c8c46e465f18a34b0546d1)
set_option maxHeartbeats 0 in
private theorem b448 : ClosedState 218 (0x10102000040080000010000000000000000, 0x2000000000000000000000411fff410412480400000000000000000) := (k 6 10 0x8583ca45370301e5229b28e831b05cd3e2a33c147232df15a0c5cd18dbec328515192223aa0c5552d309122a8f08f8a9c485b3d52b5)
set_option maxHeartbeats 0 in
private theorem b449 : ClosedState 218 (0x10102000040080000000010000000000000, 0x2000000000000000000000411fff410412480410000000000000000) := (k 5 7 0x46c59aa4489522369568a8c3454624c479153ac1c45926c154b4c8b90d34546236cf45552fb)
set_option maxHeartbeats 0 in
private theorem b450 : ClosedState 218 (0x10102000040080000000000000000000000, 0x2000000000000000000000411fff410412480410010000000000000) := (k 6 9 0x12ac113643616166a4a169b3ca445785751ae43447f4192251845c1c49916c1699231a2c1236cf7d92d0cb1533d6aa9)
set_option maxHeartbeats 0 in
private theorem b451 : ClosedState 218 (0x10302000040000000000000000000000000, 0x2000000000000000000000411fff410492480000000000000000000) := (k 5 7 0x12925228e372314254850a1654cee4abf045aa4ea14593d0502b5)
set_option maxHeartbeats 0 in
private theorem b452 : ClosedState 218 (0x14102000040000000000000000000000000, 0x2000000000000000000000611fff410492480000000000000000000) := (k 5 7 0x3ed2947c54a26f70975c85aa042bc9b7d91f5a9d5531b)
set_option maxHeartbeats 0 in
private theorem b453 : ClosedState 218 (0x10102000040020000000000000000000000, 0x2000000000000000000004611fff410492480000000000000000000) := (k 5 7 0x8aa0543410549d636114a09ed02b501f5034117294c95421527504a9ea45a0a056b3f)
set_option maxHeartbeats 0 in
private theorem b454 : ClosedState 218 (0x10102000040000000000000000000000000, 0x2000000000000000000004611fff4104b2480000000000000000000) := (k 6 9 0xfd16b1d1429316a2d63a12e8b12e5f96a7116a5fa8e827516aa68fb2ba29a2c38a6c8a810fb4988dbed1669)
set_option maxHeartbeats 0 in
private theorem b455 : ClosedState 218 (0xc00102000040002000010000000000000000, 0x2000000000000000000010411fff410410400000000000000000000) := (k 5 8 0xbf8acccf71a3270929b4b5548b7939458a8346b2b5cddfb3f)
set_option maxHeartbeats 0 in
private theorem b456 : ClosedState 218 (0x100000400102000040002000010000000000000000, 0x2000000000000000000810411fff410410400000000000000000000) := (k 5 9 0x24c31d8aa102bc423daa87ed549a2847e9362a5a98aa9)
set_option maxHeartbeats 0 in
private theorem b457 : ClosedState 218 (0x400102000040002000010000000000000000, 0x2000000000000100000810411fff410410400000000000000000000) := (k 6 9 0x3144f61a20ed38b85311a69cf5079fae44da0ea912e34c5aa5d5206d8ba428509332bf438871328329c52e1c4daa9578a312a42c8445e2a4aa4c8bb154373)
set_option maxHeartbeats 0 in
private theorem b458 : ClosedState 218 (0x400102000040080000010000000000000000, 0x2000000000000000000010411fff410412400000000000000000000) := (k 6 11 0x21665b4c45cfb7e88db4cfb54c5424c5fa7d725f093ab9463f8a95facc8a88a9ac9b5f8fd06f548a309b37abd2a32c8babccb550af8d921a6d141bc579964e49e2f157d88b2aacb0fb51abd6a89)
set_option maxHeartbeats 0 in
private theorem b459 : ClosedState 218 (0x400102000040040000010000000000000000, 0x2000000000000000000010411fff410492400000000000000000000) := (k 6 10 0x49c41c6581aa42166b314fd2829f97448cd62dcce0657ae4328e654424c0cf60cafd15384a14fea1)
set_option maxHeartbeats 0 in
private theorem b460 : ClosedState 218 (0x400102000040000000010000000000000000, 0x2000000000000000000010411fff4104d2400000000000000000000) := (k 6 9 0x3298ab910ab30fe32d5218ab924a6f173095082d3252eae44264ab346c8c2d884a855ed30da3d9464ecb094703928c50734d8a92e4b75f23653c98c5e070b2e90abf)
set_option maxHeartbeats 0 in
private theorem b461 : ClosedState 218 (0x400102000140080000400000000000000000, 0x2000000000000000000010411fff410410400010000000000000000) := (k 6 9 0x69aaca325a1e427cf2b9127099197c9288b5cacc1d4499955219c7f0caa34a84d8fd6a892060d71b26c8dc8c1c93e4aae6ae7f8751525ca55a6c1)
set_option maxHeartbeats 0 in
private theorem b462 : ClosedState 218 (0x400102000140000000400000000000000000, 0x2000000000000000000010411fff410490400010000000000000000) := (k 6 10 0x34d2718248c5da4cb434cba7f93302d95c6b8da8e46690de7f9dc494c52e9460d755254c560a4c0c534c8e5a48cff8f81b4a39fc8c972cd26ab)
set_option maxHeartbeats 0 in
private theorem b463 : ClosedState 218 (0x400302000040080000400000000000000000, 0x2000000000000000000010411fff510410400010000000000000000) := (k 6 8 0x4249d4a417c9d6990991ae416b3da488dad52a892aa236754a88b6796642ccb44851a82bf1968dc8ecea9)
set_option maxHeartbeats 0 in
private theorem b464 : ClosedState 218 (0x400302000040000000400000000000000000, 0x2000000000000000000010411fff510490400010000000000000000) := (k 6 10 0xa117e9305996d7216a29ea4cfe12a38dc8c6990b1ad7e2e56a072254c594b042ccbf5091234d836b37835afd262a48f2be658506125ad84b6b914f4fe125ac6e469f)
set_option maxHeartbeats 0 in
private theorem b465 : ClosedState 218 (0x480102000040000000400000000000000000, 0x2000000000000000000010611fff510410400010000000000000000) := (k 6 10 0x5f9a6c104ea52c169a4c8d96a5f9a62d451afcd32e8bf03bca582d349dac52ca5d26128dbfc8a86b0b34ea84a91a634e2a93b58a12671546dfeab0be599523ec5c91f24d2ad36088dafc93bed12b7)
set_option maxHeartbeats 0 in
private theorem b466 : ClosedState 218 (0x400102000040020000400000000000000000, 0x2000000000000000000090611fff510410400010000000000000000) := (k 6 8 0x296fd49c9185ac8d9e5bc6c46e12ff142ab03fe149ba08fd17ea91fa45ae64a2dc96bfc33e3723849233fd6b3f)
set_option maxHeartbeats 0 in
private theorem b467 : ClosedState 218 (0x400102000040000000400000000000000000, 0x2000000000000000000090611fff510430400010000000000000000) := (k 6 9 0x4948930415f338dc8c60bfc555829308b49b3c919fe21c49cdcdaab2364583ad5445a5582625092d512b7)
set_option maxHeartbeats 0 in
private theorem b468 : ClosedState 218 (0x400102000240080000000010000000000000, 0x2000000000000000000010411fff410410400410000000000000000) := (k 5 7 0x10712a4fe0e274328f2952fae44b52a4fc4ce7f754862aa91553a93a27d0ac1)
set_option maxHeartbeats 0 in
private theorem b469 : ClosedState 218 (0x400102000040080000000010000000000000, 0x2000000000000000000010411fff610410400410000000000000000) := (k 6 10 0x68a8c2aaba47e170313e48566345471b08da1a894a89507fa2d063449532a25464549545c60c353a49d1709d2e6aa8ab048db3d52fb20e2ca4fe3e955c88dc5490acd52ab)
set_option maxHeartbeats 0 in
private theorem b470 : ClosedState 218 (0x400102000040003000000010000000000000, 0x2000000000000000000010411fff410490400410000000000000000) := (k 6 7 0x6f32a5c4fda68a8c759dac1962a284da175662cd2eff18e1962a1d4da31d6641c3ab44479952f23)
set_option maxHeartbeats 0 in
private theorem b471 : ClosedState 218 (0x400102000040002000000010000000000000, 0x2000000000000000000010411fff410491400410000000000000000) := (k 6 8 0x1fac71493c831e932396b14b2a3e5992124649d943f4f22473f4286151c7d2ab90714e832d75265745262b1b236aeb1d8aa1)
set_option maxHeartbeats 0 in
private theorem b472 : ClosedState 218 (0x400102000040000180000010000000000000, 0x2000000000000000000010411fff410492400410000000000000000) := (k 6 9 0x117424fd09749aa4182a90f645a5dfe33c898dc543f8552663f9155224e2e1b465114551fb1b81c941bcf69517e5784588b2e8832ab0552c5)
set_option maxHeartbeats 0 in
private theorem b473 : ClosedState 218 (0x400102000040000080000010000000000000, 0x2000000000000000000010411fff410492500410000000000000000) := (k 5 8 0x1291a38f3fc18309182d1938651a28354c8c40d722e5fa3458a2467fa0d52bf18225c41b0552d3)
set_option maxHeartbeats 0 in
private theorem b474 : ClosedState 218 (0x400102000040000000000010000000000000, 0x2000000000000000000010411fff410492480410000000000000000) := (k 5 6 0x2cd2a8915eb917e91926a91461fd662cd033fcf64a490cdc90bfd26a1)
set_option maxHeartbeats 0 in
private theorem b475 : ClosedState 218 (0x10000400102000040001000000000000000000000, 0x2000000000000000000010411fff410410400410010000000000000) := (k 6 10 0x93a9e5fc5c919ff3f0fd3391f2e44d2e8b538acc2bc6fbe89b346461ddfe970ca194d14b9129f17e818bf9f84aafd6628c4921665206bf2d512b70b52485faddfa3ecbf2d4e2cf)
set_option maxHeartbeats 0 in
private theorem b476 : ClosedState 218 (0x10400102000040001000000000000000000000, 0x2000000000000010000010411fff410410400410010000000000000) := (k 6 9 0x1942e84d60cb42ead425da61164b97493be8b3b589fd0dfeab236818939b8b32fc44ad65a25422c832694f4ab05a6b7)
set_option maxHeartbeats 0 in
private theorem b477 : ClosedState 218 (0x400102000040001000000000000010000000, 0x2000000000000010010010411fff410410400410010000000000000) := (k 5 7 0x2fc1953ed317e7dbf418aff576d2c1126918c14f87da6efd069d557296b056f89)
set_option maxHeartbeats 0 in
private theorem b478 : ClosedState 218 (0x400102000040001000000000000000000000, 0x2000000000000010010010411fff410410400410010000010000000) := (k 6 8 0x8aad6ab09e3791521d572312e455569313f2371509257a565a24efb2d46896a40d7f570525ac5427e718a89560b4eaab7)
set_option maxHeartbeats 0 in
private theorem b479 : ClosedState 218 (0x400102000040000000100000000000000000, 0x2000000000000000000010411fff410411400410010000000000000) := (k 5 8 0x49a2d0d57bec42a1a48cfd51ad49f2066882368b4aabc19516a37d8578d68b0ae32a8d6ab7)
set_option maxHeartbeats 0 in
private theorem b480 : ClosedState 218 (0x400102000040000000000000000000000000, 0x2000000000000000000010411fff410411400510010000000000000) := (k 6 9 0x40c838499e556952740a3091e53e4253a039424a23ca7c849299687fd65293cadd2ac10b74e8a08f2b7166ab42860c2cd30c1308609854624adc69851608e455b152ab9)
set_option maxHeartbeats 0 in
private theorem b481 : ClosedState 218 (0x12000302000040080000400000000000000000, 0x2000000000000000000410411fff410410400000000000000000000) := (k 5 7 0x2cccf05acfe8e28d9f1b03f94c5b4f829a24b354b2c47da25985d449474f5829b)
set_option maxHeartbeats 0 in
private theorem b482 : ClosedState 218 (0x10000302000040080000400000000000000000, 0x2000000000000000002410411fff410410400000000000000000000) := (k 6 11 0x1236133c969377ea241831f4ec1fa755163e345275b4d829a579f89fdb63f418d826ea71f136338b33fcde16bf054b2e0e1d4abd558205abd5071b0af3981b1522b41c2c8bb2d12d3)
set_option maxHeartbeats 0 in
private theorem b483 : ClosedState 218 (0x10000102000140080000400000000000000000, 0x2000000000000000000410611fff410410400000000000000000000) := (k 6 8 0xadc7c306a70b2ae4fcd37a90b96c24212f525a4a8d6c242cb30fe499443fa2672216d360c9c3d6b6305a6a08c10b5a9a265a1a4bb939c4bd6471b)
set_option maxHeartbeats 0 in
private theorem b484 : ClosedState 218 (0x10000102000040080000400000000000000000, 0x2000000000000000000410611fff510410400000000000000000000) := (k 6 11 0x958dd043d546245160f51166994e4e7ec7d091663d6471b54cfc2673734dfa34c7ac8e4e089a093391abc91bd63717)
set_option maxHeartbeats 0 in
private theorem b485 : ClosedState 218 (0x10000102000140002000400000000000000000, 0x2000000000000000000410411fff410490400000000000000000000) := (k 6 8 0x1b4a33d42e8f59cc9ca2a3e0c5a69674b29a3fe73237ac6c18a6949854d22f52d4ba3169a2a45928f534fe732d)
set_option maxHeartbeats 0 in
private theorem b486 : ClosedState 218 (0x10000102000040002000400000000000000000, 0x2000000000000000000410411fff510490400000000000000000000) := (k 6 9 0xfd22c8f87d48ad48f89296a914b85d458496c283a5cb3093929b5533f0955094d7a83150291abca5899db646f58d848e7b399394b4dc7b2cdfb17)
set_option maxHeartbeats 0 in
private theorem b487 : ClosedState 218 (0x10000102000041000080400000000000000000, 0x2000000000000000000410411fff410492400000000000000000000) := (k 6 8 0x9699449a473d0d1498de96a54688d3378d11a29549868a546596d549995d849a2c50935f84497d32aa5a745)
set_option maxHeartbeats 0 in
private theorem b488 : ClosedState 218 (0x10000102000040000080400000400000000000, 0x2000000000000000000410411fff411492400000000000000000000) := (k 6 8 0x5092554afc4957e5b54391ae434481d05ea48e4ab30bf41cd64d85fa0f6b48c62344b61025920e59b45eab5)
set_option maxHeartbeats 0 in
private theorem b489 : ClosedState 218 (0x10000102000040000080400000000000000000, 0x2000000000000000000410411fff411492400000000400000000000) := (k 6 9 0xda54afc81926b90d37a88181ad4348b5344b634454db527358a97f8bf498b32fcb540a8c8184cd5f03918818898babda6cb)
set_option maxHeartbeats 0 in
private theorem b490 : ClosedState 218 (0x10000102000040000000400000000000000000, 0x2000000000000000000410411fff410492480000000000000000000) := (k 6 10 0x8b117091171b0f5a0893d8452e36fd5a8a30f551c2491c6e7eb314622d09b484ed4bc79454ec41d054bb5c957e27f250a392b1527918812bc1f566a920e204fd44a8d6b03)
set_option maxHeartbeats 0 in
private theorem b491 : ClosedState 218 (0x10000102000044002000010000000000000000, 0x2000000000000000000410411fff410410400400000000000000000) := (k 5 7 0xbaa6a72f50da3dd14176ea17539a2c9c27f373694d2e4f6fd)
set_option maxHeartbeats 0 in
private theorem b492 : ClosedState 218 (0x10000102000040002000010400000000000000, 0x2000000000000000000410411fff414410400400000000000000000) := (k 6 7 0xb904b8f4faa912215375a29ea4916e245362e5a604fc9eeb455497447cf59b88bb2cf5a087d19552fd)
set_option maxHeartbeats 0 in
private theorem b493 : ClosedState 218 (0x10000102000040002002010000000000000000, 0x2000000000000000000410411fff414410400400400000000000000) := (k 5 7 0x95136650ca19495a69a47a95d45d21a68f52ec2c7e9a61fb37979378588fd152514248bd68245)
set_option maxHeartbeats 0 in
private theorem b494 : ClosedState 218 (0x10000102000040002000010000000000000000, 0x2000000000000000000410411fff414410402400400000000000000) := (k 6 9 0xd323efd0b5658495226516e952160ba9f2dad63e16e69ad43f69a0d3272ea4436966a97a9ac2851f4a85b975ea9d)
set_option maxHeartbeats 0 in
private theorem b495 : ClosedState 218 (0x10000102000240080000010000000000000000, 0x2000000000000000000410411fff410412400400000000000000000) := (k 5 8 0x9527c27d2227e465f155a9a1707054a7d061ea34c6d0b3589d2a4b565832d14f52d51689)
set_option maxHeartbeats 0 in
private theorem b496 : ClosedState 218 (0x10000102000040080000010000000000000000, 0x2000000000000000000410411fff610412400400000000000000000) := (k 6 8 0x9fd049f4d8a0c7c99cde17030ca19712344359a4c4a7d0baa824a5481903b6d1525a0c6c2242899e1d51257a08a985891c1d3eb5)
set_option maxHeartbeats 0 in
private theorem b497 : ClosedState 218 (0x10000102000040040080010000000000000000, 0x2000000000000000000410411fff410492400400000000000000000) := (k 6 9 0x493f56918a86a727edf4249ea124da18b751eb3919e9fbf4f6451fa75292107548c5928b9195fa31818c53f5420fe19246591e5ea5d)
set_option maxHeartbeats 0 in
private theorem b498 : ClosedState 218 (0x10000102000040000080010000000000000000, 0x2000000000000000000410411fff4104d2400400000000000000000) := (k 6 9 0x12706565aa453c85cf5725987ba4f553d42bd36a191b62c9646a10a10bb034d89b2744dc6d8a46c8d859c5c2a613378197616bf0a107adf49332a8d7e18a4928c509ed5ed3)
set_option maxHeartbeats 0 in
private theorem b499 : ClosedState 218 (0x10000102000040000000010000000000000000, 0x2000000000000000000410411fff410492480400000000000000000) := (k 6 10 0x2bc5990391a848d8a981854c6c62a170392892aa50b84afcac9393f4f6103434927e9ec2130d2c303249fa15be854dd4509eb392823d696fd228509eb2112550acc5087b51c0cbab5)
set_option maxHeartbeats 0 in
private theorem b500 : ClosedState 218 (0x10000102000040003000000000000000000000, 0x2000000000000000000410411fff410410400410000000000000000) := (k 6 8 0x34cf527e4fe8f2d13f968d4176aa174f25a9b40565a0bac712afd3c8174fd26c7ccb5aacc9186a2d5462bc7ead4ce2cc1363e65ad4ba97)
set_option maxHeartbeats 0 in
private theorem b501 : ClosedState 218 (0x10000102000040002000000000000000000000, 0x2000000000000000000410411fff410411400410000000000000000) := (k 6 9 0xa6bd4d295274a68bab9059adcd3a692d2daf525a499eb4d1962565a0fb49346db7524921344b91ea392e88bafcb5117166b58f9eb3722e86d05fa91)
set_option maxHeartbeats 0 in
private theorem b502 : ClosedState 218 (0x100001020000400c0000000000000000000000, 0x2000000000000000000410411fff410412400410000000000000000) := (k 4 5 0x9f15227d752ec1c549fa89)
set_option maxHeartbeats 0 in
private theorem b503 : ClosedState 218 (0x10000102000240080000000000000000000000, 0x2000000000000000000410411fff410452400410000000000000000) := (k 6 8 0xb92442369f4a94454868da52d34845e8aa985c1c548d28587720c858651e636954fb0409e2ba2d4622c8d8f50df1f2fcd70b5482bbd45508315c6d3e89)
set_option maxHeartbeats 0 in
private theorem b504 : ClosedState 218 (0x10000102000040080000000000000000000000, 0x2000000000000000000410411fff610452400410000000000000000) := (k 5 7 0xa30b6122d127d361a24c6673713659c5e170329299847e074137854d54a2d05a31b)
set_option maxHeartbeats 0 in
private theorem b505 : ClosedState 218 (0x10000102000040040000000000000000000000, 0x2000000000000000000410411fff410492400410000000000000000) := (k 5 7 0x912a46f3fc548de47dff752061344baa65a5d1039f952fd)
set_option maxHeartbeats 0 in
private theorem b506 : ClosedState 218 (0x10000102000040000000000000000000000000, 0x2000000000000000000410411fff4104d2400410000000000000000) := (k 6 9 0x49c7aaa4608891826554cb42a4ba106a90609955261998fd46c35a164dc0e2e2171b68afc9188b12a32c5d820f25d3140dcca1965ac15495ed3)
set_option maxHeartbeats 0 in
private theorem b507 : ClosedState 218 (0x102000140000000000000000000000000, 0x2000000000000000010410411fff410410400000000000000000000) := (k 6 8 0x2e45c944971728916a3f87942946b32365183cda53928851c6d23598fd095499277ace42d42ba56372d44adc8b8f50beb31478fa5e4e47e36062d2636792a65aab)
set_option maxHeartbeats 0 in
private theorem b508 : ClosedState 218 (0x80102000040080000000000000000000000, 0x2000000000000000010410411fff510410400000000000000000000) := (k 6 9 0x2e44f8794089f0ab3592681255725f0abaf8a9a4acc22a7aa74b54087f0817e984b54a89c91ba6c548dbf55289)
set_option maxHeartbeats 0 in
private theorem b509 : ClosedState 218 (0x80102000040002000000000000000000000, 0x2000000000000000010410411fff510490400000000000000000000) := (k 6 11 0x12a54c54b31ea4247ac54be1acf659a040e2af4084a82d9c48f40c54be15e4a8e43d5498a8c516a04f659d1c494524bf338abfc172452f966314b94a8af24cc5292911333598ab94095323)
set_option maxHeartbeats 0 in
private theorem b510 : ClosedState 218 (0x80102000040000000000000000000000000, 0x2000000000000000010410411fff510492400000000000000000000) := (k 6 9 0x11522457acc5f9a6930ba15f4d454be2d56634d12810b4ab7338abfc29665c55fe9b93f1ac1ad475b4ce3723)
set_option maxHeartbeats 0 in
private theorem b511 : ClosedState 218 (0x302000040080000000000000000000000, 0x2000000000000000010490411fff510410400000000000000000000) := (k 6 8 0xbe2757e49646b90bf67aa432c9b40826d026f2d52a10629a8325c6c96a9a7ec2c13b2d8f9318ab2d5289)
set_option maxHeartbeats 0 in
private theorem b512 : ClosedState 218 (0x302000040000000000000000000000000, 0x2000000000000000010490411fff510490400000000000000000000) := (k 6 8 0x5145c91f1462a2e5677d1722e45cc54be2e5662fd136b11e585255c89b9b86b089a7d6cf78dc8c153251bc935f88dc9c549bc4264e2e64a815a82dae4292a951c6e46cf)
set_option maxHeartbeats 0 in
private theorem b513 : ClosedState 218 (0x102000040020000000000000000000000, 0x2000000000000000010490611fff510410400000000000000000000) := (k 6 9 0x7f16aa31568b061558fe1ea5aa254645a0c968971264d8ee8b8ad7c9191b67abc49cfd9b8f77f9271229711f45522f75582a56b2d091d864f152d65bbf63749)
set_option maxHeartbeats 0 in
private theorem b514 : ClosedState 218 (0x102000040000000000000000000000000, 0x2000000000000000010490611fff510430400000000000000000000) := (k 5 7 0x3fc2e4bf35c8c1ae46126af328932bceeab1961ac3bc6c4eb2d6e891f6525462dd16cf)
set_option maxHeartbeats 0 in
private theorem b515 : ClosedState 218 (0x1002000140050008000000000000000000, 0x2000000000000000000000101fff400000000000000000000000000) := (k 6 10 0x23c1032f139534973f4484b2049398d1ea30754685b38aac50ce23ecfe1a4f51f71154a0c2ae5e3f87503f889c51e9b)
set_option maxHeartbeats 0 in
private theorem b516 : ClosedState 218 (0x1002000140050020000000000000000000, 0x2000000000000000000000101fff400000008000000000000000000) := (k 6 9 0x27c2f67e3f9b42e839a3c7fa392511e4fcde2223c5d11e3ecff472861ef37afc467e27c51ce68f919ec15c2b8e73f278fe1ea2d9c51e89)
set_option maxHeartbeats 0 in
private theorem b517 : ClosedState 218 (0x8000001002000140050200000000000000000000, 0x2000000000000000000000101fff400000028000000000000000000) := (k 6 10 0x11d4a499cdc8e92548e525466e3b08f17c971b2b69985f8da1afb10611162a1cd2ab0852f90d4a60e40c8536869215126b11a48c57eb71107f1d90d27d1d8a7b)
set_option maxHeartbeats 0 in
private theorem b518 : ClosedState 218 (0x1002000140050200000000000000000000, 0x2000000000000008000000101fff400000028000000000000000000) := (k 6 9 0x8d9f6d325e2064ba3939408418819bca51326efba6a2412f99a8f4ba9a1a94c1c20ca3a665f978832ae7d4f87110c16ce28918a9397d1f23)
set_option maxHeartbeats 0 in
private theorem b519 : ClosedState 218 (0x1002000140050000000000000000000000, 0x2000000000000000000000101fff400000228000000000000000000) := (k 6 8 0x2841b50647adc3d45b388ff17cfa31d0647aac156c524ad349cbe2ae0e14c553fc535033d0f762a1669c44f69f)
set_option maxHeartbeats 0 in
private theorem b520 : ClosedState 218 (0x5002000040050020000000000000000000, 0x2000000000000000000000101fff500000000000000000000000000) := (k 5 6 0x2bc258cb8e8eaa927c20d122642251e4ba3a46bd)
set_option maxHeartbeats 0 in
private theorem b521 : ClosedState 218 (0x5002000040050000000000000000000000, 0x2000000000000000000000101fff500000020000000000000000000) := (k 6 9 0xa910a411a625d52650a932a3c13f494c87aa7d060e6851e44f9d51ec51461d4bd4f9f43158e23d02132298cb5907e2643fa797795d04ea14665aa499a063a7112e0719ca054689)
set_option maxHeartbeats 0 in
private theorem b522 : ClosedState 218 (0x1006000048050000000000000000000000, 0x2000000000000000000004101fff500000000000000000000000000) := (k 6 9 0x2244692eab03ed253e4b9ec4f907a9851e4f4d1032524a8da4f11a481c6b69741e4246c99a4e2a6374d0ba2a5923ecafa3c9412f337d8a98dc467e83)
set_option maxHeartbeats 0 in
private theorem b523 : ClosedState 218 (0x1006000040050000010000000000000000, 0x2000000000000000000004101fff508000000000000000000000000) := (k 6 9 0x2faac1c59613338abd568f0e218d06a107d284f62a5069f2a694838aa62a1f4a13d893a530367841d34a69c512a305599d7a1568f20d5297)
set_option maxHeartbeats 0 in
private theorem b524 : ClosedState 218 (0x1006000040051000000000000000000000, 0x2000000000000000000004101fff508000000010000000000000000) := (k 6 8 0x971464b9299f93c3ea7c4baaa224979f85727cca949fc06a22c6ce21fc64a8c5195643838319c52e1c5128f)
set_option maxHeartbeats 0 in
private theorem b525 : ClosedState 218 (0x1006000040050000000000000000000000, 0x2000000000000000000004101fff508001000010000000000000000) := (k 6 9 0x851061fc832e90a26cf217418aa3558c4fb4901c9f69226d4321096889472e89b25c4b9cc888baa3a3e6e27c1f5422bc8f44a6e360e626c8d579f556bd)
set_option maxHeartbeats 0 in
private theorem b526 : ClosedState 218 (0x4001002000040050100000000000000000000, 0x2000000000000000000004105fff500000000000000000000000000) := (k 6 10 0x1fcaf0835794681105524da408a49b4819595990a7c4551e4f50741b1c3f87b2162d8829ea0e834f86d41c3f9ed2e19536bd)
set_option maxHeartbeats 0 in
private theorem b527 : ClosedState 218 (0x4001002000040050000000100000000000000, 0x2000000000000000000004105fff500000100000000000000000000) := (k 6 8 0x18aa326c4cd153ea043d8da4b8af55b1c256972d85d0ab839374d25623c9b32d96221468f26e06a9)
set_option maxHeartbeats 0 in
private theorem b528 : ClosedState 218 (0x4001002000040050000004000000000000000, 0x2000000000000000000004105fff500000100000100000000000000) := (k 6 9 0x4accf2f4958bd2060e4ac28e56cf0a94793f0708de420d3e478a688f26ecaa92a226c8fb8af4ca33c67de50241091c6d3e27ca9478678f68d0a92e8aa8f29a82a7d0349)
set_option maxHeartbeats 0 in
private theorem b529 : ClosedState 218 (0x4001002000040050000000000000000000000, 0x2000000000000000000004105fff500000100004100000000000000) := (k 4 6 0x850aca153e11f2b63d24a9)
set_option maxHeartbeats 0 in
private theorem b530 : ClosedState 218 (0x1002000044050000000000000000000000, 0x2000000000000000004004105fff500000000000000000000000000) := (k 6 9 0x13d0a13684de2235a372ba4a7c41e5a8a89f36855bec5589b91143874f72ba4b1c2269212b47b2c56657118a9110ff11273519070aa89479c65aa9)
set_option maxHeartbeats 0 in
private theorem b531 : ClosedState 218 (0x4000001002000040050100000000000000000000, 0x2000000000000000004004105fff504000000000000000000000000) := (k 6 9 0xc711b3da3a9589b1368fa3af49b88dd2434c853e42d8e25c9b0ca8f5ec44a19a6ff0c627caf858fb0767b11ecb3f841e2eaf27da681)
set_option maxHeartbeats 0 in
private theorem b532 : ClosedState 218 (0x1002000040050100000000000000000000, 0x2000000000000004004004105fff504000000000000000000000000) := (k 6 9 0x5cc831fe2ea7c2e9fe639b48ea041757a4750209b47af49f23a819b8a68e31504fc5656d32569b8d83fbec12c813f88947b2d8f49)
set_option maxHeartbeats 0 in
private theorem b533 : ClosedState 218 (0x1002000040050000000000000000000000, 0x2000000000000000004004105fff504000100000000000000000000) := (k 4 5 0x65cac81a047f92ec707f4b84c88f25d1d36bd)
set_option maxHeartbeats 0 in
private theorem b534 : ClosedState 218 (0x100001402000140010002000000000000000000, 0x2000000000000000000000101fff400040000000000000000000000) := (k 6 8 0xfe6d2048d0c59f890c2d7242c3cb158f7d0abc8eb67b90331e8e31e173718a449022ce9fc951a4fcb2cbcdb29)
set_option maxHeartbeats 0 in
private theorem b535 : ClosedState 218 (0x100001402000140010000000000000000000000, 0x2000000000000000000000101fff400040002000000000000000000) := (k 6 10 0x4dd292dca690a1578f9296e9193729f293de2267091d2dee85e14a38479fe2240d3f485579b8971b43dd3f571754096e5b6227f94d0c4945a51f11a98446a67924a3334788a358e18e90d1e6f2d)
set_option maxHeartbeats 0 in
private theorem b536 : ClosedState 218 (0x4001402000140010008000000000000000000, 0x2000000000000000100000101fff400040000000000000000000000) := (k 5 6 0xf54449b895bfed2f70f648493b1e5a4ad21a185f3fc3d9fd2747)
set_option maxHeartbeats 0 in
private theorem b537 : ClosedState 218 (0x6001402000140010000000000000000000000, 0x2000000000000000100000101fff400040008000000000000000000) := (k 5 7 0x3dd29046a4dfe0f749bfed26d08f49aa20da9362b1c4deb624e8e0c549cfe52a3)
set_option maxHeartbeats 0 in
private theorem b538 : ClosedState 218 (0x4001402000140010000000000000000000000, 0x2000000000000000102000101fff400040008000000000000000000) := (k 6 8 0x11123634d565ed4642d8f470f74a622126c77f895cb493a38bd284c2a8c9b9373fa6c07e6e31d0628c7355a4cdb3f0931ed1a1ee6d126c73c8f74294620c94d2c9f85ba793e7bcdcfeb3)
set_option maxHeartbeats 0 in
private theorem b539 : ClosedState 218 (0x20001402000140010000000000000000000000, 0x2000000000000000104000101fff400040000000000000000000000) := (k 6 10 0x1472cb29137bc92342cf70976389398a8f519113fd1edb2d21615a4dd0b4790850ab65355126ba8934b55a4fc7b889ee10a5557d56c8457c6db296d91943599434bc468f49)
set_option maxHeartbeats 0 in
private theorem b540 : ClosedState 218 (0x1402000140010000000000000000000000, 0x2000000000000000124000101fff400040000000000000000000000) := (k 6 8 0x49c51e474922242c8448ca7c9e8e85cb4aa94388ca4a492396aa249e1648c31e472da3bec48e9218f0b96849d5d2d4465313)
set_option maxHeartbeats 0 in
private theorem b541 : ClosedState 218 (0x3402000048010000000000000000000000, 0x2000000000000000000000101fff500040000000000000000000000) := (k 6 8 0x1427113ead16f14d426715e4f9f44bb2410eab25c959ea4f9784e9327b57d1c226b9cbcee26f2729aa3c95ea2ab390afb5d043f91557d1e5693)
set_option maxHeartbeats 0 in
private theorem b542 : ClosedState 218 (0x140200004c010002000000000000000000, 0x2000000000000000000002101fff500040000000000000000000000) := (k 5 8 0xf94c44be627724624ef91961b8a66d98d3cf5115229254c4531f4db2b)
set_option maxHeartbeats 0 in
private theorem b543 : ClosedState 218 (0x140200004c010000000000000000000000, 0x2000000000000000000002101fff500040002000000000000000000) := (k 6 8 0xf64caac468ab1acfaa3095d262a7c92c92a2aff2624c70a234959b53125715a4c44988ada1e565453f26385289475741e43b49969290e24e5975512baec945686d95d24fb23)
set_option maxHeartbeats 0 in
private theorem b544 : ClosedState 218 (0x8001402000048010000000000000000000000, 0x2000000000000000000002101fff504040000000000000000000000) := (k 6 8 0x1551552237d9fcc4568a1989377aca45592b223253d87b2894f17a7ccc45ec965a143553d43ed399fc94fa4ad2747)
set_option maxHeartbeats 0 in
private theorem b545 : ClosedState 218 (0x1402000048010000000000000000000000, 0x2000000000000000008002101fff504040000000000000000000000) := (k 6 9 0xa3c4c4c69e56c8c9184c90729659f73712b8a832c8c3e94627f2508a7149cae8e26232a841f41f4f64107d1c9964b4f23694bd6a28d)
set_option maxHeartbeats 0 in
private theorem b546 : ClosedState 218 (0x1003402000040010000000000000000000000, 0x2000000000000000000000101fff508040000000000000000000000) := (k 5 7 0x15525eaacac5be5e2ce8f250a595f2be9a935c8a1d1ea731)
set_option maxHeartbeats 0 in
private theorem b547 : ClosedState 218 (0x80001001402000040010000000000000000000000, 0x2000000000000000000002101fff508040000000000000000000000) := (k 6 9 0x4dc91cc52526e167555c8b39294334e932b1039b91b2ac97a48a1d6e622ce4a292772926d2aaf924e265a6bd95e8c2f66e46c972ae920b997a6e9350e622ce4a37)
set_option maxHeartbeats 0 in
private theorem b548 : ClosedState 218 (0x1001402000040010000000000000000000000, 0x2000000000000080000002101fff508040000000000000000000000) := (k 5 6 0x4ad73272375b24a32662614569eb6f9bd44aa828533430994fcddeb29)
set_option maxHeartbeats 0 in
private theorem b549 : ClosedState 218 (0x1602000040010200000000000000000000, 0x2000000000000000001000101fff508040000000000000000000000) := (k 6 9 0xad40ca4292c54567e9395b9bcc415b37ad93f3fd1b678b8abb3f94c9496892d7531228510dac549d42103372f61b6da3b26e7f9c51b2b)
set_option maxHeartbeats 0 in
private theorem b550 : ClosedState 218 (0x1412000040010200000000000000000000, 0x2000000000000000001000301fff508040000000000000000000000) := (k 6 8 0x1dd26c5081a3a2ac5ae428f3193a2753093938af89889b1424eae9fdb6572914742836cfc9f49893a7deb37)
set_option maxHeartbeats 0 in
private theorem b551 : ClosedState 218 (0x1402000040010200000000000000000000, 0x2000000000000000001000311fff508040000000000000000000000) := (k 6 8 0x111adb1497252d32daa58cf93937041decfb1ba4840a93112625090646e924508da48f5419f67eb3)
set_option maxHeartbeats 0 in
private theorem b552 : ClosedState 218 (0x8000020001402000040010000008000000000000000, 0x2000000000000000001000101fff508040200000000000000000000) := (k 5 6 0x9894940d4c23b5585cdc1b4a1ada814f8bcb14f54c5f329)
set_option maxHeartbeats 0 in
private theorem b553 : ClosedState 218 (0x20001402000040010000008000000000000000, 0x2000000000008000001000101fff508040200000000000000000000) := (k 6 8 0x7a90392d744ddef3924a25ea63e66f270e2599294995f50ce649425325aea86073f24a23c4495a81a987bc94c57f9312245b55a813e653692064964e7d8929e44fe4662bddff7b)
set_option maxHeartbeats 0 in
private theorem b554 : ClosedState 218 (0x1602000040010000008000000000000000, 0x2000000000000000021000101fff508040200000000000000000000) := (k 6 8 0x4dd230819bca43e4cb9488f49d29253579bcc459832aceba4a49fa53373693f48c2848737409533fef64a49fbfed325)
set_option maxHeartbeats 0 in
private theorem b555 : ClosedState 218 (0x1402000040010000008000000000000000, 0x2000000000000000021000301fff508040200000000000000000000) := (k 6 9 0x9b9ef4b14cf65ed373f24a9884444b93cc525a9937a4af444c89c9ea650c4495aabcc456c4e5224ef51274fd5e6ef9)
set_option maxHeartbeats 0 in
private theorem b556 : ClosedState 218 (0x8000000001402000040010000000040000000000000, 0x2000000000000000001000101fff508040200008000000000000000) := (k 6 7 0x95ca431512605424a4ad7cd544b9f2899372b68ac6c5689f62aae574928e3de6e13f0313256be65331)
set_option maxHeartbeats 0 in
private theorem b557 : ClosedState 218 (0x200000000000001402000040010000000040000000000000, 0x2000000000008000001000101fff508040200008000000000000000) := (k 6 9 0xa3a6c40c34d3e59bde4aff2aa1f669cae924e53f92c6c27ef713650af64a3e493d4e6251c48d3e27c435524a32e6208a438e2d3a49e42f8f938cfe56ab)
set_option maxHeartbeats 0 in
private theorem b558 : ClosedState 218 (0x1402000040010000000040000000000000, 0x2000000200008000001000101fff508040200008000000000000000) := (k 6 7 0x1a6ab95d24a492b94b14568ad15a81a98932cc1828941c0e53310931368d8184bacc524f30356850dfef740ce325)
set_option maxHeartbeats 0 in
private theorem b559 : ClosedState 218 (0x8000000001412000040010000000000200000000000, 0x2000000000000000001000101fff508040200008040000000000000) := (k 6 8 0x12b3d495ae418b2b5592f11da4cad736f0cf4088598a9348cb74fcdc2bd263d456cc50227440a5cee18b2b3d45b89729ab53f29)
set_option maxHeartbeats 0 in
private theorem b560 : ClosedState 218 (0x8000000001402000040010000000000200000000000, 0x2000000000000000001000111fff508040200008040000000000000) := (k 6 9 0x3042143b492925ca8634eda81246456923dcd30554ba4d434094c96a72988cfa4914988972bc98b4c9ba4af40851e6932b4c53f03)
set_option maxHeartbeats 0 in
private theorem b561 : ClosedState 218 (0x1402000040010000000000200000000000, 0x2000000000008000001000101fff508040200008040000000000000) := (k 6 10 0x2dcff1ff03050dff257b84a5a65c94929a7e5652494cc450dff2581a047a949262852563dcd37fc9572bd1ea5c92f4b44569296caede4ac56bd652f9)
set_option maxHeartbeats 0 in
private theorem b562 : ClosedState 218 (0x1402000040410000000000000000000000, 0x2000000000000000001000101fff508040200008040200000000000) := (k 3 5 0x4f92e9b0d3a4ae4f5)
set_option maxHeartbeats 0 in
private theorem b563 : ClosedState 218 (0x1412000040010000000000000000000000, 0x2000000000000000001000101fff508440200008040200000000000) := (k 6 8 0x973d4ad098a4c7aa5e520be57a4c57a5d726318a2932b4c57212f47a98c53d424edb31949dc4b8b9316560adb6ca6629f)
set_option maxHeartbeats 0 in
private theorem b564 : ClosedState 218 (0x1402000040010000000000000000000000, 0x2000000000000000001000111fff508440200008040200000000000) := (k 5 7 0x2e4c51148a9237bd24155420be7356a04989313d5020f3490c541a9240cc53f03)
set_option maxHeartbeats 0 in
private theorem b565 : ClosedState 218 (0x1026000048010000000000000000000000, 0x2000000000000000000000501fff400040000000000000000000000) := (k 6 9 0x13351cfc7f081448a0a053a174a32167b46abc3f8b9cfd6f1fe2a20e7cb243f9535914310665aa6ee454f9afc466650c1bd243d91b2da0e8e8f)
set_option maxHeartbeats 0 in
private theorem b566 : ClosedState 218 (0x1006000058010000000000000000000000, 0x2000000000000000000000521fff400040000000000000000000000) := (k 6 11 0x2344acca56de4a104ba34bf5b15257447aa4104f64b8abb7aa681afc94508f908d98dd49ea175f2088f11e9799cdc14d0d1152e24cfa156815092b1ed1e710f6126af2a5562a5274de3683)
set_option maxHeartbeats 0 in
private theorem b567 : ClosedState 218 (0x40001006000048010000000000000000000000, 0x2000000000000000000000521fff410040000000000000000000000) := (k 6 9 0x38d0424ad149c2c2e89d0f62ea368e2cc389f2af49aac11e73a384a64e99a176b51cba256859fc2ea7d2697)
set_option maxHeartbeats 0 in
private theorem b568 : ClosedState 218 (0x1006000048010000000000000000000000, 0x2000000000000000040000521fff410040000000000000000000000) := (k 6 8 0x2620fa38c5e2aaf05d0f31193a7c8aa5214c972ccf32f04196d121fc5b42d2e12e20c9f2f09ec2d021f24bccc4092f0b88a7d5737)
set_option maxHeartbeats 0 in
private theorem b569 : ClosedState 218 (0x800001006000040010080008000000000000000, 0x2000000000000000000000501fff408040000000000000000000000) := (k 4 4 0x85a0c8887b4983b0a502a1)
set_option maxHeartbeats 0 in
private theorem b570 : ClosedState 218 (0x800001006000040010000008000000000000000, 0x2000000000000000000000501fff408040080000000000000000000) := (k 6 10 0x95be4971f64f14628d423b022a6d42bd099cfdf613651136c16492ea92564683e6af2b27a5b55f99cfdf610412522a8e667115151ab410d6792f3338a6d92067cce8e9b0ae21a8d4281)
set_option maxHeartbeats 0 in
private theorem b571 : ClosedState 218 (0x10001006000040010000008000000000000000, 0x2000000000000000800000501fff408040000000000000000000000) := (k 5 8 0x175069709b41820d534b4ad1a50c8c86891a04a5aa64a40ca943506c9)
set_option maxHeartbeats 0 in
private theorem b572 : ClosedState 218 (0x1006000040010000008000000000000000, 0x2000000000000000810000501fff408040000000000000000000000) := (k 6 11 0x2ea5c51d52fb019a05922a4485254dccdf7532569189993191a0c988b6a6cee549c592027e3b9c537478accc55ce32b1024cc60aff3f54c8df70d)
set_option maxHeartbeats 0 in
private theorem b573 : ClosedState 218 (0x800001006000040010200000000000000000000, 0x2000000000000000000000501fff408040000008000000000000000) := (k 6 11 0x2668f095ccebe57e5e12e7e5f11e2dcbe3b2b60cb2353d3f9993c2b699cfc9e07c9f64e3e53733478f967a042b699cfc9e24e1f32bafccd1ea906b54848eae55ebec50a999c9d569f)
set_option maxHeartbeats 0 in
private theorem b574 : ClosedState 218 (0x1006000040012200000000000000000000, 0x2000000000000000800000501fff408040000008000000000000000) := (k 6 7 0x45ebed1038cbda216ba4c8d3ec511740899a3da206b2f9553f27083278651072d4f8711f293106234659286538ccd1ea9)
set_option maxHeartbeats 0 in
private theorem b575 : ClosedState 218 (0x1026000040010200000000000000000000, 0x2000000000000000800000501fff408042000008000000000000000) := (k 5 6 0x4fd4d0c5508cb5924627f3347a5ea909fc5457e7f33918a924632b165f0d)
set_option maxHeartbeats 0 in
private theorem b576 : ClosedState 218 (0x1006000050010200000000000000000000, 0x2000000000000000800000521fff408042000008000000000000000) := (k 6 9 0x93a4a8112540ca4266714dc34495031b10624aa98da522a61a6115f24a35d2d021022cb311034138a6e1a2829b54527949272cca929e9fc8e3645)
set_option maxHeartbeats 0 in
private theorem b577 : ClosedState 218 (0x1006000040010200000000000000000000, 0x2000000000000000800000521fff418042000008000000000000000) := (k 6 8 0x535a3290772e9524bd2794a5c282651132db695206b9fc5462953338d841cfca949c9fa4e62a844fd0692a365323)
set_option maxHeartbeats 0 in
private theorem b578 : ClosedState 218 (0x200001006000040010028000000000000000000, 0x2000000000000000000000501fff408040200008000000000000000) := (k 6 9 0x8dd2440acb210d621ce2434fb3b8449024d21a7131d9c49537af95e12d22d1d3767cac5f5f618c512a54311e358b7bee5e67db55f1b9370bd344a296db49bd0c933f)
set_option maxHeartbeats 0 in
private theorem b579 : ClosedState 218 (0x200001006000040010008000000000000000000, 0x2000000000000000000000501fff408040220008000000000000000) := (k 5 7 0x2a4812169f0a99f88596d3e830715bc16ce35f4790b4f85f242959c4eeab)
set_option maxHeartbeats 0 in
private theorem b580 : ClosedState 218 (0x20000100600004001a000000000000000000000, 0x2000000000000000000000501fff408040208008000000000000000) := (k 5 8 0x9b23c2d88f328251264796ce2a91069f107a381d592f91925117e627706516c861c4be81)
set_option maxHeartbeats 0 in
private theorem b581 : ClosedState 218 (0x200001006000040018000000000000000000000, 0x2000000000000000000000501fff408042208008000000000000000) := (k 6 8 0x9b46c26d3e40a843052514186a46714d90d21af91364789b1b8b6a941b24234175069b5e8446a7311371b5484dc6c2a5062a537530e21c5494dc3502fb)
set_option maxHeartbeats 0 in
private theorem b582 : ClosedState 218 (0x200001006000040010000000000000000000000, 0x2000000000000000000000501fff408048208008000000000000000) := (k 5 7 0x50a3c409069f27e6493c0bd28a7d4264827eb29b09f2892f2faae3673)
set_option maxHeartbeats 0 in
private theorem b583 : ClosedState 218 (0x1001006000040010000000000000000000000, 0x2000000000000000200000501fff408040200008000000000000000) := (k 6 10 0x27e9b6793f4f4caaf0af938672367313eaf4da848d87d19432aa4479c55eab07346c959f61cd1b1b848d9f6d57c933f4d82647796d1d5228eab4a494cde4e97)
set_option maxHeartbeats 0 in
private theorem b584 : ClosedState 218 (0x8000000001006000040010000000000200000000000, 0x2000000000000000201000501fff408040200008000000000000000) := (k 6 10 0x292ab26e5e48d3f1b13f030106f99bc2e4e26f2767846c9b5b4dd5f21a8328e67d265e97017a16a927e56216ab4a5f212ba38bc26e5628e9b91b3e1aaf)
set_option maxHeartbeats 0 in
private theorem b585 : ClosedState 218 (0x1006000040010000000000200000000000, 0x2000000000008000201000501fff408040200008000000000000000) := (k 5 8 0x5eabc9bc0c47a52252f92f55e07727ca610a411c46ef93452f27)
set_option maxHeartbeats 0 in
private theorem b586 : ClosedState 218 (0x1006000040010000000000000000000000, 0x2000000000000000201000501fff408040200008000200000000000) := (k 6 8 0x2ac97a6c9d8d99c4d82f65e9b8d9cc51d434d8a4a4f4742e5e2f50d67a5c51cada56cf3b8a5a0c6319e4a616777c8a4a6d7aaf)
set_option maxHeartbeats 0 in
private theorem b587 : ClosedState 218 (0x4001202000050010000000000000000000000, 0x2000000000000000000000505fff400040000000000000000000000) := (k 6 9 0x858f68357a7418e421ed021029fa527f59a84288f653d662047d53d5e9314b99a6e54454d967e29a94d2c6e4fd1b1239fcac94d2c8aa32661ed5e0e2a91ec9baccfe9b)
set_option maxHeartbeats 0 in
private theorem b588 : ClosedState 218 (0x4011002000050010000000000000000000000, 0x2000000000000000000000705fff400040000000000000000000000) := (k 5 6 0x4fc5967f210b3858b395a42c7019ea347994e2a9)
set_option maxHeartbeats 0 in
private theorem b589 : ClosedState 218 (0x44001002000050010000000000000000000000, 0x2000000000000000000010705fff400040000000000000000000000) := (k 5 6 0x1c44b946b30e2a903eaa5212a83e90b1272b38dc48ac7)
set_option maxHeartbeats 0 in
private theorem b590 : ClosedState 218 (0x4001002000050010000000000000000000000, 0x2000000000000000040010705fff400040000000000000000000000) := (k 6 9 0xa392f4b099b3d366513a46b1c2285105d3fb3ccaa90ca598511e4869c55228f2b08acae8e23e5f5f13f95c8d8e9308a51d4b9092b4858ea1)
set_option maxHeartbeats 0 in
private theorem b591 : ClosedState 218 (0x44001002000048010000400000000000000000, 0x2000000000000000000000505fff410040000000000000000000000) := (k 5 7 0x344cb5d1a20aad14e8d12a4cb6520e688d1aad34918a3d965651c32d35a371)
set_option maxHeartbeats 0 in
private theorem b592 : ClosedState 218 (0x44001002000048010008000000000000000000, 0x2000000000000000000000505fff410040000400000000000000000) := (k 5 7 0x710d13c95d53499a8f653895450855ccce21e4559c55225624c7fb5d1e4e28490ab61665)
set_option maxHeartbeats 0 in
private theorem b593 : ClosedState 218 (0x44001002000048010000000000000000000000, 0x2000000000000000000000505fff410040008400000000000000000) := (k 6 8 0xc541a8c388f249ca932a3c42ca9328ad15265314f22a4b2904a6d24fa27499022c54a259a4ce2ab2d22ceba5691542cc5ac8bd4569a1e4651c42f4d1a3c9c68b16caa1)
set_option maxHeartbeats 0 in
private theorem b594 : ClosedState 218 (0x44001002000140010000000000000000000000, 0x2000000000000000000000505fff418040000000000000000000000) := (k 6 9 0xb328e972b22e92e2220aa9ba3a5d1f532465952f0d2b20caad888a69eda656d3d51c95ccd2f370d39081433b9944538a5e6612e3dd4cada66a3cdd46ab)
set_option maxHeartbeats 0 in
private theorem b595 : ClosedState 218 (0x44005002000040010000000000000000000000, 0x2000000000000000000000505fff518040000000000000000000000) := (k 5 8 0xd328e651472921527338c554690d642b6a3cc6660ab4acef33b8885191549918a996ab65)
set_option maxHeartbeats 0 in
private theorem b596 : ClosedState 218 (0x44001082000040010000000000000000000000, 0x2000000000000000000004505fff518040000000000000000000000) := (k 5 8 0x4cccabdb492156c442cd156548a2a4ba5ed64157793e8b30b32669795aa4e211a69af54365)
set_option maxHeartbeats 0 in
private theorem b597 : ClosedState 218 (0x44001002000040010000000000000000000000, 0x2000000000000000000004585fff518040000000000000000000000) := (k 6 9 0x38a5c032915267f5ea84256a928e50af6661c454abe42ab0714b8b32f54204b3faf4fb04d976665ea5d1e073a3c841c52f3355d4caea422ac835991153d2b5482222132a857b37)
set_option maxHeartbeats 0 in
private theorem b598 : ClosedState 218 (0x6001002000048010000400000000000000000, 0x2000000000000000040000505fff410040000000000000000000000) := (k 6 7 0x546b67b23655995070935590311e933db441ec515552612fb8a0494ae22e6cb5d7b97b111596f7514fe8f2b)
set_option maxHeartbeats 0 in
private theorem b599 : ClosedState 218 (0x6001002000048010000000000000000000000, 0x2000000000000000040000505fff410040000400000000000000000) := (k 6 9 0x51cf70cb7d88890cfb0a3985272b50844656a13ee867f22220d56444fb08a32e44f21f6af32eaaa905a52665944499e5564ac2576536d243cb4542c5)
set_option maxHeartbeats 0 in
private theorem b600 : ClosedState 218 (0x206001002000040010000000000000000000000, 0x2000000000000000040000505fff418040000000000000000000000) := (k 6 9 0x11ab92a2a11374d80963694a6d533f107b285ee054923aa4907b2e44f229e53d5365aac34659294d94b41c9ba6d1b0310a34c9b508a90be934692f27d3f5589f4fd2ed1)
set_option maxHeartbeats 0 in
private theorem b601 : ClosedState 218 (0x6001002000040010200000000000000000000, 0x2000000000000000240000505fff418040000000000000000000000) := (k 6 9 0x11115f0d147c3965a5cac5091b46d249b93746c0c2359e15f4d8a90da3846adb2b167a8c443151b039488d20c6515294a1a9b103678a7d456d9495586cac1ac9394b46cb3f)
set_option maxHeartbeats 0 in
private theorem b602 : ClosedState 218 (0x6001002000040010000008000000000000000, 0x2000000000000000240000505fff418040200000000000000000000) := (k 6 8 0xa123656f70975489f15ea939ac73f0a6ca5422a2a4a7f2b46c0c7ba860c595d967e40c81948f74fc62c0e6f690f74e5434fdff7b)
set_option maxHeartbeats 0 in
private theorem b603 : ClosedState 218 (0x6001002000040010000000000000000000000, 0x2000000000000000240000505fff418040200008000000000000000) := (k 6 9 0x12b53c95895bde86ff15b81cdc52cf797a864ad430b2cadef3f7f9035448889f81bde6e2cc4fee3031fed194895abd0d057d1e7f1b093b2a2a27c95a7eab7bbfef66d)
set_option maxHeartbeats 0 in
private theorem b604 : ClosedState 218 (0x4001002000240010080000000000000000000, 0x2000000000000000042000505fff410040000000000000000000000) := (k 6 8 0x689949326f112aa42c909ed42214ad2168da869a284851a265b4a5c3e8ada487fd2543152063294316929498852b56e206a9cde2331)
set_option maxHeartbeats 0 in
private theorem b605 : ClosedState 218 (0x4001002000340010000000000000000000000, 0x2000000000000000042000505fff410040080000000000000000000) := (k 5 7 0x42cbca7a5f3103fcda8d5592f51c1caf8a5d1c93978af9ddfe97)
set_option maxHeartbeats 0 in
private theorem b606 : ClosedState 218 (0x4001002000240010000000000000000000000, 0x2000000000000000042000505fff510040080000000000000000000) := (k 6 8 0x7fa4e6679267552be486d216e4dd367f129b4abcdb03086cc44ba1b330cb21579077faa425cf226479093b484ba16668d5c879234fa17c4bbfc7f9fd42bd)
set_option maxHeartbeats 0 in
private theorem b607 : ClosedState 218 (0x4001022000048010000000000000000000000, 0x2000000000000000042000505fff610040000000000000000000000) := (k 6 10 0x9ed348591d0faa1d35036b29a32e6e83d649e862dbe662668f9b93354c4692e3f8815794347dbe7f1113383835d7e7e13f88ccd461535150d2eff0bd3e94211f5f2220ee7db2cfe565755b47)
set_option maxHeartbeats 0 in
private theorem b608 : ClosedState 218 (0x4001022000040010000000000000000000000, 0x2000000000000000042000505fff618040000000000000000000000) := (k 6 10 0x23b5507f049d1ecb333c92b09fa4e8f65476aa772ca8e8712883e98a7f16508a3ee4657333c91a086d1eab65444caa90cf4fd3611ab9111469f55e2852108d5c89b50ccd2ebd)
set_option maxHeartbeats 0 in
private theorem b609 : ClosedState 218 (0x4001202000040010100000000000000000000, 0x2000000000000000042000525fff610040000000000000000000000) := (k 5 7 0x2229f0c6d44959976988cfc88868903299f8219fe9a7b0409fd3e7f89fa68409feb2b3)
set_option maxHeartbeats 0 in
private theorem b610 : ClosedState 218 (0x4001002000040010100000000000000000000, 0x2000000000000000042000725fff610040000000000000000000000) := (k 6 9 0x31c8d26c9592b369fc9fab24509b1fcdaaca3b8f14d9f8f6127a595921853409fe7f59b2c26d3e26727a9a422a32719f3395893da54d13365ab695d467f11)
set_option maxHeartbeats 0 in
private theorem b611 : ClosedState 218 (0x4001002000040010000000000000000000000, 0x2000000000000000042000525fff610040100000000000000000000) := (k 6 8 0x549e47b9a24fe6663a3407bdc51ab9b4e3c4cdee27d8ecb27e1a271b4897267274ac1c6d33f3c8a6aa2b4cfd1b11)
set_option maxHeartbeats 0 in
private theorem b612 : ClosedState 218 (0x40005002000044012000000000000000000000, 0x2000000000000000004000505fff400040000000000000000000000) := (k 4 5 0x27c288bf330ea1dd3254a8c264eac7)
set_option maxHeartbeats 0 in
private theorem b613 : ClosedState 218 (0x5002000044012000000000000000000000, 0x2000000000000000044000505fff400040000000000000000000000) := (k 6 10 0x13d0da42885aba4c215a62655163b2c24e9615f3191863b2e6e0b2aa5267115e75133053574fa16fa65023d523b96e6624cda24d8e7905d8a8854f824cbf310f3153b8871969907728a4d8f41)
set_option maxHeartbeats 0 in
private theorem b614 : ClosedState 218 (0x5002000244010000000000000000000000, 0x2000000000000000004000505fff400042000000000000000000000) := (k 6 9 0x57a5a890c24b5a28525e26f592ea469b0caa089ca6f7d506b27f89b112a391a7c2665b0db37089548ee711b817471368ee79229314f42b75751b22651e49894f91cb5a293)
set_option maxHeartbeats 0 in
private theorem b615 : ClosedState 218 (0x5002000044010000000000000000000000, 0x2000000000000000004000505fff600042000000000000000000000) := (k 6 11 0x1473d0ef41132428eb2d091abc31c777fcb54612d9f83e672d14b541aba8caf4999415e834d807e7154abd2679)
set_option maxHeartbeats 0 in
private theorem b616 : ClosedState 218 (0x4000100200004c010000000000000000000000, 0x2000000000000000004004505fff400040000000000000000000000) := (k 6 9 0x12b246a49a2a1088cfcaf28e99bfd46fb0e23ea0e2644ad2626552689c4a220c8708a445a28d2f91d13e46b44f6ab)
set_option maxHeartbeats 0 in
private theorem b617 : ClosedState 218 (0x40001002000044010000000000000000000000, 0x2000000000000000004004505fff408040000000000000000000000) := (k 6 9 0x7fd24d3055cc47d1475d2287fa84aba4a7c27ea37f87fccc949fea369838a0ea304ca8ce25155aa4989112243dcc66e28d0794841d312f84fc45473da8d56d1)
set_option maxHeartbeats 0 in
private theorem b618 : ClosedState 218 (0x4000001002000244010000000000000000000000, 0x2000000000000000044004505fff400040000000000000000000000) := (k 5 9 0x889270b579b428d72222a32229b26e93368a3abceef90ab7c85f98b440739ba4e569f)
set_option maxHeartbeats 0 in
private theorem b619 : ClosedState 218 (0x4000001002000044010000000000000000000000, 0x2000000000000000044004505fff600040000000000000000000000) := (k 6 8 0x15136c467e67cac34431e226d0c74989f234c788be66eab0a30afa49b5561fc9fa6e8da8da211146932ab08310e3bac8ff3ea8d8efb)
set_option maxHeartbeats 0 in
private theorem b620 : ClosedState 218 (0x401002000044010000000000000000000000, 0x2000000000000004044004505fff400040000000000000000000000) := (k 6 10 0xa1b4c68a9206931e474926ed1508638a938c8c3d9f337558545f37912324c8660d547c91b60d25a72b07fa48ab18c777c8f95544de9e95d258e13746d472f18eff1f2839fda2fb)
set_option maxHeartbeats 0 in
private theorem b621 : ClosedState 218 (0x1002000044010000000000000000000000, 0x2000000000000004044404505fff400040000000000000000000000) := (k 6 10 0x6387154cc46388d7c8455244e49cd56faab06d7c98e8d95c8c1532940e62524a927c2a4e37d46cb94a656d315e4cdfe0eea38d949959395545091b49638af292b915e46b1df2fb)
set_option maxHeartbeats 0 in
private theorem b622 : ClosedState 218 (0x45002000240010000000000000000000000, 0x2000000000000000004000505fff404040000000000000000000000) := (k 6 7 0x25e932469592b26ef67f071525265784f9173bd2c54838c5cef7b96a8c32c38abf0210689282719694f112c128271b294f2cb1716b7fd069333)
set_option maxHeartbeats 0 in
private theorem b623 : ClosedState 218 (0x45002000040010020000000000000000000, 0x2000000000000000004000505fff604040000000000000000000000) := (k 6 8 0xad15ecb087a4854b247d96d15f5f64cc4ca44a0c0ba77968308ef3355827f2da3db41e83b914f3497d82a68f312be146999dc8b5b139228ca3adb59271)
set_option maxHeartbeats 0 in
private theorem b624 : ClosedState 218 (0x45002000040010000000000000000000000, 0x2000000000000000004000505fff604040020000000000000000000) := (k 6 12 0x1ce46fb149559120835ee82c12fa2ece4ca1926d1744c4558abafd04ba3525a09364d052dbe9592bf412e8afd04c4d5449b26ca651564b87e7538aa428d060ad499c592b7)
set_option maxHeartbeats 0 in
private theorem b625 : ClosedState 218 (0x110041002000040010000000000000000000000, 0x2000000000000000004004505fff404040000000000000000000000) := (k 3 5 0x56b2432cb98ba06d3)
set_option maxHeartbeats 0 in
private theorem b626 : ClosedState 218 (0x100041002000040010000000000000000000000, 0x2000000000000000014004505fff404040000000000000000000000) := (k 6 9 0x4ad3f7dc444fed6524712b68e24f4f2175f88d047d85ecac649115e902c75084bd9288e1463903504e2506228114188af5737d17a1665ed04ce27efb54829eadc455669d062f1b)
set_option maxHeartbeats 0 in
private theorem b627 : ClosedState 218 (0x4000041002000040010000000000000000000000, 0x2000000000000000104004505fff404040000000000000000000000) := (k 6 9 0x2acb931d1705ca062e81b4c15542a4cb4a6941a49f31318e55811502a1222445f2b96485e8bd27edea109f2fc6c57ae5a72b29a1ce2220cff449f232c29b2751a2456511127ccd367ea4a858efb)
set_option maxHeartbeats 0 in
private theorem b628 : ClosedState 218 (0x100000041002000040014000000000000000000000, 0x2000000000000004104004505fff404040000000000000000000000) := (k 5 6 0x1331596391d7fcb45365a91c4c5658e9189f1c5a72b)
set_option maxHeartbeats 0 in
private theorem b629 : ClosedState 218 (0x100000041002000040010000000000000000000000, 0x2000000000000004104004505fff404044000000000000000000000) := (k 6 8 0x11b8b95c8c998af95b4c95ad22576f4691108d3ed357a63bec448ab266ff18e7fcb60e0fa7306a9711a1f4e21f43bdb4aa23499d0d271ab1df618f2328759474af8c77d847a7ec791c4656a1)
set_option maxHeartbeats 0 in
private theorem b630 : ClosedState 218 (0x41002000040010000000000000000000000, 0x2000000000000104104004505fff404040000000000000000000000) := (k 6 8 0xf930a157174450340c1c2228122256be6a2595990a123622819ccac959f2968f9658813e44cdf2fb0af409f32b5c83e9231f529cccac8ba264758195a054355)
set_option maxHeartbeats 0 in
private theorem b631 : ClosedState 218 (0x4000000005002000040010000040000000000000000, 0x2000000000000000004040505fff404040000000000000000000000) := (k 6 8 0x2464b9415951d32bec28d06b725655c8ba0eada8e7a053910fc2bdf29325a972467c87e1dc6160a7e66d3)
set_option maxHeartbeats 0 in
private theorem b632 : ClosedState 218 (0x4000040001002000040010000040000000000000000, 0x2000000000000000004044505fff404040000000000000000000000) := (k 5 8 0x7bc765749217210a3a490b28e42b31562629f9bbe413e5d2568fa984b8f92ed6493d366ed1)
set_option maxHeartbeats 0 in
private theorem b633 : ClosedState 218 (0x4000000401002000040010000040000000000000000, 0x2000000000000000044044505fff404040000000000000000000000) := (k 6 9 0x26e2e53799bec12634d963de925309f699855a0ca2651af9156b35c80fe55a9a7c9192329acd432b)
set_option maxHeartbeats 0 in
private theorem b634 : ClosedState 218 (0x4000000001002000040010000040000000000000000, 0x2000000000000000044444505fff404040000000000000000000000) := (k 6 8 0xa6ae42aee629a84409560a140cada69f2ae1729755825d735711a4dcfea164acc54e62172d38b842d72c990be446d2b6995b2b69bd5df6d1)
set_option maxHeartbeats 0 in
private theorem b635 : ClosedState 218 (0x4000040001002000140010000000004000000000000, 0x2000000000000000004040505fff404040000040000000000000000) := (k 6 9 0x234e651d463f9743ba1669d6c4792e434b656486d1cee2acc73ed0d499c493926266fb0bb07ac8775ae8e18e9321a5b91a0c988adac94d2868e17494ce48eab47dd352737)
set_option maxHeartbeats 0 in
private theorem b636 : ClosedState 218 (0x4000040001002000040010000000004000000000000, 0x2000000000000000004040505fff504040000040000000000000000) := (k 6 8 0x4845349363a6f3113118e71908a318efb0e2977cab423aad2274d90a843891212e77af84be4552266772a444a7da70d)
set_option maxHeartbeats 0 in
private theorem b637 : ClosedState 218 (0x4000000005002000040010000000004000000000000, 0x2000000000000000044040505fff404040000040000000000000000) := (k 6 11 0x253392b42b7d2825b6525d2a29bc7565064b0513bc8d344854b13414e4e2012c6391a0d52c1b2830506a934c2528eccd1b48d065051d0c154d94e29bababc698fb18214b4ef24cce2cb)
set_option maxHeartbeats 0 in
private theorem b638 : ClosedState 218 (0x4000000401002000040010000000004000000000000, 0x2000000000000000044044505fff404040000040000000000000000) := (k 6 8 0x2af5b4f5231a2284d11a25dba8d10afcdd2757073559a634cc2cb56cac26e7f3feae578f931d96fb)
set_option maxHeartbeats 0 in
private theorem b639 : ClosedState 218 (0x4000000001002000040010000000004000000000000, 0x2000000000000000044444505fff404040000040000000000000000) := (k 6 10 0xadf49ca342e51390d356503ecacbe4ad7289894caca6a82c7113a6c86aeb2a84534648c9b99258eaf0fecaa26505567d89f09f44be5a6cb)
set_option maxHeartbeats 0 in
private theorem b640 : ClosedState 218 (0x4000040001002000040010000000000000000000000, 0x2000000000000000004040505fff404040000040004000000000000) := (k 6 8 0xa3e24948e22ad327d1f2246f998a1a892920294ba7c85b1e4251d894a61a12e7f14395ada9b192559374bc2df2ad)
set_option maxHeartbeats 0 in
private theorem b641 : ClosedState 218 (0x4000000001002000040010000000000000000000000, 0x2000000000000000044040505fff404040000040004000000000000) := (k 6 8 0x56cac34c2999c343dc2749956b1d5626c86a7da6cb1327d8891924cae67a48c99a5224dd455a661aaf)
set_option maxHeartbeats 0 in
private theorem b642 : ClosedState 218 (0x400000000005002000040010000040000000000000000, 0x2000000000004000004040505fff404040000000000000000000000) := (k 6 8 0x2824754132bec518f2b715795895d5cc4a8e7a6443f0c65e93168a4c7f92b9692b49a5c2365b418fa44a7e66d3)
set_option maxHeartbeats 0 in
private theorem b643 : ClosedState 218 (0x400000000001002000040010000040000000000000000, 0x2000000000004000004044505fff404040000000000000000000000) := (k 6 8 0x2cd424d089a992b1f6832a69d68cb43eea63edfe34468d7d1a1f2b90a368bed6e1f6d146cb911aab938ff0bd44c6c15f2b36ae5a73d)
set_option maxHeartbeats 0 in
private theorem b644 : ClosedState 218 (0x400000000001002000040010000000000000000000000, 0x2000000000004000004040505fff404040000040000000000000000) := (k 6 8 0xf21f77932b442f52e63cb416ec10b790a65123244cb4d7209b235f71168cf444a926587dcc4a3cb55d3881e5f62a557411564bcb5330d)
set_option maxHeartbeats 0 in
private theorem b645 : ClosedState 218 (0x5002000040010000000000000000000000, 0x2000000000404000004040505fff404040000000000000000000000) := (k 5 7 0x3ec475f6652dc25e4fd5e562a31d9e92322e91be448c87a8c7666d3)
set_option maxHeartbeats 0 in
private theorem b646 : ClosedState 218 (0x4000001002000040010000000000000000000000, 0x2000000000404000004044505fff404040000000000000000000000) := (k 6 10 0x11723a938ab8bb4c7fcb4172f9939178dcc47c91b445a2fb0888b346a4f3750826e8f939548d55868d25377d81b4be5caccf964868cdc4b9472f1122f446be572af1568d8c19ba7da72b)
set_option maxHeartbeats 0 in
private theorem b647 : ClosedState 218 (0x1002000040010000000000000000000000, 0x2000000000404004004044505fff404040000000000000000000000) := (k 5 7 0x14d108ff2fb2b568ad22e599175ecde621316990b939694c53988cdda32d)
set_option maxHeartbeats 0 in
private theorem b648 : ClosedState 218 (0x10220000c0108000200000000000000000, 0x2000000000000000000000101fff400010000000000000000000000) := (k 6 8 0x8898f9ad5c7c8f3330b6ab8ae8d838c553146e674f12109a7edf526234fd648235267112b657024d05aa26f6fd9acbc0963d8bc8894e364842649f1b57e6657c24ca6a9316573f)
set_option maxHeartbeats 0 in
private theorem b649 : ClosedState 218 (0x10220000c0100000200000000000000000, 0x2000000000000000000000101fff400018000000000000000000000) := (k 6 8 0xbd10a23c895ea64484fd5eaa45e8514c84491ebd54ccc3387edec5bd5c0c757179bc5097e669327e4e84ed84ca2f512434b51f22d51b510b5a5a673542e5697)
set_option maxHeartbeats 0 in
private theorem b650 : ClosedState 218 (0x14020000c0100000200000000000000000, 0x2000000000000000000000121fff400010000000000000000000000) := (k 6 11 0x9d1fa1929d90d845a9fb4f24e1f28185b27ab885a7dfa42d3790cc43e4e22f53a4f9274b8469c45f25c60a745ea84204933da7eae24c25d2664d94b742e420e294a049703198a7b88a7d6b2b)
set_option maxHeartbeats 0 in
private theorem b651 : ClosedState 218 (0x200010020000d0100000200000000000000000, 0x2000000000000000000000521fff400010000000000000000000000) := (k 6 9 0x575b8b719d2c5e93a15d215092737075388712f83badd3a2af550e2114851c51b4b57d425b0e20a65b4990d0e3332d4fa97)
set_option maxHeartbeats 0 in
private theorem b652 : ClosedState 218 (0x10020000d0100000200000000000000000, 0x2000000000000000020000521fff400010000000000000000000000) := (k 5 8 0x40c5864e8dd5c40e2b3327b210995b9217ec34a794f81abe9b81fb8b90d94a7c0e9725)
set_option maxHeartbeats 0 in
private theorem b653 : ClosedState 218 (0x10020000c0100000200000000000000000, 0x2000000000000000000000521fff410010000000000000000000000) := (k 6 9 0x46a232518a3163a929699acac485279aa3a0729926a8192850d451d10250cd6560e262abca58a92229f2d88d4bcae8213d4a502a121612e7b95c466eb5)
set_option maxHeartbeats 0 in
private theorem b654 : ClosedState 218 (0x200010020000c0108002000000200000000000, 0x2000000000000000000000101fff400010000200000000000000000) := (k 6 9 0x23a9ad5c15fb0d5d1b0512fabbec2f4815b83e6ae812cce2c90fa3c992282812af2f7d8ec0812cce23717a2dc714097d921c4bd046d2c6e814844088d5e88d4fd5e0b6f)
set_option maxHeartbeats 0 in
private theorem b655 : ClosedState 218 (0x200010020000c0100002000000200000000000, 0x2000000000000000000000101fff400018000200000000000000000) := (k 6 9 0x40d7c9094fab88127ebf050ce13ea3a343babc8cbf13393bdc2a6969986b24e53b78a957c204a682c9e6e97)
set_option maxHeartbeats 0 in
private theorem b656 : ClosedState 218 (0x200010020000c0100002000000000000000000, 0x2000000000000000000000101fff400010000200000200000000000) := (k 4 5 0x7dabc27e969715e1524b4bccc57892aa52f21)
set_option maxHeartbeats 0 in
private theorem b657 : ClosedState 218 (0x10220000c0100002000000000000000000, 0x2000000000000000020000101fff400010000200000000000000000) := (k 5 6 0x2f4a903f553339f98c4349791abd0fd39aa67eaf)
set_option maxHeartbeats 0 in
private theorem b658 : ClosedState 218 (0x10020000c0100002000000000000000000, 0x2000000000000000020000121fff400010000200000000000000000) := (k 6 10 0x55e47031fa57a067b24e49dfa13e9790893c841029f4bbf4f649cb324612e2d93a7c91c0c5e840cd5214f96616fa7cce0725090abd663dc82a925245b274fc4cb74b)
set_option maxHeartbeats 0 in
private theorem b659 : ClosedState 218 (0x10020000c0120000000000000000000000, 0x2000000000000000000000101fff400010002200000000000000000) := (k 5 7 0xe2af4860a9d1025aa7c2d6160ee234f7032d8850e23251a7b5788118ca949ccea1)
set_option maxHeartbeats 0 in
private theorem b660 : ClosedState 218 (0x10020000c0100008002000000000000000, 0x2000000000000000000000101fff400030002200000000000000000) := (k 6 8 0xaf192770fa4e87d96595c155ef92164a71e2bc31a866a49c7ea4f051fa85cde229f0fd49c50d95150ab352693abd)
set_option maxHeartbeats 0 in
private theorem b661 : ClosedState 218 (0x10020000c0100000002000000000000000, 0x2000000000000000000000101fff40003000a200000000000000000) := (k 6 8 0x9ad2c53e6a9882896e570581a7c2053ea585ea74889029f828494c2830de9911a9d648812f5f6af)
set_option maxHeartbeats 0 in
private theorem b662 : ClosedState 218 (0x10020000c0100000000000000000000000, 0x2000000000000000000000101fff400030002202000000000000000) := (k 6 10 0x2dc8e069f0bd4c89740d3e1dd031024a48118440ad4ba9f2dd2c27aaf12ebd0ba88a7e4e09f3509d4b8486970557af417e8199c0e4a13f052064ccfdc29447ba06bf98c2c2757a448f92f55efb)
set_option maxHeartbeats 0 in
private theorem b663 : ClosedState 218 (0x40010020000c0400100008000000000000000, 0x2000000000000000000000101fff400110000000000000000000000) := (k 5 7 0x65b4a74ff1fe9926e4e9ec2fcf611b2b1ed26195368f)
set_option maxHeartbeats 0 in
private theorem b664 : ClosedState 218 (0x40010020000c0400100000000000000000000, 0x2000000000000000000000101fff400110000008000000000000000) := (k 6 10 0x45894205164ba066526e4b9b42a4b620c9b4b840a6c5dc2554881275365d0815488126e6d4da3d173309fa889b4e84ea5c4e85d7da2eca0349144d995176564c842364d31826a5d52b5)
set_option maxHeartbeats 0 in
private theorem b665 : ClosedState 218 (0x10060000c0400100000000000000000000, 0x2000000000000000004000101fff400110000000000000000000000) := (k 5 7 0x49d2b56c1fc9fc551e2c25b1fd3a8325624d3f23e4e26c834b84fd372127e3c96f47c9d1737)
set_option maxHeartbeats 0 in
private theorem b666 : ClosedState 218 (0x40000010020000c0400100000000000000000000, 0x2000000000000000004000105fff400110000000000000000000000) := (k 6 8 0x1274b116fb0f736cdc8393fc8899914ff1f71ba484e9fe27152220f6977da4e12f3746e1623cff0f61027b95cdcfeb5)
set_option maxHeartbeats 0 in
private theorem b667 : ClosedState 218 (0x10020000c0400100000000000000000000, 0x2000000000000004004000105fff400110000000000000000000000) := (k 6 8 0x2688123d12b5026a5d3689846eda9b13944cd657050b62286a116fb7f905136fb44e3715041974c190832a7440d4c90cdcfe4fd1346e2a0ff3746e6b31)
set_option maxHeartbeats 0 in
private theorem b668 : ClosedState 218 (0x10020000c0001100010000000000000000, 0x2000000000000000000000101fff400510000000000000000000000) := (k 6 8 0x4fc97db51303ec8b4188d241c55a1c44d946bf11294ad6aa22a4507eb5a4cd4a684554481a766a2464fe9703948b51372313f94cde2325)
set_option maxHeartbeats 0 in
private theorem b669 : ClosedState 218 (0x10020000c0001100400000000000000000, 0x2000000000000000000000101fff400510000010000000000000000) := (k 5 7 0x115060d5ca39acdc5981fc772b46d471308b9983295c8dafd4725)
set_option maxHeartbeats 0 in
private theorem b670 : ClosedState 218 (0x10020000d0001100000000000000000000, 0x2000000000000000000000101fff400510000410000000000000000) := (k 5 8 0x2ba63351fe89c549983f9166590899899d96a26913328caa574392725)
set_option maxHeartbeats 0 in
private theorem b671 : ClosedState 218 (0x10020000c0001100000000000000000000, 0x2000000000000000000000101fff410510000410000000000000000) := (k 6 10 0x28c45a7c4fa4c257611f7498a87f91e8718a93929110ae1d9113fd1641c46c7fd26f72b51a1c4547fa6e1fc9a0fead38b1656256c592a4e3a69)
set_option maxHeartbeats 0 in
private theorem b672 : ClosedState 218 (0xc000010020000c0020100010000000000000000, 0x2000000000000000000000101fff400511000000000000000000000) := (k 5 6 0x8e4d96c4289b38a2c15ce2a30ae3dd27a48c0cacda7f)
set_option maxHeartbeats 0 in
private theorem b673 : ClosedState 218 (0x4000010020000c0020100010000000000000000, 0x2000000000000000800000101fff400511000000000000000000000) := (k 6 8 0x1fc57a43053fc44c89af32737857871519ec8b41d4c4d8f648f121070507f3dd2ea624f0552e17292da4154b0b6bfa49852fe628983dd2c5b4ae4b1b)
set_option maxHeartbeats 0 in
private theorem b674 : ClosedState 218 (0x30020000c0020100010000000000000000, 0x2000000000000000400000101fff400511000000000000000000000) := (k 3 4 0x5f88b9bcac82a5f21)
set_option maxHeartbeats 0 in
private theorem b675 : ClosedState 218 (0x80010020000c0020100010000000000000000, 0x2000000000000000400002101fff400511000000000000000000000) := (k 5 6 0x11116a7aca4526972f17382d4c4551a948a7a0deb41)
set_option maxHeartbeats 0 in
private theorem b676 : ClosedState 218 (0x10020000c0020100010000000000000000, 0x2000000000000000408002101fff400511000000000000000000000) := (k 6 9 0x4ae7ea3246af105496b31b0da06d9f95d464fe9a28c8dc860a5bc8b2821c48581a925b0aea34682934b3dc4c4dc8ca5cdc3fc8a4a54146cacff51)
set_option maxHeartbeats 0 in
private theorem b677 : ClosedState 218 (0x10020000c0020100400000000000000000, 0x2000000000000000000000101fff400511000010000000000000000) := (k 6 8 0x1932b0c918636324a3948929153b5d0de7fd24b494615e3608b1fdee8dcadfe1ee20e6fab96c7f28d3b35)
set_option maxHeartbeats 0 in
private theorem b678 : ClosedState 218 (0x10020000d0020100000000000000000000, 0x2000000000000000000000101fff400511000410000000000000000) := (k 5 8 0xa327e7f0da24b5d484cb29042c9a24a14f643c6c9588b4ae42ff)
set_option maxHeartbeats 0 in
private theorem b679 : ClosedState 218 (0x10020000c0020100000000000000000000, 0x2000000000000000000000101fff410511000410000000000000000) := (k 6 9 0x274a32d4a8a526d09d98832aca4d2764b2106f3d881c96367f8389ed3b3509d4992b28c9b9edfe4a51b13795a4b1d0bd9fca3ae9254ae4305938909bc9bc461669)
set_option maxHeartbeats 0 in
private theorem b680 : ClosedState 218 (0x12020000c0000100200000000000000000, 0x2000000000000000000000101fff400531000000000000000000000) := (k 6 7 0x5f95d7c4d51a62d2c8324a494ca52e364a4379070540abc95abe418c5a5841a055e18b4b20d3eb5)
set_option maxHeartbeats 0 in
private theorem b681 : ClosedState 218 (0x12020000c0000300000000000000000000, 0x2000000000000000000000101fff400531000200000000000000000) := (k 6 7 0xf71b20a94882b16ee236991a493c163b2b0473f91b1ed5e11b9ad043393595a357e2823dcd56a81)
set_option maxHeartbeats 0 in
private theorem b682 : ClosedState 218 (0x12020000c0000100000000000000000000, 0x2000000000000000000000101fff400531200200000000000000000) := (k 6 8 0x1030b08ad3ca0c9d02af0134b65d2056a13a8dd2c8d9bc10ea64ea0d5e7b0b60da6910294b24fe04e8f7948ecfe2049f2dcad7e93)
set_option maxHeartbeats 0 in
private theorem b683 : ClosedState 218 (0x4000010020000c0000180000000000000000000, 0x2000000000000000000000301fff400531000000000000000000000) := (k 5 6 0x57a6c8b0579ec931b1168f12e22c7b5a844c1482a472946d5e81)
set_option maxHeartbeats 0 in
private theorem b684 : ClosedState 218 (0x10020000c0000180000000000000000000, 0x2000000000000000400000301fff400531000000000000000000000) := (k 6 9 0x45a0440abc0af409fe97270b54bd030b08157a6c2057e3f95e11f052360ca972ec443fa04f61364bafd26444810c5ac9378887f40ad5172b)
set_option maxHeartbeats 0 in
private theorem b685 : ClosedState 218 (0x10020000c0000100000000000000000000, 0x2000000000000000000000301fff400531080000000000000000000) := (k 5 7 0x275374d49b2365245d22502af2569a81fe96819382698c714b80ecfe38a055eb5)
set_option maxHeartbeats 0 in
private theorem b686 : ClosedState 218 (0x40010020000c0001000400000000000000000, 0x2000000000000000000000101fff400110100000000000000000000) := (k 4 6 0x2922f503526e24a6c281)
set_option maxHeartbeats 0 in
private theorem b687 : ClosedState 218 (0x40010020000d0001000000000000000000000, 0x2000000000000000000000101fff400110100400000000000000000) := (k 6 9 0x121165909026502069a6942e0688ab4267034084a517332c261889f47ea1a499330bfb2aa6a3818ff13fa8cde2271)
set_option maxHeartbeats 0 in
private theorem b688 : ClosedState 218 (0x40010020000c0001000000000000000000000, 0x2000000000000000000000101fff410110100400000000000000000) := (k 6 10 0x5ecb48e911968cafb17a0812654703aa8bd026ec3333ec465abf040c0c034ab66e472476595c454613e5e8d226f1114b8aaf5027d2c2889c516b5)
set_option maxHeartbeats 0 in
private theorem b689 : ClosedState 218 (0x50020000c0041000000000000000000000, 0x2000000000000000004000101fff400110100000000000000000000) := (k 4 5 0x484206921934138c0c2266ebd)
set_option maxHeartbeats 0 in
private theorem b690 : ClosedState 218 (0x50020000d0001000000000000000000000, 0x2000000000000000004000101fff400150100000000000000000000) := (k 6 9 0x24ecb4116109b57a0671a085144c2b9662be8271b29d444c71c0a622ca71a09650e3413acd4b6a2715)
set_option maxHeartbeats 0 in
private theorem b691 : ClosedState 218 (0x50020000c0001000000000000000000000, 0x2000000000000000004000101fff410150100000000000000000000) := (k 6 8 0x224af136bd1135e86560cb428e3626ebd4dafc5e91da48af388629353704c9e465579c5160d22567f7ccfc44a9ea4a6e165adc74f938ccd26fb)
set_option maxHeartbeats 0 in
private theorem b692 : ClosedState 218 (0x10020000c4001000000000000000000000, 0x2000000000000000004004101fff400110100000000000000000000) := (k 5 10 0x2e9331128c1c44766e4ae931151ad432888cdd3626e1c44d51d38bfc8ecdcff332bd26fb)
set_option maxHeartbeats 0 in
private theorem b693 : ClosedState 218 (0x10020000c0001000000000000000000000, 0x2000000000000000004004101fff404110100000000000000000000) := (k 6 10 0x752063acd424df2409920f960cb44dd26fb25ac93a857a5c22afc389791c4ea40c712364466e7598b266a237311936d44c5fd262a11189838c0c4751534a931195a8d6aad)
set_option maxHeartbeats 0 in
private theorem b694 : ClosedState 218 (0x10020000c1000200000000000000000000, 0x2000000000000000000000101fff400111100000000000000000000) := (k 6 9 0x40cadbd4819168910206ead2253e971327c83150699132894f8a09f2b729288871819eb3540afc13641bd44da761a3e49b88a3d61a81a055ac913d4d4206630344865127353e420a7195c0d8a8d)
set_option maxHeartbeats 0 in
private theorem b695 : ClosedState 218 (0x10020000c1004000000000000000000000, 0x2000000000000000000000101fff400111300000000000000000000) := (k 6 7 0x27c18df24fa5c26e817d8f94b838a6ef964a6c7d8f705b62c0d7e21a7713a9f4b92713af909d9ac359293)
set_option maxHeartbeats 0 in
private theorem b696 : ClosedState 218 (0x10020000c1008000000000000000000000, 0x2000000000000000000000101fff400115300000000000000000000) := (k 6 8 0x22426df693bd44151222691a358b291314498b1b05ea4c102835ea6c7aa65f61069b05f7aa65930d)
set_option maxHeartbeats 0 in
private theorem b697 : ClosedState 218 (0x10020000c1000000000000000000000000, 0x2000000000000000000000101fff40011d300000000000000000000) := (k 6 8 0x7f4ebd40cb2d4ba0a8907f41883325161dc7d8899ba2d3a4343d66e2748146df61272ba0c7164a2d36b7)
set_option maxHeartbeats 0 in
private theorem b698 : ClosedState 218 (0x10020000c0040010000000000000000000, 0x2000000000000000000000101fff401111100000000000000000000) := (k 6 10 0x2248127c4f8895e88f1c457ab43d4aa89409ec8881889a894457a2f494912f540a0c12f2706f2ba82b77a838c34102411367a94bd50623c47904716289b97c2f83990507212047a9c5128b)
set_option maxHeartbeats 0 in
private theorem b699 : ClosedState 218 (0x10020000c0800010000000000000000000, 0x2000000000000000000000101fff401151100000000000000000000) := (k 5 8 0x97206b70810f4fb3f92e25cf6ad1211fe7181835bd4c924a4294502086cb45135b1435a353ea3)
set_option maxHeartbeats 0 in
private theorem b700 : ClosedState 218 (0x10020000d0000010000000000000000000, 0x2000000000000000000000101fff401951100000000000000000000) := (k 6 9 0x818ee3d47a916a61cc5948a75206f5a0c34494389d61a1030d3eabc1d55e2bdea44c713b86f0f69381ab43e88b7a826bd4869f55ebd)
set_option maxHeartbeats 0 in
private theorem b701 : ClosedState 218 (0x10020000c0000010000000000000000000, 0x2000000000000000000000101fff411951100000000000000000000) := (k 6 10 0x27c4daf496885cb55e9700fd90a0d124449338a2c1e48d45c6d6e1fcbd26c8b17a49a751b29e07afd4b8f53cc355efb)
set_option maxHeartbeats 0 in
private theorem b702 : ClosedState 218 (0x10020000d0024000000000000000000000, 0x2000000000000000000000101fff401111110000000000000000000) := (k 5 7 0x17e8110238a1c9b9594b5462052521a7157a6c26e36a050d3f8978f6814355e93)
set_option maxHeartbeats 0 in
private theorem b703 : ClosedState 218 (0x10020000d0004000000000000000000000, 0x2000000000000000000000101fff401131110000000000000000000) := (k 6 9 0x61136499c49b89b07eca66ea37a8ada4c9b57a04205462b741011d027f95a4e7b49c0c13d9a966424de2222b0d3889b88aa322a9387157a6cb0a1a4acf59ba4d02f9)
set_option maxHeartbeats 0 in
private theorem b704 : ClosedState 218 (0x10020000d0000000000000000000000000, 0x2000000000000000000000101fff401115110000000000000000000) := (k 6 9 0x17a408b58882fd4703206b538c9422ab995c7b4d88340c3ea5d6a06124a8157a6c928fab74ec345989b24b53578b30b394abc5f9f213520a5b2959a8d1a09b374343882c8fd23506b340a8d6af5)
set_option maxHeartbeats 0 in
private theorem b705 : ClosedState 218 (0x10020000c0000000010000000000000000, 0x2000000000000000000000101fff411111110000000000000000000) := (k 6 8 0x86a2a27ea0c85eaaf093a0c9badcaf7ac1428deabf0af1b91315eb323c9b379f61267f03fa4e57030459aa8d7ead)
set_option maxHeartbeats 0 in
private theorem b706 : ClosedState 218 (0x10020000c0000000000000000000000000, 0x2000000000000000000000101fff411111110010000000000000000) := (k 6 8 0xbd26a24d0362afc568611c47a8ee9d57bec2b6c224f3116ec524239ab66e0a328cc4ad948c524e90bd4234e226e8526e89ce42becb6128cc53b05)
set_option maxHeartbeats 0 in
private theorem b707 : ClosedState 218 (0x100a000044002100000000000000000000, 0x2000000000000000000000101fff480010000000000000000000000) := (k 6 9 0x3fc8d1fe990927f8aec7436c14ba0f66111aab96d3311a889b66a9f1fa4fc1fa879f97622a92569a8439a426335469462a2232d48e0e44446c14dac7)
set_option maxHeartbeats 0 in
private theorem b708 : ClosedState 218 (0x100a000040002140000000000000000000, 0x2000000000000000000000101fff484010000000000000000000000) := (k 6 8 0x5999c2fd575989517eb315f579596c4952717e5ecd60f3326a42c19e7ea9aa448e4b352890b0713bcd566c7)
set_option maxHeartbeats 0 in
private theorem b709 : ClosedState 218 (0x40000100a000040002100000001000000000000, 0x2000000000000000000000101fff484010040000000000000000000) := (k 6 8 0xad123abcad07115959112b60f4922a31cfd8989583cf4828c74c8c72cd1b310927f89512a6db48b37e8ff9993712b46c8d8f25)
set_option maxHeartbeats 0 in
private theorem b710 : ClosedState 218 (0x2000100a000040002100000001000000000000, 0x2000000000000000400000101fff484010040000000000000000000) := (k 6 9 0x59a344a87ea552546ca49292a1261b54d1a4947fa54d31d02ed862a0f6acd1e4abd10a2b62ac90f64a54927e1c62b614c4db05)
set_option maxHeartbeats 0 in
private theorem b711 : ClosedState 218 (0x100a000040002100000001000000000000, 0x2000000000000000420000101fff484010040000000000000000000) := (k 6 8 0x17eb327b0720e5ed4c8390536915223075e8216228d2f567491924b62622a94a0a9320b11988bd1177b17b3317afd105369522fcb30e66d46b1e4b3f)
set_option maxHeartbeats 0 in
private theorem b712 : ClosedState 218 (0x100a000040002100000000000000000000, 0x2000000000000000000000101fff484010040000001000000000000) := (k 6 9 0x54c9454ca46392b9484acae620e29bc949bcf4929929bca67e6d1527f97eb32269a831c7f2f495139f85706e699b43c89b39afc36a3e5715)
set_option maxHeartbeats 0 in
private theorem b713 : ClosedState 218 (0x1100a000040102000000000000000000000, 0x2000000000000000000000101fff480010100000000000000000000) := (k 5 7 0x839674924e4ddfa24a8d3f57a24b3754cfc9192389a62f9)
set_option maxHeartbeats 0 in
private theorem b714 : ClosedState 218 (0x100a000040102002010000000000000000, 0x2000000000000000000010101fff480010100000000000000000000) := (k 5 9 0x1a645525c390b82da457d5e565b12b7f95e19cff5988f2bdf2fd)
set_option maxHeartbeats 0 in
private theorem b715 : ClosedState 218 (0x100a000040102000010000000000000000, 0x2000000000000000000010101fff480010102000000000000000000) := (k 6 9 0x7ca7a234369673daba14475297cb2c2a26d46af4698a936842d548ec96662cc5450a65be5fa6111daa87cb4e7a1294751ed38691522b0715269caec23e45b2d68216c549b66275)
set_option maxHeartbeats 0 in
private theorem b716 : ClosedState 218 (0x10000100a000040102000000000000000000000, 0x2000000000000000000010101fff480010100010000000000000000) := (k 5 7 0xc90b67ea4c54932829231fa937c984324f95784a52b2b1930d0fd4abe52651)
set_option maxHeartbeats 0 in
private theorem b717 : ClosedState 218 (0x100a000040102000000000000000000000, 0x2000000000000000100010101fff480010100010000000000000000) := (k 6 8 0x64acc257238ebe4145326483ea4c855e8fd26464a15f21331d32448e3a1b62af938d449fa929e8b54ce1a5853316628ad65741)
set_option maxHeartbeats 0 in
private theorem b718 : ClosedState 218 (0x100a000044003000000000000000000000, 0x2000000000000000000000101fff480110100000000000000000000) := (k 6 7 0x389a4504713494483a641848a5547ed04e223a6f2833565be441e6a1b465505f20e32d1f236cde7f11)
set_option maxHeartbeats 0 in
private theorem b719 : ClosedState 218 (0x500a000040003000000000000000000000, 0x2000000000000000000000101fff484110100000000000000000000) := (k 6 9 0x2d465d544969632eaa6523a711253287d194c2474e35104995e57648957ccc416757524ea3f4c2175392aa186cafd3287e932610fd65932514a8b525e7facc2cafd95be45ac54e341)
set_option maxHeartbeats 0 in
private theorem b720 : ClosedState 218 (0x100a000040003000000000000000000000, 0x2000000000000000000004101fff484110100000000000000000000) := (k 6 9 0x5051126a06f8899c649c441e6a996388d26f3511a9a9841c55e9b9d5fb310cb1856140a2226431cc3114a89915ea4c744fe2a30c44e325)
set_option maxHeartbeats 0 in
private theorem b721 : ClosedState 218 (0x500a000040002010000000000000000000, 0x2000000000000000000000101fff480111100000000000000000000) := (k 5 7 0xb51cc3696a9b0951c68250662fd2a20e495bfe824d66283863cd5f2c5)
set_option maxHeartbeats 0 in
private theorem b722 : ClosedState 218 (0x100a000048002010000000000000000000, 0x2000000000000000000004101fff480111100000000000000000000) := (k 5 7 0x49afc7d0e21c4ee65ab41c4da41d313a90748cc2950e2247138884f113398f26f658f91eceec5)
set_option maxHeartbeats 0 in
private theorem b723 : ClosedState 218 (0x100a000040002010000000000000000000, 0x2000000000000000000004101fff488111100000000000000000000) := (k 6 9 0xa23db144dd0788a62950c589842e3a474e3610f741135a98859b5353f653314acac27a1b4fd98abd2a32d5a4444467a3eccc88bf58af9)
set_option maxHeartbeats 0 in
private theorem b724 : ClosedState 218 (0x100a000050002000000000000000000000, 0x2000000000000000000000101fff480111110000000000000000000) := (k 6 7 0xfd1c56a4ec341d90b3f62617e22cde9338ab486a2a2668b3a8719392b1d43786d47a4da64aca0a233d0639be2231cbf96cc61695)
set_option maxHeartbeats 0 in
private theorem b725 : ClosedState 218 (0x100a000040002000000000000000000000, 0x2000000000000000000000101fff490111110000000000000000000) := (k 6 10 0x9ac345049a9615067a4d6635724886d049a90baa91b570c3692d89f0b63aabdfa950e63c90a32cea4e88f2fd26ad)
set_option maxHeartbeats 0 in
private theorem b726 : ClosedState 218 (0x80001100a000040000080000000000000000000, 0x2000000000000000000000101fff480012000000000000000000000) := (k 6 9 0xb55a4f924e27b5396c2ca695fa18c54d6a618b2dadcc42ce0613f369669bb5853687034d6165653327aa8cd49987bc7cfc368b53d823d429b18a7bc487985c0eb725)
set_option maxHeartbeats 0 in
private theorem b727 : ClosedState 218 (0x1100a000040000080000000000000000000, 0x2000000000000000800000101fff480012000000000000000000000) := (k 6 8 0x12931c50e5b2312931e5b1320a6993614363d7d278595313335ae6b73124eaf93350c63cfe5a57d27828b91ec3693f94a6e4725)
set_option maxHeartbeats 0 in
private theorem b728 : ClosedState 218 (0x2000140a000040000180000000000000000000, 0x2000000000000000000010101fff480012000000000000000000000) := (k 6 9 0x17c3fc3fc9a633d855e6e5d4d9842358e1829fdbcb2d2dfa24646cdc60ae6ae9315b4fe6e525371d8ff49d53269fc26e5d4586524ea9934f6c5)
set_option maxHeartbeats 0 in
private theorem b729 : ClosedState 218 (0x42000100a000040000180000000000000000000, 0x2000000000000000000010501fff480012000000000000000000000) := (k 6 10 0xbf22c63eca14ba1a4b69b7840a56af2915b91a96b7aceff29622da7530546ae8d919034b557ad8612d41fcd2544da25c30b04e65509956b16d337)
set_option maxHeartbeats 0 in
private theorem b730 : ClosedState 218 (0x2040100a000040000180000000000000000000, 0x2000000000000000400010501fff480012000000000000000000000) := (k 6 9 0xb69323481044d25022a2a091a9320437870fd2652a093a5ca491bfe4a63cc718affa48b5c2c5beb2b5c9c5aed29fbf66e69137ac8977f9492250353)
set_option maxHeartbeats 0 in
private theorem b731 : ClosedState 218 (0x2000100a000040000180000000000000000000, 0x2000000000000000400410501fff480012000000000000000000000) := (k 5 8 0x4bd64629279e849c4dfb4124a3fc25525ae860c5662934681fe4b031238ad5d0329)
set_option maxHeartbeats 0 in
private theorem b732 : ClosedState 218 (0x400100a000040000180000000000000000000, 0x2000000000000000020010101fff480012000000000000000000000) := (k 6 8 0x42d2312eaed642972fa49379fc744dcfe2693148cc21ecff62c142973fb28c74cc9ba4c52e6e9f9fe07290d307fa59ee521a35b7f93d5449ee045990b5f83f9ed5a5a4b54dc0e6f35)
set_option maxHeartbeats 0 in
private theorem b733 : ClosedState 218 (0x100a000040000180000000000000000000, 0x2000000000000000024010101fff480012000000000000000000000) := (k 6 9 0x474bf23a63a532d0f72308adf523468c726491a2a819a92f1fabdc9c4d9373dc8e0a13591d5c4d6ca1699acde070b94cc491845a3496a46bda0a522de93a6f0b0fe31e5a9ba2c9b91e409ee6b13)
set_option maxHeartbeats 0 in
private theorem b734 : ClosedState 218 (0x100a000040100080000000000000000000, 0x2000000000000000000010101fff480012100000000000000000000) := (k 6 11 0x498d1358544b69395a342966b42e06494928b6fd1fb2b0c1b2a070b49afc0a935a0606b51a220646a0416e972308d3f69640e1693988af1fe8b15555e1616552686ab96cc7469652af297ea4e5705)
set_option maxHeartbeats 0 in
private theorem b735 : ClosedState 218 (0x100a000140400080000000000000000000, 0x2000000000000000000010101fff480112100000000000000000000) := (k 5 7 0x6156c9a9354bcdc4e9359bc9c2d65b1305b583379ac8c23d2a4693d1850a2353b25)
set_option maxHeartbeats 0 in
private theorem b736 : ClosedState 218 (0x100a000140000080000000000000000000, 0x2000000000000000000010101fff480512100000000000000000000) := (k 6 9 0x63c8c4eacc609a65fa0a4dcf944c0b646cde6b2342d5caa96a0e46916a81469f215a5ac960b490b52e90a16a5d948852b5f20d2ad2d60b2d)
set_option maxHeartbeats 0 in
private theorem b737 : ClosedState 218 (0x100a000041000080000000000000000000, 0x2000000000000000000010101fff580112100000000000000000000) := (k 6 10 0x12726e3fd314a98a8d12621a9b3684752b4ac357a55481ca51d56b4c216ae266853fc8ec3692089254ad36da44d88ecacb75710656cce06bf15b4deaa6284d4be9bab66305)
set_option maxHeartbeats 0 in
private theorem b738 : ClosedState 218 (0x100a000040000090000000000000000000, 0x2000000000000000000010101fff581112100000000000000000000) := (k 6 8 0x893145260aad18a2bd123145f96b0d28d0493a2616882ab4852be4610581ab4af9acc42d6062d55e81)
set_option maxHeartbeats 0 in
private theorem b739 : ClosedState 218 (0x100a000040000080000000000000000000, 0x2000000000000000000010101fff581112110000000000000000000) := (k 5 8 0x10d105a098448d055795b311312fd5a810c224b034090d0bf34e1b411125f98b312e85aa055aa9)
set_option maxHeartbeats 0 in
private theorem b740 : ClosedState 218 (0x500a000050000000000000000000000000, 0x2000000000000000000000101fff480012080000000000000000000) := (k 6 10 0x57cd52d26217f039a896cd62656c549a74b97c542ce8234cb2bf6972917e254194c23ba4c8bb6854d0457d5457ad5fa6994b4dc208e341103a5857d2eaf310952056657b066b2b)
set_option maxHeartbeats 0 in
private theorem b741 : ClosedState 218 (0x10000100a000050000004000000000000000000, 0x2000000000000000000004101fff480012080000000000000000000) := (k 6 8 0x42e5a8b56837a569354b1c508a941885ab431e164a656a149afc2d98e27aa9b1d37256a5ca4fe2529f9fd16b3)
set_option maxHeartbeats 0 in
private theorem b742 : ClosedState 218 (0x10000100a000050100000000000000000000000, 0x2000000000000000000004101fff480012084000000000000000000) := (k 4 4 0x1d47ca14ab98f0530b15)
set_option maxHeartbeats 0 in
private theorem b743 : ClosedState 218 (0x10000100a000050000000000000000000000000, 0x2000000000000000000004101fff480112084000000000000000000) := (k 6 8 0x6f85b1c63afc9b93f2f895a166d5facc5f8bf63935455520e2c722260ca5667f18e22d529d07b5f9290fe54df27b2528b57824ccb2913750885cdd26815982bd32479ec2bf432bf2d85a2d8ead)
set_option maxHeartbeats 0 in
private theorem b744 : ClosedState 218 (0x2000100a000050100000000000000000000000, 0x2000000000000000100004101fff480012080000000000000000000) := (k 5 7 0x21729049acc9a94bf410b409f355a8c5434d51408b9a0682215433d)
set_option maxHeartbeats 0 in
private theorem b745 : ClosedState 218 (0x2000100a000050004000000000000000000000, 0x2000000000000000100004101fff480112080000000000000000000) := (k 5 6 0x11594a5a48d6b55e6b55161408af6083f84726a7f2facd433d)
set_option maxHeartbeats 0 in
private theorem b746 : ClosedState 218 (0x2000100a000050000000000000000000000000, 0x2000000000000000100004101fff480116080000000000000000000) := (k 6 11 0x8540982b308f638115369c58e4aa4d7e578bf1529a9844a6daad9299b9fd6611549a54af1274aa2abd10e11c574f68d2f92622a4297c6090a953face7aa1)
set_option maxHeartbeats 0 in
private theorem b747 : ClosedState 218 (0x100a000050000000000000000000000000, 0x2000000000000000120004101fff480012080000000000000000000) := (k 5 8 0x2cc569acb0923ad9ec9f83dafe6a22a9aa5b555687cc55724b53f0b957be494cd67b13)
set_option maxHeartbeats 0 in
private theorem b748 : ClosedState 218 (0x400100a000040400100008000000000000000, 0x2000000000000000000000101fff490012080000000000000000000) := (k 5 8 0x25aa5cf515126095029d0919452645b1c4592b65bfc2067bc4836ace1665495d863b37)
set_option maxHeartbeats 0 in
private theorem b749 : ClosedState 218 (0x400100a000040400100000000000000000000, 0x2000000000000000000000101fff490012080008000000000000000) := (k 6 9 0xc71ea2c9b13626e6663a7423b2b3284dcdb6926efd5996931e2a18f05135469958ecde7e0b72b1ec9ba6e4693)
set_option maxHeartbeats 0 in
private theorem b750 : ClosedState 218 (0x2000100a000040400100000000000000000000, 0x2000000000000000004000101fff490012080000000000000000000) := (k 6 9 0x1398ad842476196849eeb6d9ab443fd164d8b51367ec151212a54c9a813fcfe0b32a3372acd491c1440c55274926e5f87f22b614e415e6e99409fe0ab1d182099304ab1db4cd48e9a696c55273d)
set_option maxHeartbeats 0 in
private theorem b751 : ClosedState 218 (0x100a000040400100000000000000000000, 0x2000000000000000024000101fff490012080000000000000000000) := (k 5 7 0x13d2929ec744467ab511da4c549ea933511e4fe6e9189d2233d5265b13)
set_option maxHeartbeats 0 in
private theorem b752 : ClosedState 218 (0x100a000040500000000000000000000000, 0x2000000000000000000000101fff490012180000000000000000000) := (k 4 6 0x959668d2164eafc99b4c68a7231e822764b05)
set_option maxHeartbeats 0 in
private theorem b753 : ClosedState 218 (0x100a000040400000000000000000000000, 0x2000000000000000000000101fff490112180000000000000000000) := (k 6 10 0x2fcb32d422283ad532608bf2bc40ad5133d12a22b1154c9412b30d0454a057e4943769844a642c95354a056b0d09a2242265f0d4d90d2742fc7ecbcce22444d12fd42a5d66d1)
set_option maxHeartbeats 0 in
private theorem b754 : ClosedState 218 (0x500a000040040000000000000000000000, 0x2000000000000000000000101fff490412080000000000000000000) := (k 4 6 0x13526a546ee4fe529ba043892944865a052f41)
set_option maxHeartbeats 0 in
private theorem b755 : ClosedState 218 (0x100a000040040000000000000000000000, 0x2000000000000000000004101fff490412080000000000000000000) := (k 6 9 0xff15e8107b3fa842bd3f4492d91d041373f8889765aa4b0a7e918224718ed2450a233d8389b1367b17294c1c4195e23d372392c0c1024b4e32b0e24458b253d95f20c43cdc38c1d16c7)
set_option maxHeartbeats 0 in
private theorem b756 : ClosedState 218 (0x100a000040000100000000000000000000, 0x2000000000000000000000101fff490452080000000000000000000) := (k 6 9 0x23c91abc0da9311e7f3dafc5f8bf131a0abe662fc2b8f6af20a8924cda102cb0e2a9a52af05720536bf3fc0c20aaf6590520aaf2b516c7)
set_option maxHeartbeats 0 in
private theorem b757 : ClosedState 218 (0x100a000040008000000000000000000000, 0x2000000000000000000000101fff490452180000000000000000000) := (k 6 9 0x24ac726c96a5c9292a254c728651e564b8590d4d898b1d0d038c8d8f25214f6bf2460e25cc9d230e22b4b09c4ff03216c7988586627f0bf2b6623f572f931e5705)
set_option maxHeartbeats 0 in
private theorem b758 : ClosedState 218 (0x100a000040000000000000000000000000, 0x2000000000000000000000101fff49045a180000000000000000000) := (k 6 8 0x5fccc4c60ac7095315a623c92903a590385a0c21a4d81a6d7ea904466a7b5f8d30f6bf3c9310bf3f98f119686d1163db1c3698e126bf40cac499962fe061e4bf63cc60aad)
set_option maxHeartbeats 0 in
private theorem b759 : ClosedState 218 (0x900003002000048000080000000000000000000, 0x2000000000000000000000109fff480010000000000000000000000) := (k 6 9 0x8898393d7c2e652a9a3655437d4e4f8f0f665ad640c3d9411ed5af54087b498adaab039a8b4b5a6a54e2287)
set_option maxHeartbeats 0 in
private theorem b760 : ClosedState 218 (0x800003002000048000080000000000000000000, 0x2000000000000000100000109fff480010000000000000000000000) := (k 6 8 0xb902a97526a10f5409420b63da4cf544d6c56972252935082d5ead13d850bd5134d111b7905ab8a91ec5d15688ab5eaf9)
set_option maxHeartbeats 0 in
private theorem b761 : ClosedState 218 (0x800003002000048800000000000000000000000, 0x2000000000000000000000109fff480010080000000000000000000) := (k 5 8 0x2b4b31113e49d9caac7c9111ec6f16d339c91293)
set_option maxHeartbeats 0 in
private theorem b762 : ClosedState 218 (0x880003002000048000000000000000000000000, 0x2000000000000000000000109fff480810080000000000000000000) := (k 5 8 0x9713a62aac4d5965365a928ab7a9bc2adeb1b15b9583e5577d3262757)
set_option maxHeartbeats 0 in
private theorem b763 : ClosedState 218 (0x800003002000048000000000000000000000000, 0x2000000000000000080000109fff480810080000000000000000000) := (k 6 8 0x32417d328b24c1539cc9e623d5f2ab0960a64b5e864ab4f62b450af51612ea94982b4f6972cc4956a1969756a644b8937aaf6de7f)
set_option maxHeartbeats 0 in
private theorem b764 : ClosedState 218 (0x810003202000040000080000000000000000000, 0x2000000000000000000000109fff488010000000000000000000000) := (k 5 8 0x5a482860a867b5715782dbc2d2a159c9416e5fa05f2f5036afed22fe6731)
set_option maxHeartbeats 0 in
private theorem b765 : ClosedState 218 (0x800003202000040000080000000000000000000, 0x2000000000000000010000109fff488010000000000000000000000) := (k 6 9 0x4f48dbd4278ff3126a98c942a46295ac13985acd5724d5251eb59408dc7ca5613550ace4a24b694ce635527a3e5ea929115045fcce6279)
set_option maxHeartbeats 0 in
private theorem b766 : ClosedState 218 (0x800003202000040000000000000000000000000, 0x2000000000000000000000109fff488010080000000000000000000) := (k 6 10 0xc94d859b269e6f1251ed360aea126a92b25660f69b0d10d394bd5f2b704a4aec992acede064ab4a6ad4f69baf9fc92925ae8ba4ad25136509742665289b493153c899996abf)
set_option maxHeartbeats 0 in
private theorem b767 : ClosedState 218 (0x800013002000040000080000000000000000000, 0x2000000000000000000000309fff488010000000000000000000000) := (k 6 10 0x7a89792d44496b6546576f04f55ac195d5c6292b315425a8aba4c98b15a64ac7a9d52e2d45a656a9a84ff271313166b1b0a9b05a217e3d6d23f70ac19593d4b5f333)
set_option maxHeartbeats 0 in
private theorem b768 : ClosedState 218 (0x8000820003002000040000080000000000000000000, 0x2000000000000000000010309fff488010000000000000000000000) := (k 5 7 0x3e4fd474127331f25b4b8a112e50b0482be517270bd4b8817c856a049e8a1949cd82d3)
set_option maxHeartbeats 0 in
private theorem b769 : ClosedState 218 (0x8000800003002000040000080000000000000000000, 0x2000000000000000020010309fff488010000000000000000000000) := (k 6 9 0xbeb1e2d92e182d13e5172708929b3516ef9698b710560b442aed215681a6cd434d6e9aa6634ed6f9938ad889a6cd636f5)
set_option maxHeartbeats 0 in
private theorem b770 : ClosedState 218 (0x800003006000040000080000000000000000000, 0x2000000000008000000010309fff488010000000000000000000000) := (k 6 8 0x93097468b7a88f9b7ca45be6a5ac6c558b5af4b6314ab25dfa5a85b2be9716e433fc9c2f4f9499293e5025048bd3469be6d63e6b333)
set_option maxHeartbeats 0 in
private theorem b771 : ClosedState 218 (0x800003002000040000080000000000000000000, 0x200000000000800000001030dfff488010000000000000000000000) := (k 6 8 0x24c8d87369adc898bf929252ada68dcd49296e12bafc9d263055b1a693da48d8ab93cc66b8f0b60b78f7e92b16cfe25697998f9102c14953169b2caaa4e3456a1f32b14d8bcc6672d)
set_option maxHeartbeats 0 in
private theorem b772 : ClosedState 218 (0x800003002000040000000008000000000000000, 0x2000000000000000000000309fff488010080000000000000000000) := (k 6 8 0x17e5a95a22e4aeee995bb4c1f6b72194d52d6616c598b35ba2ede26c8bafc9c57ea63d62e09ea56ea26cafa4deac11eaaabe65733)
set_option maxHeartbeats 0 in
private theorem b773 : ClosedState 218 (0x800003002000040000000000000000000000000, 0x2000000000000000000000309fff488010080008000000000000000) := (k 6 11 0x22e1f28b9388bc6c3d62e166ab29b350ab7abe64e55e668ba79bc5983e49e4e4959ccbeab125458fd55e56976989aaf41fb3545d3645d56f58dcbc5983e57a8dacc49cad2e2248b8a195a4da6bf)
set_option maxHeartbeats 0 in
private theorem b774 : ClosedState 218 (0x10180003002000048000000000000000000000000, 0x2000000000000000800000109fff480010000000000000000000000) := (k 6 9 0x574b2aff1b2be2f6f5b395fb9c9c558ab3391315667209650a132d5626a51102b949dcc8ba52f5168a132d0f63)
set_option maxHeartbeats 0 in
private theorem b775 : ClosedState 218 (0x10080003002000048000000000000000000000000, 0x2000000000000000900000109fff480010000000000000000000000) := (k 5 8 0x1293f5615ec28f0522aadb08c92c25c9128112e44a867b131fa658f91f294d8d6fa1a56f5)
set_option maxHeartbeats 0 in
private theorem b776 : ClosedState 218 (0x80003002000048000000000000000000000000, 0x2000000000000010800000109fff480010000000000000000000000) := (k 6 8 0x13d2748aa62930b0a84d189850a5c4ec864b2d2c24565615b98a4b35a889aa73134942647149cc68e4c49d08a9957255a4e9b05)
set_option maxHeartbeats 0 in
private theorem b777 : ClosedState 218 (0x80000003002000048800000000000000000000000, 0x2000000000000000880000109fff480010000000000000000000000) := (k 6 9 0x4bad444abd327b0664e489c54b34eaac2e55e28498a4a286ca1e47d9cb24e224aa12acba2855b3e44e6f6b0cc53293)
set_option maxHeartbeats 0 in
private theorem b778 : ClosedState 218 (0x80000003002000048000000000000000000000000, 0x2000000000000000880000109fff480810000000000000000000000) := (k 6 9 0x568774ca2c54a4c4a9433ed312f8d112ac935aac2b6561c5ea4564a5e93217a8b24ebe7f05c91649b24b64c489a4a5cd5f98b24de1423d8e3154c556af)
set_option maxHeartbeats 0 in
private theorem b779 : ClosedState 218 (0x8003002000048000080000000000000000000, 0x2000000000000080880000109fff480010000000000000000000000) := (k 6 7 0x2624c6562c77f89aac286be454f91ed564c5111963f926a14bcb4a68ab25e26958ab12b49d7e6305)
set_option maxHeartbeats 0 in
private theorem b780 : ClosedState 218 (0x8003002000048000000000000000000000000, 0x2000000000000080880000109fff480010080000000000000000000) := (k 6 11 0x5724a4c9bc2a52612b31495561424cb2c0c7154c4995697a8b0c91969754a4cff5f0fbb7864cc4b7aaea61394f5f78f27a24c992ae266fab84f657153e45ed83958c9b987da64c925cc6beaf)
set_option maxHeartbeats 0 in
private theorem b781 : ClosedState 218 (0x3002000048000000000000000000000000, 0x2000000000000080888000109fff480010000000000000000000000) := (k 6 11 0x17f639494157e6743156a1c4c1337aa0535bfabe2d753969532beaf6484d529a0d0d7f3117e5d5414e533af9151539ccb459d06df2b)
set_option maxHeartbeats 0 in
private theorem b782 : ClosedState 218 (0x80000000100083002000040008000000000000000000000, 0x2000000000000000800000109fff488010000000000000000000000) := (k 4 5 0x12d099b5926d30e2ad972c9)
set_option maxHeartbeats 0 in
private theorem b783 : ClosedState 218 (0x80000000100003002000040008000000000000000000000, 0x2000000000000000800080109fff488010000000000000000000000) := (k 6 11 0x2434b17b1614a62b3395899ca5f25a47f4ce062672b13394be44cd3a8dc0c8222abd88abee672b3e469a0b0339d3c81905909215592b4cd03b08aaaa45564255cb6a747)
set_option maxHeartbeats 0 in
private theorem b784 : ClosedState 218 (0x100003002000040008000000000002000000000, 0x2000000080000000800000109fff488010000000000000000000000) := (k 6 9 0x6fb9d4c2cd1b4a6977f2724e6560f2aacac95d4d3b5f14bc7a6a5a4c0c85932f17e4a5532a7736992956c9aae5931710513281a99050994481cec32b49b4d7347)
set_option maxHeartbeats 0 in
private theorem b785 : ClosedState 218 (0x80100003002000040008000000000000000000000, 0x2000000080000000800000109fff488010000000000002000000000) := (k 5 8 0x4cc59c8503136324f617a7b226ff5309d1857a24d924ad030bf2a293b291321b0aa6b9)
set_option maxHeartbeats 0 in
private theorem b786 : ClosedState 218 (0x180003002000040008000000000000000000000, 0x2000000080000080800000109fff488010000000000002000000000) := (k 4 6 0x2fb2746cb48274ee44e06434b)
set_option maxHeartbeats 0 in
private theorem b787 : ClosedState 218 (0x100003002000040008000000000000000000000, 0x2000000080000080880000109fff488010000000000002000000000) := (k 6 10 0x4cd8f17d99d7c2ae0a2a45a70b059a95305b0b6b92ae6b692a721a5899a425ccf59ad2efe48441d4c7c849af4c9be8c9a98a9193210f649cac4f9277d1935311ae48899249aaebf27)
set_option maxHeartbeats 0 in
private theorem b788 : ClosedState 218 (0x4003002000040008000000000000000000000, 0x2000000000000000900000109fff488010000000000000000000000) := (k 6 9 0x2744ea8426a5225733302a3a4f214ea5c99857d73111331fc99a76dec94a657152969493a29682ae526b3)
set_option maxHeartbeats 0 in
private theorem b789 : ClosedState 218 (0x20003002000040108002000000000000000000, 0x2000000000000000904000109fff488010000000000000000000000) := (k 6 7 0x115173b0c9c4b9f251e4efd082d868e97c8417ebe8b83b17ecfa069e22abfa3ccc8a8f92ceaa27aaabe5a605b1fd3d2f7d947454f905f4bb060b57)
set_option maxHeartbeats 0 in
private theorem b790 : ClosedState 218 (0x20003002000040108000000000000000000000, 0x2000000000000000904000109fff488010002000000000000000000) := (k 6 10 0xb67b0f955b14648b72647b7d84ca2a736989ac14b0a2315559d43d822ef9698974592c7b4c93e34d6e89)
set_option maxHeartbeats 0 in
private theorem b791 : ClosedState 218 (0x2000300200004000a000000000000000000000, 0x2000000000000000904000109fff488110000000000000000000000) := (k 5 7 0x3abd43155255c22cba88b1543150889d5021c43892a93222757a98af9)
set_option maxHeartbeats 0 in
private theorem b792 : ClosedState 218 (0x20003002000040008000000000000000000000, 0x2000000000000000904000109fff488112000000000000000000000) := (k 6 9 0x569ea751a68912e0c9569435512e2f4937dbd6de064cf5f25b2ae5545b93a5ec29d1a650482d5e5e254bf0818a8817cb4e9f29)
set_option maxHeartbeats 0 in
private theorem b793 : ClosedState 218 (0x8023002000040008000000000000000000000, 0x2000000000000000924000109fff488010000000000000000000000) := (k 6 9 0x225173e420a7520a897ca4214182be55b612425a54d9ad54909615581d6425ad048a9f2c95c9571f20fb21bfd2e533d)
set_option maxHeartbeats 0 in
private theorem b794 : ClosedState 218 (0x23002000040008000000000000000000000, 0x200000000000000092c000109fff488010000000000000000000000) := (k 6 8 0x7ce054d2e6bf956596c2a9cf4486aa16f3dd566a2d5212ad534a67b17073595925a47d5a82b60b612fa648ab7dcf65f57)
set_option maxHeartbeats 0 in
private theorem b795 : ClosedState 218 (0x3022000040008000000000000000000000, 0x2000000000000000924020109fff488010000000000000000000000) := (k 4 5 0x4d51d4bc418ab3b93d554aaae51727)
set_option maxHeartbeats 0 in
private theorem b796 : ClosedState 218 (0x3002000040008000000000000000000000, 0x2000000000000000924020129fff488010000000000000000000000) := (k 6 10 0x46d2f2be9a8ab4a5f32719622454e829532ee62534b46eb7170a5ca62f43099be62a8ba3645e5249c82a748a84ebe4f2ab2068bc6c52e2e097e3ec2a0a05f3291688bcbc8bca6ef4f)
set_option maxHeartbeats 0 in
private theorem b797 : ClosedState 218 (0x10003002000040000000008000000000000000, 0x2000000000000000800000109fff488018000000000000000000000) := (k 6 8 0x2cd7f434c44c52b3309595b4c25b4b8984b697134c6fe4b6df27041d2d662cccb3266252e663e53545c5f93e5bcada74f)
set_option maxHeartbeats 0 in
private theorem b798 : ClosedState 218 (0x8000000000003002000040000040008000000000000000, 0x2000000000000000810000109fff488018000000000000000000000) := (k 5 7 0x8d95a4b030d1959ea4564b3312d89915554d19582ce0b4f20b557a94d193152ce4b27)
set_option maxHeartbeats 0 in
private theorem b799 : ClosedState 218 (0x3002000040000040008000000000000000, 0x2000000008000000810000109fff488018000000000000000000000) := (k 6 9 0x40c81af45992b99afc2fe565de674f14b5fe0a1317ca570516efba784153ead1364faf6bf2720a19327af82ce0b274ce9f53)
set_option maxHeartbeats 0 in
private theorem b800 : ClosedState 218 (0x3002000040000000008000000000000000, 0x2000000000000000810000109fff488018040000000000000000000) := (k 5 7 0x34c82c9c95a4a8b89793dbc26c9f93d7c4cd27379f627da74f)
set_option maxHeartbeats 0 in
private theorem b801 : ClosedState 218 (0x8003002000240000080000000000000000000, 0x2000000000000000800000109fff488018000008000000000000000) := (k 4 6 0x1337aa24a7865d3e632916b1b2564c58aab)
set_option maxHeartbeats 0 in
private theorem b802 : ClosedState 218 (0x8003002000040000088000000000000000000, 0x2000000000000000800000109fff688018000008000000000000000) := (k 5 8 0x408afcad133a96b4109d17a5ca24a226b132829acacfa22695ae5270512bab96b2d)
set_option maxHeartbeats 0 in
private theorem b803 : ClosedState 218 (0x8003002000040000080000000000000000000, 0x2000000000000000800000109fff688018008008000000000000000) := (k 6 10 0x2e69f318296c173155a87a8f513d3c4e88126289a56935cd7c25b319289aaa78f89d2e0a1062f57275142989857cb15568b)
set_option maxHeartbeats 0 in
private theorem b804 : ClosedState 218 (0x800000003002000040000080000000000000000000, 0x2000000000000000808000109fff488018000008000000000000000) := (k 6 9 0x20a414e71b0b90dc8da5692dbc5ca824f5f9310ab96d732b82c0c2d33394a3622aab2ae3d5574a9972995824d431592820d8a448891122dc38dc4a51b4493e62d3)
set_option maxHeartbeats 0 in
private theorem b805 : ClosedState 218 (0x3002000040000080000000000000000000, 0x2000000000000800808000109fff488018000008000000000000000) := (k 6 8 0x49ae498c6caf85fca68698c0c8d91bbfaa65bc952decb95b4c96a4a8d9354951b02e6429392d2d2e27b2b0de9ab151b24a496b65055795ca5a72f)
set_option maxHeartbeats 0 in
private theorem b806 : ClosedState 218 (0x3002000040800000000000000000000000, 0x2000000000000000800000109fff488018080008000000000000000) := (k 6 9 0x2973153c2057a2cd3a173334989d06349849cad3b3324b1ba3a5c172bd448b70ad42818e8ebd4bae526d304f94a62126b92aa27a769f03)
set_option maxHeartbeats 0 in
private theorem b807 : ClosedState 218 (0x80003002000040002002000000000000000000, 0x2000000000000000800000109fff488818080008000000000000000) := (k 5 8 0xd31f259a56971334588b2cd2e699bc6988aaaf2b2e689c9ca1ccd161cc496427ca2cb34ad2e5f)
set_option maxHeartbeats 0 in
private theorem b808 : ClosedState 218 (0x80003002000040002000000000000000000000, 0x2000000000000000800000109fff488818082008000000000000000) := (k 6 9 0x4c4324eeb9344a096625592f51a6254e61eac94b97c969961f24ce2ec92cdea6f059a569716eae2b5293464245c45be450d169799a744d5053f6623443d516699bdf2c5)
set_option maxHeartbeats 0 in
private theorem b809 : ClosedState 218 (0x80003002000040000000000000000000000000, 0x2000000000000000800000109fff48881a080008000000000000000) := (k 6 8 0xd3196972369b20a988b30d31665f49a5d721662fa2c2f9214b47e974eaf446d360f537a2c97598bd2b53a045ae4bf2b26c5ccb9378b94bacd26c9)
set_option maxHeartbeats 0 in
private theorem b810 : ClosedState 218 (0x800000003002000040000000000000000000000000, 0x2000000000000000880000109fff488818080008000000000000000) := (k 6 8 0x1f69b12581a36ac849a2d66c90831f649dea8b21882a2d66b710545e362cc7d89d24e9b271f33345849cc4689277cbd5a6ab)
set_option maxHeartbeats 0 in
private theorem b811 : ClosedState 218 (0x3002000040000000000000000000000000, 0x2000000000000800880000109fff488818080008000000000000000) := (k 5 8 0x12eb901cd5a9d4db242628b908688f94b9dc989213e5f689a2e4e34e2eab)
set_option maxHeartbeats 0 in
private theorem b812 : ClosedState 218 (0x100200004c000110000000000000000000, 0x2000000000000000000002109fff480010000000000000000000000) := (k 6 9 0xcb2ac3f855afd1a4fd5c4a8953789588845ab671236619ad041fd2a2632b9a8ad2fcbf2308bb1856a633538c1c4dc3115b1da48ad16a308c66a89)
set_option maxHeartbeats 0 in
private theorem b813 : ClosedState 218 (0x1100200004c000010000000000000000000, 0x2000000000000000000002109fff480010100000000000000000000) := (k 6 10 0x2fc3baac496922ad5a2ad7e0a74f24abf14738caca3230fbb193338c1c505375591d7dbe42f8de5f85596a828732d55a43b78bf0e2b53f92613728afcad2ac34ad68e7b)
set_option maxHeartbeats 0 in
private theorem b814 : ClosedState 218 (0x10000100200004c000010000000000000000000, 0x2000000000000000000012109fff480010100000000000000000000) := (k 5 7 0x4987956c141ecee07b2a9c526bf0e251e5a2462bd6c91ccd963e526ab)
set_option maxHeartbeats 0 in
private theorem b815 : ClosedState 218 (0x100200004c000010000000000000000000, 0x2000000000000000100012109fff480010100000000000000000000) := (k 6 9 0x5fc0c2b60acb091a4b5b8285264b052362b4ab8296a46cd6a2711124fc4368f233889390e49d2b434e3493b8ab02fcab23559452607b558c2ad4159741)
set_option maxHeartbeats 0 in
private theorem b816 : ClosedState 218 (0x1012000044000210000000000000000000, 0x2000000000000000000002109fff488010000000000000000000000) := (k 6 9 0x1f68313abf1a64cc9327a2f93f115590307f4a8ee935f9445c8f5419562757f0513e3d6524e8853d5568d)
set_option maxHeartbeats 0 in
private theorem b817 : ClosedState 218 (0x1012000044000010000000000000000000, 0x2000000000000000000002109fff488010200000000000000000000) := (k 6 10 0x1318297f0334c13f49aad162ada6fd12b2567a95a98d049f8defb458792e43584527cb29be62ab69ccc3c97e54822e4f0526ebf3ed6e7f)
set_option maxHeartbeats 0 in
private theorem b818 : ClosedState 218 (0x1002000044000090008000000000000000, 0x2000000000000000000002119fff488010000000000000000000000) := (k 5 9 0x1a56e6b03066b295b90356c14d305188ad40617f9ec7fa255aa1)
set_option maxHeartbeats 0 in
private theorem b819 : ClosedState 218 (0x200001002000044000090000000000000000000, 0x2000000000000000000002119fff488010000008000000000000000) := (k 6 10 0x2d460b4c5582f8d33b8ee3613cb510344903274f541afc17d07348eeab35a8c4b60e449828b04d5031eb3f35c8ca24c455c8cbe2858273)
set_option maxHeartbeats 0 in
private theorem b820 : ClosedState 218 (0x20000000001002000044000090000000000000000000, 0x2000000000000000200002119fff488010000008000000000000000) := (k 6 10 0x2460e7118184369ad4318d33b8511de362d42fcc22731f2326e5cc44f60c2349ed5646c418eeab2b93f564a08f59898335060d5dea08f571824f81c8c5fac62adea2af2926a17ebf3f9bc44d6a3)
set_option maxHeartbeats 0 in
private theorem b821 : ClosedState 218 (0x1002000044000090000000000000000000, 0x2000000000020000200002119fff488010000008000000000000000) := (k 6 8 0x1ea81a8c4456a0d339bf5836f1033991613b0344455cf4289823d52b88ca42fcb5819297ae0d466b)
set_option maxHeartbeats 0 in
private theorem b822 : ClosedState 218 (0x1002000044001010000000000000000000, 0x2000000000000000000002119fff488010080000000000000000000) := (k 6 8 0x40d46831a651a1c26d6a445411a57e7f0cb206146a31d38828ca6621472d1f7532a31d88c1c51cfe3787fa8da626c2b93a831fe2ba8d7ec1)
set_option maxHeartbeats 0 in
private theorem b823 : ClosedState 218 (0x1202000044000014000000000000000000, 0x2000000000000000000002119fff488011080000000000000000000) := (k 6 8 0x1fe63350fe5a8bf1fc5097ea32d71e451462fd6e41d614456a7124a9e85196a7b54c4c64a8d9489b0b4cc7128d1425ad4e6b37)
set_option maxHeartbeats 0 in
private theorem b824 : ClosedState 218 (0x20001002000044000014000000000000000000, 0x2000000000000000000002319fff488011080000000000000000000) := (k 6 10 0x16a7f11128547070bf2d62217ea31fd427b11a28c7f50b041dc7f236bf5187f04f558ff5fa8c50ad68e22307999c43f9725b8712848dc456a8707ed6d3d889414495734e4628c33a858337)
set_option maxHeartbeats 0 in
private theorem b825 : ClosedState 218 (0x1002000044000014000000000000000000, 0x2000000000000000020002319fff488011080000000000000000000) := (k 6 9 0x4f67e8b1124a57ea3155508b293d99cb623070fe12f2fe362866f354b547311565a8b51fe66282858d849d5c0ab49d5ca3412d42ac5f91471a0cb5470d)
set_option maxHeartbeats 0 in
private theorem b826 : ClosedState 218 (0x1002000044000010200000000000000000, 0x2000000000000000000002119fff488011084000000000000000000) := (k 6 8 0x7f142a30f625b1183ad4172a39b8b969851cc499c1d560f5889ec50a23075ac5c6081dc932fcc5075587b41d6b0d)
set_option maxHeartbeats 0 in
private theorem b827 : ClosedState 218 (0x1002000044000010000000000000000000, 0x2000000000000000000002119fff488011084200000000000000000) := (k 5 7 0x498fe0f68351c143fb4c28d82bf14151855c6c4fd56a37d851d0428e833105151b057f0d)
set_option maxHeartbeats 0 in
private theorem b828 : ClosedState 218 (0x1012000144002000000000000000000000, 0x2000000000000000000002109fff480010010000000000000000000) := (k 6 9 0xa334a4d111ea9d1f655434e7a794989bcd622951237a91d1e52611d499ea799c91d1234748ed85274926af53889aa8c27efb9accc9bcf6228d)
set_option maxHeartbeats 0 in
private theorem b829 : ClosedState 218 (0x8000011002000144002000000000000000000000, 0x2000000000000000000002119fff480010010000000000000000000) := (k 6 9 0x6d5486d50974499d48e892a8cbe095b2cb60e2b451a8428c92953d882a1d37369a4459232888b03939b1cb524a83a62a32f851c7ea33d85871ab2c949bcf4da8d)
set_option maxHeartbeats 0 in
private theorem b830 : ClosedState 218 (0x11002000144002000000000000000000000, 0x2000000000000008000002119fff480010010000000000000000000) := (k 6 8 0x174829d43686d0c84f97cc28d131968c734e5608d7aa0b654769323246968a1b4eb6a389554c9f24a9a94796a366707)
set_option maxHeartbeats 0 in
private theorem b831 : ClosedState 218 (0x1402000144002000000000000000000000, 0x2000000000000000000012119fff480010010000000000000000000) := (k 6 8 0x1dc175fa51a8428424e8f49929b41e51a11b2950cc41a5424b4933fc7d46846bd451a84f60d27fa84db23)
set_option maxHeartbeats 0 in
private theorem b832 : ClosedState 218 (0x401002000144002000000000000000000000, 0x2000000000000000000012519fff480010010000000000000000000) := (k 5 8 0x4d4ff1260e29b9a4ffad89355d2d99c8c0e35b3496f56d4307)
set_option maxHeartbeats 0 in
private theorem b833 : ClosedState 218 (0x1002000144002000000000000000000000, 0x2000000000000000000412519fff480010010000000000000000000) := (k 6 10 0x391a41c4723497c3d4727b063bd4e227491a4e4a510d27a9390a7a8e46f51259192d839a41165f144e63682f2c9250f46d34a851b29)
set_option maxHeartbeats 0 in
private theorem b834 : ClosedState 218 (0x1002000044002100400000000000000000, 0x2000000000000000000002109fff580010010000000000000000000) := (k 6 9 0x51a665f0839c6661ec71518511ec4de226d95a542e8be15cda9f0ae28c2ea221c6461ce0f352881c4c33323698871a38bc4d4ba572f84fe23330ba571fe5fa4cdac7)
set_option maxHeartbeats 0 in
private theorem b835 : ClosedState 218 (0x11002000044002100000010000000000000, 0x2000000000000000000002109fff580010010400000000000000000) := (k 6 8 0x11713f2b157958f58bc8c4b62e1166d2a48ea56564b66b0713e10cb09446d548831f687638368bf330bd173f)
set_option maxHeartbeats 0 in
private theorem b836 : ClosedState 218 (0x1002000044002100000010000000000000, 0x2000000000000000000012109fff580010010400000000000000000) := (k 6 9 0x1b436cd49586d9181b6c32b8ab1c2569f256c7918196a952495b0cae2a18e21dbc6388721d6e0f1d)
set_option maxHeartbeats 0 in
private theorem b837 : ClosedState 218 (0x1002000044002100000000000000000000, 0x2000000000000000000002109fff580010010400010000000000000) := (k 6 10 0xda26f29253231355262695c558e2929a84ce6e4315cda9f041a7cdac704762a43144e236aa6225d)
set_option maxHeartbeats 0 in
private theorem b838 : ClosedState 218 (0x1012000044003000000000000000000000, 0x2000000000000000000002109fff580010110000000000000000000) := (k 6 9 0x1fa2c2fd28d047aa7232c97a82937ecc498a824ccf532e4623ccb05e99abc961ea451967a90c4a944de50463d44cb161624aa23cd61d44598ccd2671135368b2cc57d329614c5154d68311)
set_option maxHeartbeats 0 in
private theorem b839 : ClosedState 218 (0x1002000044003000000000000000000000, 0x2000000000000000000002119fff580010110000000000000000000) := (k 6 8 0x86d847ecc4545153894110e499c4839d4a31d22a23b07144e213e47ad4da16a6d13e8ec1cea27e658db232831509fd856a96c1cd311)
set_option maxHeartbeats 0 in
private theorem b840 : ClosedState 218 (0x1002000044002000000000000000000000, 0x2000000000000000000002109fff580011110000000000000000000) := (k 6 8 0x22286888ad42fccd1a8b22215f311161045195c451a95028c44fa4451a9f08b388a0cf44f94622282612224c55e514a8294281255e5111642877a486d4cd5e7109216e931aeae99c451af9)
set_option maxHeartbeats 0 in
private theorem b841 : ClosedState 218 (0x1002000044000180400000000000000000, 0x2000000000000000000002109fff480012010000000000000000000) := (k 5 7 0x579a90ad32360ec294d9cc24ce645ae41143796d820bc8b95cbaaf)
set_option maxHeartbeats 0 in
private theorem b842 : ClosedState 218 (0x11002000044000180000010000000000000, 0x2000000000000000000002109fff480012010400000000000000000) := (k 6 9 0xfe1fcb693126568498feadad9ec2a95e0571966e7f21d5acb16a454c182a2c20c8b608835053721820c399ed6a43ad841cde671b)
set_option maxHeartbeats 0 in
private theorem b843 : ClosedState 218 (0x1002000044000180000010000000000000, 0x2000000000000000000012109fff480012010400000000000000000) := (k 6 8 0x2fd370f72307badc1c5487b306ba0f65d8d85b134608f63b0933fb2d5b2b05d8d9230ad30a4f358989a9ed239288992765c543bd6e5705)
set_option maxHeartbeats 0 in
private theorem b844 : ClosedState 218 (0x1002000044000180000000000000000000, 0x2000000000000000000002109fff480012010400010000000000000) := (k 6 9 0x19481906499b489865d66560f645cfc1b6de5711636a4e5210c1266d39c0c36b1eb60e645b44a90862471b99a14a189356e0a24b633d64620669d6c7ea4b339b9b6225d)
set_option maxHeartbeats 0 in
private theorem b845 : ClosedState 218 (0x1402000045000080000000000000000000, 0x2000000000000000000002109fff480012110000000000000000000) := (k 6 7 0x4d49ac4c4688d4ecac11293a58d1898d3146899728d95ca416e06112d356841a7424cd224cba8909b9ae2249a35475b)
set_option maxHeartbeats 0 in
private theorem b846 : ClosedState 218 (0x1002000245000080000000000000000000, 0x2000000000000000000002509fff480012110000000000000000000) := (k 4 5 0x8da568d0da3aaa4474d20e632caceaad)
set_option maxHeartbeats 0 in
private theorem b847 : ClosedState 218 (0x1002000045000080000000000000000000, 0x2000000000000000000002509fff680012110000000000000000000) := (k 6 9 0x267374d9067312639ae424d2946cb6af0e68d839a54832d868a4c7fa532d35a8c889334683588d4d9cc889f25b818449a420d3a4abe48d81f8d26135a3546bf)
set_option maxHeartbeats 0 in
private theorem b848 : ClosedState 218 (0x1002000144040080000000000000000000, 0x2000000000000000000002109fff481012110000000000000000000) := (k 6 9 0x26a27b6f13751d6e226908546821636a334810eb6693d86b07d2548635d6c7accca32315b4b6528e82b72934cb62307)
set_option maxHeartbeats 0 in
private theorem b849 : ClosedState 218 (0x1002000144000080000000000000000000, 0x2000000000000000000002109fff481052110000000000000000000) := (k 6 9 0x510d639a8c4a51a56c148da624c4f622552d3152085aba2251093415125d0514b52a1265b449a48d91105f889847335a3546bf)
set_option maxHeartbeats 0 in
private theorem b850 : ClosedState 218 (0x1002000044100080000000000000000000, 0x2000000000000000000002109fff581012110000000000000000000) := (k 5 8 0x144144b69312b2e8418f94491a5198828a3623051051163dcdc9992badc8e22b5)
set_option maxHeartbeats 0 in
private theorem b851 : ClosedState 218 (0x1002000044000080000000000000000000, 0x2000000000000000000002109fff581112110000000000000000000) := (k 6 9 0x16e578af30d046997e46857a665d308b718eaf28cc41863a1312eb4df210c998ea26b7d36b4c17549348ea3688728ad622a9)
set_option maxHeartbeats 0 in
private theorem b852 : ClosedState 218 (0x1002000144000200000000000000000000, 0x2000000000000000000002109fff480012090000000000000000000) := (k 6 8 0x7dabe7f03e91b13e467346839a3445923359a56b3f08d4d88914ba3a365626e8d2565794a1a07acfcd648cc1a8f3f2ba3636bf)
set_option maxHeartbeats 0 in
private theorem b853 : ClosedState 218 (0x1002000144000000000000000000000000, 0x2000000000000000000002109fff480012290000000000000000000) := (k 5 8 0x20a7924c15e7e23a8d399371bc8f4590d05746cfc4687c9e4da44a3c7c84a66e7346afe069b)
set_option maxHeartbeats 0 in
private theorem b854 : ClosedState 218 (0x1002000045000000000000000000000000, 0x2000000000000000000002109fff580012090000000000000000000) := (k 6 9 0x81a74136f986beca08b97ca0a8307cc0d362240fa9328a5546bf13617f2b4a546256a326e9b8183fa749b3b889abc95c0cfb458fb0498da6c8d9297fa8d2a8d)
set_option maxHeartbeats 0 in
private theorem b855 : ClosedState 218 (0x1002000044000000000000000000000000, 0x2000000000000000000002109fff581012090000000000000000000) := (k 6 9 0x184da9b09d308e214729274a21366d46c143ca821c53afb0571cd2628c9b81afc1514cd5ef97d8a313a51be60ab9)
set_option maxHeartbeats 0 in
private theorem b856 : ClosedState 218 (0x45002000050000000008000000000000000, 0x2000000000000000000002109fff484010000000000000000000000) := (k 6 8 0x5dcbb92b48c9ec5df226a94a56cac104a95333a39354acf73108215a60cccadc5e62133aaa9e951ea91a2f7f16634d355a8d34d55a48c305373354d6ce341)
set_option maxHeartbeats 0 in
private theorem b857 : ClosedState 218 (0x41002000058000000008000000000000000, 0x2000000000000000000006109fff484010000000000000000000000) := (k 6 8 0x41468b54b8fb54bd44acf65487b1c566951161114abec91d6c88cacf6ad117496d61173f7d8498d36523656a1)
set_option maxHeartbeats 0 in
private theorem b858 : ClosedState 218 (0x41082000050000000008000000000000000, 0x2000000000000000000006109fff48c010000000000000000000000) := (k 4 4 0x11b173ec599334fe0725)
set_option maxHeartbeats 0 in
private theorem b859 : ClosedState 218 (0x41002000050000000008000000000000000, 0x2000000000000000000006189fff48c010000000000000000000000) := (k 6 9 0x2044a89595a845052b3d12b535432504aaa2a195911304a0ab44691740e82306ca95989232cb2b40e4a2a4a593fadc0c256831709527e57b2850db491a97252ca9546cadeb29)
set_option maxHeartbeats 0 in
private theorem b860 : ClosedState 218 (0x41082000040400100008000000000000000, 0x2000000000000000000002109fff494010000000000000000000000) := (k 3 5 0x4d41975996d2525)
set_option maxHeartbeats 0 in
private theorem b861 : ClosedState 218 (0x41002000040400100008000000000000000, 0x2000000000000000000002189fff494010000000000000000000000) := (k 6 8 0x1131170740c8e91124f8f22965474b72b105b7aca3d6833f2724e65a7aa4a4cd2704b3c91f030e62fd23bd95f99cfec29d0b792cce20b2b0968f458449413ecb50525692c8d96c7)
set_option maxHeartbeats 0 in
private theorem b862 : ClosedState 218 (0x41002000040400000008000000000000000, 0x2000000000000000000002109fff494010100000000000000000000) := (k 5 8 0x63bd44cebf0d21a612222fd122247720461869237aaa47a92d7f89acb44fb4e1ac1)
set_option maxHeartbeats 0 in
private theorem b863 : ClosedState 218 (0x41002000040000080008000000000000000, 0x2000000000000000000002109fff494410000000000000000000000) := (k 6 11 0xb718444e0a69a0432d8e2364620492a93115aaa44a86e4fd1349d2bab8cb99927236462532b12b173fda60cb95a26ad82b041eca94d4d24c51a2bcb5226ad40834b2d8e44496c1dfea1)
set_option maxHeartbeats 0 in
private theorem b864 : ClosedState 218 (0x41002000040000000008000000000000000, 0x2000000000000000000002109fff494410080000000000000000000) := (k 6 8 0x9d1842fd3a711ea44c930955a17e69cac86bed2a8108323546234ff081145f30d4a88d12b51afd3ac10f5358949f65620495c456a1472b5f8f91f29d3fc4cd237cc35f6a9)
set_option maxHeartbeats 0 in
private theorem b865 : ClosedState 218 (0x41002000048001002000000000000000000, 0x2000000000000000000002109fff484010000008000000000000000) := (k 6 8 0x1129f256a106f4b88d286572313f2bc12fb39b4b68f95b243e61a144614a892cfcff2926f508f55551308a29cfce2ab)
set_option maxHeartbeats 0 in
private theorem b866 : ClosedState 218 (0x41002000048000002400000000000000000, 0x2000000000000000000002109fff484011000008000000000000000) := (k 6 8 0x16640835a8c4186d38abdea2cd2ac90bd0da32496bf9589fa56513fc3b8712bafd56a10e2193313d81c4dec94592313538816e8eaf3db2656b9)
set_option maxHeartbeats 0 in
private theorem b867 : ClosedState 218 (0x41002000048000002000000000000000000, 0x2000000000000000000002109fff484011000408000000000000000) := (k 6 9 0xa088b408fab9262a1142519960cb50af4255025091337aac2f60a649053245ab92ac9c1419fc4505508af0aa4bcda9aa8455a559271)
set_option maxHeartbeats 0 in
private theorem b868 : ClosedState 218 (0x41002000050000202000000000000000000, 0x2000000000000000000002109fff48c010000008000000000000000) := (k 6 8 0x6d54a84275167c93904a714090325ef9c5ae49fa2e4960612a8d1a72f95ca41a55a204c14a860a54ad3889d17e955b897ab422e5e95698a0a3d530d)
set_option maxHeartbeats 0 in
private theorem b869 : ClosedState 218 (0x41002000040002202000000000000000000, 0x2000000000000000000002109fff49c010000008000000000000000) := (k 5 7 0xa092f4fec2952a427e8d4aa840fa517c8f90fa8b254a93a88e871a0914978a949cb79fbe502b9)
set_option maxHeartbeats 0 in
private theorem b870 : ClosedState 218 (0x41002000040000202000000000000000000, 0x2000000000000000000002109fff49c012000008000000000000000) := (k 6 8 0x2542da0572af22e2dbfc948fb7fa343e4d63e5f623440be44490d608515ccfe56bf0954095212ead21a7fa244685f9fe8d30a558206b0a32b5bafd729f)
set_option maxHeartbeats 0 in
private theorem b871 : ClosedState 218 (0x220041002000040100002000000000000000000, 0x2000000000000000000002109fff48c010200008000000000000000) := (k 5 9 0x94a348ed544b82051b5f4d51d57bec234794797e0814795a5b1f27157b4c2bca2469f2c9)
set_option maxHeartbeats 0 in
private theorem b872 : ClosedState 218 (0x200041002000040100002000000000000000000, 0x2000000000000000020002109fff48c010200008000000000000000) := (k 6 9 0xa7c4491cfc88c0c282a915b8baf6fa4fd172a6533118255d49554a5997670ab9a9a75ba0c345f95e34c5fd9cc62bc86bfc435355b8de15a16ce28157d3d1625c236be1babe7efb)
set_option maxHeartbeats 0 in
private theorem b873 : ClosedState 218 (0x200041002000040000102000000000000000000, 0x2000000000000000000002109fff48c110200008000000000000000) := (k 6 8 0xd240ab44a536bf0bf94b242a5a645aac659472047aa4a9db792b4fc9fa743981e4b72b69a3ec2495febd)
set_option maxHeartbeats 0 in
private theorem b874 : ClosedState 218 (0x200041022000040001002000000000000000000, 0x2000000000000000000002109fff48c110300008000000000000000) := (k 5 8 0x45d3caa8418e75f9fabc1270dd6f61698a7d7c67ebf3f57a3c22d6eff)
set_option maxHeartbeats 0 in
private theorem b875 : ClosedState 218 (0x200041002000040001002000000000000000000, 0x2000000000000000000002129fff48c110300008000000000000000) := (k 6 10 0x5b12f23046902896092d1955a204ff0b68f5b88f1fe86a257ad324a2833194941282611de1ac921a16e511852a11ec922e9f92725b1195abce2ab)
set_option maxHeartbeats 0 in
private theorem b876 : ClosedState 218 (0x200041002000040000002000000000000000000, 0x2000000000000000000002109fff48c111300008000000000000000) := (k 6 9 0xd386d045684a9c55634c3ee1aaf0af4ad256e810e208f7aa1a71558955b8712752905792e6938c355ac91a627c4aa756e2be5b8c99ac355e2fc45b4c86b255ac1)
set_option maxHeartbeats 0 in
private theorem b877 : ClosedState 218 (0x8000008041002000040000002000000200000000000, 0x2000000000000000200002109fff48c010200008000000000000000) := (k 5 7 0x44c6f27c9793e971729a845bedf20fba8a236f1565cd8656af)
set_option maxHeartbeats 0 in
private theorem b878 : ClosedState 218 (0x8000000041002000040008002000000200000000000, 0x2000000000000000208002109fff48c010200008000000000000000) := (k 6 9 0x1514d69f0d21b131299ca924c6a2254bbae68661d6b66c9f21b8f9a8a950c5ca1b6526aa8be68f2b0b6aa5358682e6729ed7c91d4421b6d0c6b9c0cd6572f)
set_option maxHeartbeats 0 in
private theorem b879 : ClosedState 218 (0x8000000041002000040000002000000200000000000, 0x2000000000000000208002109fff48c018200008000000000000000) := (k 4 7 0x27d728d1fe4faa405fa5491a0ab94fd3e5703)
set_option maxHeartbeats 0 in
private theorem b880 : ClosedState 218 (0x8000000041002000040000002000000000000000000, 0x2000000000000000200002109fff48c010200008000200000000000) := (k 6 8 0x4ac91a6227c21b5f9fafe56732be4c64e4d4e603e9f1c42cc9f5ca3696970ab408ad0ad98ca50d6490d15186c8c57bed524c4ff05f0df2745aad426d)
set_option maxHeartbeats 0 in
private theorem b881 : ClosedState 218 (0x1000000000041002000040000002000040000000000000, 0x2000000000008000200002109fff48c010200008000000000000000) := (k 5 6 0x2bc434e215b2943662c908b938c916f39afe062b4bf06e23d567faf5a6a1)
set_option maxHeartbeats 0 in
private theorem b882 : ClosedState 218 (0x41002000040000002000040000000000000, 0x2000000001008000200002109fff48c010200008000000000000000) := (k 6 9 0x3248d2faac1dd4216f9faaaa1324bf2712b2d8a12a47f92bb79cc6e2dca933c0c5092f2ad0d3fd523ff0e2acff0bd508ab5543ba3c97e4d539fa58b7071548bd50aacced3)
set_option maxHeartbeats 0 in
private theorem b883 : ClosedState 218 (0x41002000040100002000000000000000000, 0x2000000000008000200002109fff48c010200008040000000000000) := (k 6 9 0xaa81116525028d0f953e56144814688b04a45a04e2af10d978f91f34f0af22edf2f95b4c9284fd3e570320a8e9739a8b9d85f211af95047ddbe9327)
set_option maxHeartbeats 0 in
private theorem b884 : ClosedState 218 (0x41002000040000002000000000000000000, 0x2000000000008000200002109fff48c110200008040000000000000) := (k 6 7 0xc29515ead2528684aca4288ad40c36620af56c34e2c908d598bf4a881afc93a06b34086993b6f11195a07613fd7aa1)
set_option maxHeartbeats 0 in
private theorem b885 : ClosedState 218 (0x41002000041400000100000000000000000, 0x2000000000000000000002109fff484010002008000000000000000) := (k 6 8 0x136671cca38d69726a15e2fa38b5cd4d65b09d4ba4606f5ba2c972bdf63d44f96c8b09f24a5da733)
set_option maxHeartbeats 0 in
private theorem b886 : ClosedState 218 (0x41002000040400100100000000000000000, 0x2000000000000000000002109fff485010002008000000000000000) := (k 6 8 0xc7149248f5638d4409ea34c8d206924767b390fa48e823ec7dd444ced7419e9eb4d06a174898d4658c7899f692073468941666f418d67b61)
set_option maxHeartbeats 0 in
private theorem b887 : ClosedState 218 (0x41002000040400000100000000000000000, 0x2000000000000000000002109fff485010102008000000000000000) := (k 6 9 0x4149f8c789a7a7a8b72a5398685493d4e86b31e262a61b6130d04a0a7250461144ba0c3414e57331010ce4a09755281)
set_option maxHeartbeats 0 in
private theorem b888 : ClosedState 218 (0x41012000040080000100000000000000000, 0x2000000000000000000002109fff484410002008000000000000000) := (k 5 7 0x7120435d5c2fe7e1dcf53584adf6bf1a6afa3a8c435a615e40d84a3d05f733)
set_option maxHeartbeats 0 in
private theorem b889 : ClosedState 218 (0x41002000040080000100000000000000000, 0x2000000000000000000002119fff484410002008000000000000000) := (k 6 8 0x504289d48195e8d0d38195e810d60fba0a0457a3666102bf25a82a0c1a60657a3546c123a16b1d20741408418bf256d325c6cfb1ad1aa9)
set_option maxHeartbeats 0 in
private theorem b890 : ClosedState 218 (0x41002000240000000100000000000000000, 0x2000000000000000000002109fff484490002008000000000000000) := (k 5 8 0x8105b5f929b49b446c57cbeb6a30a4c366a2aa254cba7cad0d949f333)
set_option maxHeartbeats 0 in
private theorem b891 : ClosedState 218 (0x41002000040000000100000000000000000, 0x2000000000000000000002109fff684490002008000000000000000) := (k 6 9 0x4c446b042a91aa107aa8d529387aa05420ae35cacf546c8c05b81a8c9b40828e066b46afc9f9f29a85cb04aba86562357d4d66305)
set_option maxHeartbeats 0 in
private theorem b892 : ClosedState 218 (0x41002000048000000000000000000000000, 0x2000000000000000000002109fff484010002108000000000000000) := (k 6 10 0x20a5857ab90de5857aa106f50b24509c42f57226aab01aa0cae47af5428d08f11e9f0a147b250617a8329a234812de4feb6a19c88d9299c21d425d0f57c9c556a9)
set_option maxHeartbeats 0 in
private theorem b893 : ClosedState 218 (0x41002000040000200000000000000000000, 0x2000000000000000000002109fff48c010002108000000000000000) := (k 6 8 0x1ea7157846c5d42ab12a388819eabf60972b704aaae5a40c9512b1b1822fe062055f0d4d820606955b91ac9)
set_option maxHeartbeats 0 in
private theorem b894 : ClosedState 218 (0x200041002000040000000000000200000000000, 0x2000000000000000000002109fff48c010202108000000000000000) := (k 6 10 0xaf05d0dec15495e21b2f3e55a9b0cb5491a11a1bcaea14daf4648715482a55f2b0e2a08af98c5d42ab09b0a94aaad5e17e9b8182f4defb12a4c572c945adc60877107232ac40afd529f)
set_option maxHeartbeats 0 in
private theorem b895 : ClosedState 218 (0x200041002000040000000000000000000000000, 0x2000000000000000000002109fff48c010202108000200000000000) := (k 6 10 0xc913e3891a2f536970bd4d96e2ac285361830d9a8774ae4ebd0a965a7d2e11aab15238a0c548b2c95929b578bd2845e9567732d1637)
set_option maxHeartbeats 0 in
private theorem b896 : ClosedState 218 (0x8000000041002000040000000000000000000000000, 0x2000000000000000200002109fff48c010202108000000000000000) := (k 6 9 0x1366b0d66713f9a8ab17a1ba38c11c49b35a5c586568397727d5e234a9324868af95aac57adc40ebe2cc3e6c32b578be8e12bafaa44f92f2723b1b13e64c0cd65b)
set_option maxHeartbeats 0 in
private theorem b897 : ClosedState 218 (0x41002000040000000000000000000000000, 0x2000000000008000200002109fff48c010202108000000000000000) := (k 6 8 0x17a8d038c5c1ba8e2f0773d966574696eaf27a9889f958817c93129e4fcac7abe4478d6674584ad94b5a5621dbc9594b37d1d5f27)
set_option maxHeartbeats 0 in
private theorem b898 : ClosedState 218 (0x8010001006000040000002000000000000000000, 0x2000000000000000000042109fff484010000000000000000000000) := (k 6 8 0xad166d12a4ada56a1095c8d1a5fadc5b82fa5d5e28c57a6c3f6967b5fa641465f4586b1273dda49bbf6962bc7b17e6bad9512969297d9bbf450db656c9)
set_option maxHeartbeats 0 in
private theorem b899 : ClosedState 218 (0x18001006000040000002000000000000000000, 0x2000000000000008000042109fff484010000000000000000000000) := (k 6 10 0x16b135a78ab29f6bb6a0c34e860afa1a9f8b559430de55d3ed62ca5ae6b4fa5a5416b5bbe6de31c63cd69f370ab34d52cb)
set_option maxHeartbeats 0 in
private theorem b900 : ClosedState 218 (0x90001006000040000002000000000000000000, 0x2000000000000008008042109fff484010000000000000000000000) := (k 5 8 0x65a8295a86c721a908a1aad8f632424368333146a18c950d524ada62cc86b25fb4b)
set_option maxHeartbeats 0 in
private theorem b901 : ClosedState 218 (0x10081006000040000002000000000000000000, 0x2000000000000008088042109fff484010000000000000000000000) := (k 5 7 0x1561575bb1b1c48e6eb58bfadc0c4a9235fadf3329e06ea31fd7e56d5f4b)
set_option maxHeartbeats 0 in
private theorem b902 : ClosedState 218 (0x10001006000040000002000000000000000000, 0x20000000000000080880c2109fff484010000000000000000000000) := (k 6 9 0x52f1e52d7f230f93f856c954cd04f957cac99925a58f969832d3f6312b6992b51d2cb3cce474f0a7d8d334f89ca9699d3c27d2e7cdbe565bca595b4dafe0737)
set_option maxHeartbeats 0 in
private theorem b903 : ClosedState 218 (0x8016001002000040000002000000000000000000, 0x200000000000000000004210dfff484010000000000000000000000) := (k 6 9 0x63dad574f4ac0a195a66ca691324d9ec508ba4ae0a1736941488a85029f00db4fb2aaed60d120da6965445cabc509b6568d)
set_option maxHeartbeats 0 in
private theorem b904 : ClosedState 218 (0x8014001002000040000002000000000000000000, 0x200000000000000000204210dfff484010000000000000000000000) := (k 6 7 0xfd2cb2b2d3031519587b28e06c90d152eca444509a3659592b1a236da4ada8e07050fd1fb6b3fd4256d2b8887b2341b53350a7e0737)
set_option maxHeartbeats 0 in
private theorem b905 : ClosedState 218 (0x34001002000040000002000000000000000000, 0x200000000000000800004210dfff484010000000000000000000000) := (k 5 8 0x4dc97d2c50c68d2e5e9bda40ada7ea33781897a9f69a5acca78a8cde0653e9723)
set_option maxHeartbeats 0 in
private theorem b906 : ClosedState 218 (0x14001002000040000002000000000000000000, 0x200000000000000802004210dfff484010000000000000000000000) := (k 6 8 0x9bd6c97a6e91d8cae92f2665bd9ecad11376581933191d3ecb0d226064a8c2e9568db2d3e473509f03da853f5b2de5fd2e6f03)
set_option maxHeartbeats 0 in
private theorem b907 : ClosedState 218 (0x110001402000040000002000000000000000000, 0x200000000000000000404210dfff484010000000000000000000000) := (k 6 9 0xadcfca7a7f2b020d5d7e2be8e4acf92c62e23e71355abcd69f232964ac97896f9abc4c2c69f6594326a7cd3cb295140d65b6cfed6344f92e62ce9fabcd69727)
set_option maxHeartbeats 0 in
private theorem b908 : ClosedState 218 (0x510001002000040000002400000000000000000, 0x200000000000000000404250dfff484010000000000000000000000) := (k 6 10 0x12b2aa842aa249f8d42e513a5cf4508b9a78eb5509ba7c4f9b4afc7860c8c55e9655ed727a78b5c9e7e2dc60a7c5a2aebf4fc9695)
set_option maxHeartbeats 0 in
private theorem b909 : ClosedState 218 (0x510001002000040000002000000000000000000, 0x200000000000000000404250dfff484010000400000000000000000) := (k 5 7 0x24669a644ab24918951d59211722a87127b0aa4dd23aabe43a850c0caa943571d45a9f)
set_option maxHeartbeats 0 in
private theorem b910 : ClosedState 218 (0x110001002000040000002000000000000000000, 0x200000000000000040404250dfff484010000000000000000000000) := (k 5 8 0x17e4ae5f4152c698eb0d25e95bf43e43253295a08991d61b6522e6988bd3e4f55)
set_option maxHeartbeats 0 in
private theorem b911 : ClosedState 218 (0x410005002000040000002000000000000000000, 0x200000000000000010404210dfff484010000000000000000000000) := (k 5 8 0x9913e13eb90ab690992ad56a2810ba95b573ab447fa7e699923248a264d33252ac1)
set_option maxHeartbeats 0 in
private theorem b912 : ClosedState 218 (0x10005002000040000002000000000000000000, 0x200000000000000050404210dfff484010000000000000000000000) := (k 6 8 0x16d089a0bf49915a325521336d0a955d4413f2356b4ceb551a652ec24b497b25825b4485613ab4eaa25a144c91ae836d192144c969b06ca95)
set_option maxHeartbeats 0 in
private theorem b913 : ClosedState 218 (0x30001402000140000002000000000000000000, 0x200000000000000010404610dfff484010000000000000000000000) := (k 5 7 0xba596228d16d6093f8889a9051daba7c08936db51a5683ea8d72b7)
set_option maxHeartbeats 0 in
private theorem b914 : ClosedState 218 (0x30001402000040000002000000000000000000, 0x200000000000000010404610dfff584010000000000000000000000) := (k 6 10 0x1434d427c60be6ae09ba053e7cd5c9fc8427f6d27f372f996fdb0ab455d21a18206427c994ba9f5fa53cb49f290d0cb8cd6aa4fc2055f5709fabc44a1855ecafd9fc86dab9)
set_option maxHeartbeats 0 in
private theorem b915 : ClosedState 218 (0x430001002000040000002000000000000000000, 0x200000000000000010404650dfff484010000000000000000000000) := (k 5 8 0x14f2acaa868d5cabd56462af375a453eae55eab23cda7c45ed255cabd56476526e1a35755646f9)
set_option maxHeartbeats 0 in
private theorem b916 : ClosedState 218 (0x30001002000040000002000000000000000000, 0x200000000000000050404650dfff484010000000000000000000000) := (k 6 8 0x69cf4586860ca5cd85fa5750326f5734a55e867ed2e7a286305a73db2a548bb4a1d517a185f9f3430b9286957c8b92869560b4e3b55)
set_option maxHeartbeats 0 in
private theorem b917 : ClosedState 218 (0x10001002000040000002000000000000000000, 0x200000000000000012404610dfff484010000000000000000000000) := (k 6 9 0x5751ad114390d546494322e5364327aa94324260a9a7cc9d2b3d0a5d75a2127b0ae42c2b92b6aed17cc1493947197370cb11d8c58d963447327b682b53d344ff4b12ea5c9cf735)
set_option maxHeartbeats 0 in
private theorem b918 : ClosedState 218 (0x10001002000040080000000000000000000000, 0x2000000000000000000042109fff484010002000000000000000000) := (k 6 10 0x10d15a6121ac104d95c8d64851936955f9314960b0309555abc81956cb0954dd0217e7f485522fc518af90aad32f5)
set_option maxHeartbeats 0 in
private theorem b919 : ClosedState 218 (0x10001002000040003000000000000000000000, 0x2000000000000000000042109fff484090002000000000000000000) := (k 5 7 0x32c9a9747a857c94ba1449765ccc0a2f54cc843eaaa4a8d12866a197239289b99deac7)
set_option maxHeartbeats 0 in
private theorem b920 : ClosedState 218 (0x10001002000040002000000000000000000000, 0x2000000000000000000042109fff484091002000000000000000000) := (k 6 8 0x344cb0574bcbe53c4337a84285662858ef51321462e8bf40bd5a21ea81344b30ba15ccec750a3439864cbd2e28e99a055e9b)
set_option maxHeartbeats 0 in
private theorem b921 : ClosedState 218 (0x10001002000050000000000000000000000000, 0x2000000000000000000042109fff484092002000000000000000000) := (k 6 8 0x4d5530d226838b0b04eead0ad2e4ff518a95048d5fc0c2b5165f8409fc8d51845902ad2fc92aa536a108195850a04f60f6a14687b10d41a4a814d92520d52af)
set_option maxHeartbeats 0 in
private theorem b922 : ClosedState 218 (0x10001002000040000010000000000000000000, 0x2000000000000000000042109fff494092002000000000000000000) := (k 5 9 0x1729718e0deaf07b1bd02ad8297e7f0569ea9f65857bd65a236f55faa428d7e226af449728d)
set_option maxHeartbeats 0 in
private theorem b923 : ClosedState 218 (0x10001002000040000000000000000000000000, 0x2000000000000000000042109fff494092012000000000000000000) := (k 6 10 0x3d52d0cb5cc140d665cb566057ab66f56a04c1829fc65860b2e5a5faa441482abe62266c12bd7268925175ea8d)
set_option maxHeartbeats 0 in
private theorem b924 : ClosedState 218 (0x4001002000040000008000000000000000000, 0x2000000000000000010042109fff484010000000000000000000000) := (k 6 9 0x23457acb1d05555438aaa512366a990af90869508548832112b54a865ac91a2045afb2d420d4564695091432ca2196695099552205363451abd)
set_option maxHeartbeats 0 in
private theorem b925 : ClosedState 218 (0x4001802000040000000000000000000000000, 0x2000000000000000010042109fff484010008000000000000000000) := (k 6 9 0x2e56e34496a4693a869a16f6f1432d48eb2bd12f90a9a2964dd36061fcb709b5e8a3242b74a946cac90bd2aede13365aa8ff344a1918812ca99132266ab2117aa17d9532a21447390d959335)
set_option maxHeartbeats 0 in
private theorem b926 : ClosedState 218 (0x4001002000040000000000000000000000000, 0x2000000000000000010042909fff484010008000000000000000000) := (k 6 9 0x235f76526f4d068c745f9262fea2bd468bd17a995b8c711b2f2aa469433f9a87f8ffaf90d3fea31d07daa6cac9172278a111ad1b6868a35037fcd44196e20d1a40caf4d8a13faf4a323)
set_option maxHeartbeats 0 in
private theorem b927 : ClosedState 218 (0x1006000040400000000000000000000000, 0x2000000000000000014042109fff484010000000000000000000000) := (k 6 8 0x265174dc27b2fbea8e2666afb137b6846a9f6598a7253e6b2315623d422651a2fca13f80eeda41a853741)
set_option maxHeartbeats 0 in
private theorem b928 : ClosedState 218 (0x1006000040000000000000000000000000, 0x2000000000000000014042109fff484410000000000000000000000) := (k 6 8 0x15e3892393a1a1832740a6415355349555053e2a441d422fda2ab469550e36d07157944868714b8af44d045fb0533350adbed5e4f8ad0f2689c4255024b47938abd56f9)
set_option maxHeartbeats 0 in
private theorem b929 : ClosedState 218 (0x400005002000040000000000000000000000000, 0x200000000000000001404210dfff484010000000000000000000000) := (k 6 8 0x15532448eae2043ece699aad4413f57aaa5ad10bd96840eaa81106995f81cc6b9fa5592c10f9288f912891aa4c91f8a91125c94444a04559c4e6324265125cafd8341)
set_option maxHeartbeats 0 in
private theorem b930 : ClosedState 218 (0x420001002000040000000000000000000000000, 0x200000000000000001404610dfff484010000000000000000000000) := (k 6 8 0x504c10a15685c9842fd13414c8bf60cf44b8ad09564a860e15b2e4aa4aafd835508ed5eaa7da5ad1)
set_option maxHeartbeats 0 in
private theorem b931 : ClosedState 218 (0x400001002000040000000000000000000000000, 0x200000000000000003404610dfff484010000000000000000000000) := (k 6 8 0x4997ad1132264e66589927e68d5df22b665a65133d0c7344a22652e18e9944d54908ab0febd6892717a4f87f1cd932115759642fb9e96524250aa66915a40a7c68a36ab07)
set_option maxHeartbeats 0 in
private theorem b932 : ClosedState 218 (0x4000000001002000040000000000000000000000000, 0x200000000000000041404210dfff484010000000000000000000000) := (k 6 9 0x18321060d956e25ceb0d4cd04596424a8b28d29596860d9460d061ac90d110a9915760ade420692667e9713e408ea2052ac195819646a90bf2264660ade1b1d)
set_option maxHeartbeats 0 in
private theorem b933 : ClosedState 218 (0x400000000001002000040000004000000000000000000, 0x200000000000400041404210dfff484010000000000000000000000) := (k 5 7 0xd13046908f1e5f62dd56f90b93450a3ed82bd04867a514286f09386cfd82c9)
set_option maxHeartbeats 0 in
private theorem b934 : ClosedState 218 (0x400000000001002000040000000000000000000000000, 0x200000000000400041404210dfff484010004000000000000000000) := (k 6 9 0x2e47db4468952152f93885b9041e9c5330d0a9cc65a3244c99321172f917e7d972bd17ad19e84cafc9b1723c9565fade1a85)
set_option maxHeartbeats 0 in
private theorem b935 : ClosedState 218 (0x1002000040000000000000000000000000, 0x200000000040400041404210dfff484010000000000000000000000) := (k 6 9 0xa096e16ebf8b9375064ebd22e486aec929a346460ad4b9832126323648a9cc4d17ccb4559612287916f81345f71d)
set_option maxHeartbeats 0 in
private theorem b936 : ClosedState 218 (0x100008000040032000040100002000000000000000000, 0x2000000000000000000001101fff400000000000000000000000000) := (k 5 8 0x14795a462a493450af408af2b29767ccc918af8293332c843e91e408812a556a3)
set_option maxHeartbeats 0 in
private theorem b937 : ClosedState 218 (0x8000040032000040100002000000000000000000, 0x2000000000100000000001101fff400000000000000000000000000) := (k 6 9 0x12115b330a39594999a42390af909439994c0afa6caeda4ad33182a6c86ab7d1824ac95c86da11155a34cea22c9a492162457b06ab451522ab5195a665066b0d)
set_option maxHeartbeats 0 in
private theorem b938 : ClosedState 218 (0x8000040032000040100000000000000000000000, 0x2000000000000000000001101fff400000002000000000000000000) := (k 6 9 0x28ccf32c48ec251cc9a68ab38af44cd2bb092ba4c44a28972ae4e156a99094519327484aead8419575f15e664ad9eaf)
set_option maxHeartbeats 0 in
private theorem b939 : ClosedState 218 (0x8000044032000040000000000000000000000000, 0x2000000000000000000001101fff400100000000000000000000000) := (k 6 10 0x2bd5228da72d13904bac6a2b0d1ce23052b2b146294b13f854a3c54aa29728e8e1cc39abc629619a838aaea2a349c8c698bcab434dea4d4cf56dfe822a4beb154714767e8a5eec741163a0cd6c333)
set_option maxHeartbeats 0 in
private theorem b940 : ClosedState 218 (0x100008000040032000040004000000000000000000000, 0x2000000000000000000005101fff400100000000000000000000000) := (k 4 6 0x9333cc72acb28cf57c4ccb)
set_option maxHeartbeats 0 in
private theorem b941 : ClosedState 218 (0x100008000040032000040000000000000000000000000, 0x2000000000000000000005101fff400104000000000000000000000) := (k 6 8 0x2f451890c4d1eb115228c40b1c63d1d622f4afac666274418791473d0cb2147ac646f50af52857a8c4cd2346a958e4cc57a953a32c2a8d67122249ac433893444638daaf38a0556c5)
set_option maxHeartbeats 0 in
private theorem b942 : ClosedState 218 (0x48000040032000040000000000000000000000000, 0x2000000000100000000005101fff400100000000000000000000000) := (k 6 8 0x2bd02c1444578e64ea233d266256815787115138a2281558c14454ac501ccfe816092748c972055e544c1444564b8ab29338b2552f5)
set_option maxHeartbeats 0 in
private theorem b943 : ClosedState 218 (0x8000008000040032000040000000000000000000000000, 0x2000000000100040000005101fff400100000000000000000000000) := (k 6 8 0x2bc9594190a66f525a32642a3a9b3d11332e9a2c58a2c5ea484b1116c956b1c2069256851cacafccd8aab)
set_option maxHeartbeats 0 in
private theorem b944 : ClosedState 218 (0x8000040032000040000000000000000000000000, 0x2000000008100040000005101fff400100000000000000000000000) := (k 6 9 0x17b21272b10af4b6aaad246c50c993bd42c69a44e7215eb1629332f45469a484205075999ac5ea2f22225138849abd62099d5ce2af2f31140b15577d)
set_option maxHeartbeats 0 in
private theorem b945 : ClosedState 218 (0x100008040032000040008000000000000000000000, 0x2000000000000008000001101fff400000000000000000000000000) := (k 6 8 0x31c5c899a3c8db095432512588478a46495ede2acb949dcc5ca5c3c858d84ba049ae51f5138864d158281)
set_option maxHeartbeats 0 in
private theorem b946 : ClosedState 218 (0x8040032000040008000000000000000000000, 0x2000000000000108000001101fff400000000000000000000000000) := (k 6 9 0x4981a9f51256d847aaca28af54a961046a3ec2895ccac31cab12b6f12b736284188bbf8b5ea12b49dac8f5cd3c44849c4ee660863c4d5b3d)
set_option maxHeartbeats 0 in
private theorem b947 : ClosedState 218 (0x8040032000040000000800000000000000000, 0x2000000000000008000001101fff400008000000000000000000000) := (k 6 8 0x12606a224fabdb0ae45352a56cf4a6ac24a81fa4d73492de25491db67a28a106b163dfe8634c5693a8b2ac2a506c7a78ab0a69c6de0ee79b0ac692f5)
set_option maxHeartbeats 0 in
private theorem b948 : ClosedState 218 (0x8040032000040000000000000000000000000, 0x2000000000000008000001101fff400008000800000000000000000) := (k 5 8 0x63cf4b7d2417a9d13ab70790baad162945b53aab63d3c3d56e3d47ad849685d499eb6f4e98e7f)
set_option maxHeartbeats 0 in
private theorem b949 : ClosedState 218 (0x800000040032000048000000000000000000000000, 0x2000000000000008008001101fff400000000000000000000000000) := (k 5 7 0x2f616255dbea32d0ff230b12ae5a2b52d23c7f4589a8abafa055f33)
set_option maxHeartbeats 0 in
private theorem b950 : ClosedState 218 (0x800000040032000040008000000000000000000000, 0x2000000000000008008001101fff408000000000000000000000000) := (k 6 10 0xa5a4658e5b1707e2dd261031705b49adede27369516960e645c2ccf0816295a0e36d4a881a488596d7293abcac5ca561e5113055a4d55f08f5ca932b19141911614b0cd572a4a2d0333)
set_option maxHeartbeats 0 in
private theorem b951 : ClosedState 218 (0x800000040032000240000000000000000000000000, 0x2000000000000008008001101fff408008000000000000000000000) := (k 5 7 0x2920ff0d96c5c274935b8a4adcfe13ab7292a55fcac4d89d5b90226d6f608b73f8b72051f33)
set_option maxHeartbeats 0 in
private theorem b952 : ClosedState 218 (0x800000040032000040000000000000000000000000, 0x2000000000000008008001101fff608008000000000000000000000) := (k 6 11 0x26cb715a5b98ca4cac12aa54d9112ae3fb056e0c52e4e2a914acb1529b21a5cade8e2dc9ad5c5cac22ae238707f4456ec14088f15650d6ec99bd5a8b)
set_option maxHeartbeats 0 in
private theorem b953 : ClosedState 218 (0xc0032000040000000000000000000000000, 0x2000000000000808008001101fff400000000000000000000000000) := (k 6 10 0x4b52b49dbc0fe93b7a3c498933fafc0a3126b10beb795dbcfe4ac256570d2e57ed315f91ade11e2957f2da5b1c5142a8afce5036f9594914d4e67b210b163cb4a68589036d9ccae96af)
set_option maxHeartbeats 0 in
private theorem b954 : ClosedState 218 (0x2000400320000c0000000000000000000000000, 0x2000000000000808008081101fff400000000000000000000000000) := (k 5 7 0x255522555a93162569613b94995a6c516aa9a8b9a1a5c95886a6d6e25495ae5528b)
set_option maxHeartbeats 0 in
private theorem b955 : ClosedState 218 (0x200040032000040000000000000000000000000, 0x2000000000000808008081101fff480000000000000000000000000) := (k 6 8 0x1492d2b8d5445d84a1aaa5552a658c7a485ccac2de938914969decb0b034347dbc5688b5b96f4d93b2aa831465ba54fe4453b3d51f5f)
set_option maxHeartbeats 0 in
private theorem b956 : ClosedState 218 (0x40032000040000000000000000000000000, 0x2000000000000808208081101fff400000000000000000000000000) := (k 6 9 0x15518ebf0935f8bdafd8f2321a07b17eda93b78c118261093608c16498c4ea957e24c5cb3c4797e96a8e960276eeb70bdb0a22b9b7a3c4a8bd5cafda72b)
set_option maxHeartbeats 0 in
private theorem b957 : ClosedState 218 (0x8002032000040108000000000000000000000, 0x2000000000000000000041101fff400000000000000000000000000) := (k 4 5 0x1312633502dcad276b15f44845a26c313)
set_option maxHeartbeats 0 in
private theorem b958 : ClosedState 218 (0x8002032000040008000000000000000000000, 0x2000000000000000000041101fff400100000000000000000000000) := (k 6 9 0x1310c552db44593dabc4c2bf3144c4853140db68a1bd2b07b899dec29d10220545989575bc369e5ea1b54116140cd58aab0fa44cee29aa5aaf13458989c4f6c7)
set_option maxHeartbeats 0 in
private theorem b959 : ClosedState 218 (0x8002032000040000000000000000000000000, 0x2000000000000000000041101fff400008000000000000000000000) := (k 6 9 0x10aad26c7aaac13355bd5174f08b4e972275362629e8b0cf48e31672a7a2d572f0a560896cdd621399ba4c7ad3d6e22d8e7f)
set_option maxHeartbeats 0 in
private theorem b960 : ClosedState 218 (0x8000032000040000000000000000000000000, 0x2000000000000000000043101fff400000000000000000000000000) := (k 6 10 0x2af614c42be7a2f48f7ac8414928d8f2d44c31e621273189c168e1076d23b4918e2dec7a4c5c15a44c86cb139eac457aa225f492a2af898b94f4a4949a8c5e3a26e9c9572be26107618ed460ac5)
set_option maxHeartbeats 0 in
private theorem b961 : ClosedState 218 (0x1002032000040000000000000000000000000, 0x2000000000000000008041101fff400000000000000000000000000) := (k 6 10 0x56db4b91454a972d3045d7cbf63d0c26d9e4f55f332de698aa9933114d98cb53d57a860afd155f3da5c5c5154b98864cd45796169c149aa8a4d1a66311669811345abcac17b4b55d128b57d55732f)
set_option maxHeartbeats 0 in
private theorem b962 : ClosedState 218 (0x10000320000c0000000000000000000000000, 0x2000000000000000008043101fff400000000000000000000000000) := (k 6 8 0x4d8f59fcdc4dc1c7a85cade0e4167e8b15144d339b8934d420ea30509bac5eb119fa5c0f538a57051526493541c4e7e26a4d15340d560eaf)
set_option maxHeartbeats 0 in
private theorem b963 : ClosedState 218 (0x1000032000040000000000000000000000000, 0x2000000000000000008043101fff480000000000000000000000000) := (k 6 10 0xc71375198e7f15731cd33fd7c9194b8babc899ea107329064bb1e864d88ba25a73f27a15fb29514f67e657a9314f42cb11a8a86f5165988af1bd2f48d357aa760f33)
set_option maxHeartbeats 0 in
private theorem b964 : ClosedState 218 (0x32000040000000000000000000000000, 0x2000000000000000009041101fff400000000000000000000000000) := (k 6 10 0x9bc340f63467b179b889222752ea13730a8eca8529415b4c6cb3f88cce1ab11a227a98a762e4f5372ae9bcac294955f895224b157c5e1b0b)
set_option maxHeartbeats 0 in
private theorem b965 : ClosedState 218 (0x80041a000140000000000000000000000000, 0x2000000000000000000001121fff400000000000000000000000000) := (k 5 7 0x27c2fd732b17a5ca2c4f91695acc4b46f8692704fd471a910919abf66e9b)
set_option maxHeartbeats 0 in
private theorem b966 : ClosedState 218 (0x441a000140000000000000000000000000, 0x2000000000000000000801121fff400000000000000000000000000) := (k 5 7 0x2a2abc2c4997242ebaa8cec2666f2d0b96984fb4e964d4ad972d3a28711a75b4de5b2b)
set_option maxHeartbeats 0 in
private theorem b967 : ClosedState 218 (0x41a000140000000000000000000000000, 0x2000000000000000000805121fff400000000000000000000000000) := (k 6 10 0x262b912d98cdc41a5a95881d46632910a9495b0b1a2d265a0b6a668b292932d958499494dd0a9f09397813683b095a9318e854fe8e6323)
set_option maxHeartbeats 0 in
private theorem b968 : ClosedState 218 (0x1a000140800400000000000000000000, 0x2000000000000000000001521fff400000000000000000000000000) := (k 6 10 0x253132471110baa840b0491c451b3d10b09347d1189da47a2273b47d1146cd428a54e732b2aa859a72932c344e81ad2220d3b2383a16224911069986820e8f434c29e9fe232d)
set_option maxHeartbeats 0 in
private theorem b969 : ClosedState 218 (0x1a000140800000000000000000000000, 0x2000000000000000000001521fff400000400000000000000000000) := (k 5 8 0x28a990918693ab307548823652889d5821270d47d231114acb57a48c85a4d729f)
set_option maxHeartbeats 0 in
private theorem b970 : ClosedState 218 (0x1a000340000000000000000000000000, 0x2000000000000000000001521fff400800000000000000000000000) := (k 6 7 0x12b4442f54a4ac419ed630d0fe1c43fac61a9b129959458883ba562168588ac44282ad6d3795af61a9f)
set_option maxHeartbeats 0 in
private theorem b971 : ClosedState 218 (0x1a000140000000000000000000000000, 0x2000000000000000000001521fff600800000000000000000000000) := (k 6 8 0xb94f82e4b69f59c1c1ac2168a9a96d3f1327a4fc418d64da7e8b1126a2344fd1459cd62613745888b34449a8b14dc365a97)
set_option maxHeartbeats 0 in
private theorem b972 : ClosedState 218 (0x800212000140800000000000000000000000, 0x2000000000000000000001129fff400000000000000000000000000) := (k 6 8 0x1463fd44fd13a16eb9275464a451ae5272b04dcba7f49c2c52496a565256d3a2625d113514b496e2c9495d544fd9894d96d6e6e9b)
set_option maxHeartbeats 0 in
private theorem b973 : ClosedState 218 (0x212000140800000000000000000000000, 0x2000000000000000000801129fff400000000000000000000000000) := (k 6 9 0x22e8ea9441482cae3a4c62e932464daae9584de56a322e4466e9b5b856d471d2ea4ca23312225163b2b52b1414a1fc3d52644a456f299b92d4c62f0b)
set_option maxHeartbeats 0 in
private theorem b974 : ClosedState 218 (0x212000340000000000000000000000000, 0x2000000000000000000001129fff400800000000000000000000000) := (k 4 7 0xa2cfc5167e88cacfeb111e858959fd62b7)
set_option maxHeartbeats 0 in
private theorem b975 : ClosedState 218 (0x612000140000000000000000000000000, 0x2000000000000000000001129fff600800000000000000000000000) := (k 6 9 0x2a28794cfd2b12b9f828c3cd868e8f5893162c8ca0a624de530b09b9b82fca4204734dcdcb94681fd4ab3252244fd9ba6cdf1f)
set_option maxHeartbeats 0 in
private theorem b976 : ClosedState 218 (0x212000140000000000000000000000000, 0x2000000000000000000001529fff600800000000000000000000000) := (k 5 9 0x53d3f07962937314f507316d366388525a7151d15628f2be28e564dca8ca5371f)
set_option maxHeartbeats 0 in
private theorem b977 : ClosedState 218 (0x8800012000140002000000000000000000000, 0x2000000000000000000001329fff400000000000000000000000000) := (k 6 8 0x1130b337a4c27c9382ac427e26c596b446829681dc624ad6b1fa4e0aa326a246821bc9f9b8912f53a2cb0508e57056cddfa3174d389bd2644432d94476233915a9f2222b53f4113e5949f9bc158a8b)
set_option maxHeartbeats 0 in
private theorem b978 : ClosedState 218 (0x8002012000140002000000000000000000000, 0x2000000000000000000801329fff400000000000000000000000000) := (k 5 6 0x255372742e526911323d52244e5e4fb1c339392f89ba0c41a274d378830c588ab53e8b)
set_option maxHeartbeats 0 in
private theorem b979 : ClosedState 218 (0x8000012000140002000000000000000000000, 0x2000000000000000000803329fff400000000000000000000000000) := (k 6 8 0x45d130553398e99a747a8f59191308f91c15263d5139e91726e69c4666b110545dea28c11a9f9b939a0a2e2244c89a7e5f226a79bc09ca36567151a3d26c5)
set_option maxHeartbeats 0 in
private theorem b980 : ClosedState 218 (0x8800412000140000000000000000000000000, 0x2000000000000000000001329fff400002000000000000000000000) := (k 6 10 0x8b12e85ca44891a565610bfa45579ad442e89b4fd750242c27e163f6d68b32cdc2ae9f3794622cb105b958fd45a4d2eb9)
set_option maxHeartbeats 0 in
private theorem b981 : ClosedState 218 (0x8000412000140000000000000000000000000, 0x2000000000000000000801329fff400002000000000000000000000) := (k 6 11 0x13144c3d53ba8b144b451bd56226e98c8c11757a5c4d272905f16e6f096994913f66e06fbaa4d729f4587a9314b4cb3726e55efe4dedea7ca4fe14a2e53e8b2269ba4d8f0b)
set_option maxHeartbeats 0 in
private theorem b982 : ClosedState 218 (0x8000012000140000000000000000000000000, 0x2000000000000000000001729fff400002000000000000000000000) := (k 6 9 0x13b049a7c8f35a7644536a3133839298991f4465a9704fcae2e4ccc5888b09319482dcae314b6931112ddea839ba7e16d3)
set_option maxHeartbeats 0 in
private theorem b983 : ClosedState 218 (0x800052000140000000000000000000000000, 0x2000000000000000008001329fff400000000000000000000000000) := (k 6 8 0xaba2e664d67e93286ab84fdae7e06588cfd46c51379fafc26f494d42ac5e4ad46544894bcc67f05)
set_option maxHeartbeats 0 in
private theorem b984 : ClosedState 218 (0x52000140000000000000000000000000, 0x2000000000000000008801329fff400000000000000000000000000) := (k 6 8 0x1271334c1268926546bf028e7f130799c8adb2c5d2650427ea3ada673788aac978bf13288aad8e0bd4fc5c5f9374f92f55cada70b)
set_option maxHeartbeats 0 in
private theorem b985 : ClosedState 218 (0x12000140010000000000000000000000, 0x2000000000000000008001369fff400000000000000000000000000) := (k 6 9 0x2f97fa289b9bc5c82816c739bc5d12137aa947a2c5d113ecac3f92e4e93f9485f55c1c22672a28949947182851a2444666715285b15d3ecdc832af0b2a2aa87157d2f26e9fb8ccd0b0d)
set_option maxHeartbeats 0 in
private theorem b986 : ClosedState 218 (0x2012000140000000000000000000000000, 0x2000000000000000008001369fff400010000000000000000000000) := (k 6 8 0x2741bd3a24c92911174e8834de1a7f1062457e4dc262a59bc357a9f2ac9ba1a4a53221a7f2657e11655d261077d3fcdd3eb7)
set_option maxHeartbeats 0 in
private theorem b987 : ClosedState 218 (0x12000140000000000000000000000000, 0x2000000000000000008003369fff400010000000000000000000000) := (k 5 8 0x16e5d488418d2c152c3420d4a08386a957e21a41a944de2e0be8510638982a586af6669d)
set_option maxHeartbeats 0 in
private theorem b988 : ClosedState 218 (0x1000000401a000040000010000000000000000000, 0x2000000000000000000001121fff500000000000000000000000000) := (k 5 7 0x1bd5f05216216af4989dabcf64ad7b58d36bf0629ce8a2e5221f47163862c4d294adfaab)
set_option maxHeartbeats 0 in
private theorem b989 : ClosedState 218 (0x1000000401a000040002000004000000000000000, 0x2000000000000000000001121fff500000010000000000000000000) := (k 5 7 0x1bd269105b31ce3610e215e9da9899a04ef390918fc440e2755489f32449afd22fd)
set_option maxHeartbeats 0 in
private theorem b990 : ClosedState 218 (0x1000000401a000040000000004000000000000000, 0x2000000000000000000001121fff500002010000000000000000000) := (k 6 8 0x10525a95afc2bcb9829a61525c9747b5fa7c88a0a0914dc7d2b5f895a229f69af41d46092d85a55661fa7513b35578299c4117613ad549998e3acd45fa5552c9)
set_option maxHeartbeats 0 in
private theorem b991 : ClosedState 218 (0x1000000401a000040002000000080000000000000, 0x2000000000000000000001121fff500000010004000000000000000) := (k 6 9 0x91222555157eaa442897bf552c512f47d0ab9042a04b607f11489334bdfa951138f84e92f47ccb6123e7753c7e47eba71)
set_option maxHeartbeats 0 in
private theorem b992 : ClosedState 218 (0x1000000401a000040000000000080000000000000, 0x2000000000000000000001121fff500002010004000000000000000) := (k 5 7 0x34c2fd7a27592af11f55497c557a1d45f9949564aa4828c52f5a64dd1347d7e9f)
set_option maxHeartbeats 0 in
private theorem b993 : ClosedState 218 (0x1000000401a000040000000000000000000000000, 0x2000000000000000000001121fff500000010004080000000000000) := (k 6 9 0x4458a5ea7c57b24223659889fcae8aab0b627cbd8288a93395af5a61522a6ee2a6bab31151d552af648950fd2799c7e8fd3a91162a3c42c206a2308a572851fa4ad319985344c39aef2b179c5568b)
set_option maxHeartbeats 0 in
private theorem b994 : ClosedState 218 (0x10200044012000040002000000000000000000000, 0x2000000000000000000001129fff500000000000000000000000000) := (k 5 7 0x16116156e7e5545c9976710256d6e5f632723155a2fb2f47ce2f5)
set_option maxHeartbeats 0 in
private theorem b995 : ClosedState 218 (0x10200044012000040000000000000000000000000, 0x2000000000000000000001129fff500002000000000000000000000) := (k 6 8 0x47c9ac8c59ec25fe2e304af09749a46bd97b4c4a895b3ab616e57a25fa5241feb6710ee329ea83071458de956086084b9c5366f1025251f38a2d5ac9)
set_option maxHeartbeats 0 in
private theorem b996 : ClosedState 218 (0x100000c4012000040000000000000000000000000, 0x2000000000000000200001129fff500000000000000000000000000) := (k 6 9 0x10b2934b07ed2d4642d8e3f4163c0d6e5f0b57b2424e7e3f4ad978659c672ab25a918810957edce5ed3)
set_option maxHeartbeats 0 in
private theorem b997 : ClosedState 218 (0x10000044012000040000000200000000000000000, 0x2000000000000000200081129fff500000000000000000000000000) := (k 5 9 0x1130bd6982e4de40c2c55e265ca4d563f424e7655cf585d545cd3d932f2d6083bdb2451aae7f1f)
set_option maxHeartbeats 0 in
private theorem b998 : ClosedState 218 (0x10000044012000040000000004000000000000000, 0x2000000000000000200081129fff500000000200000000000000000) := (k 6 8 0x11f48c9f9234be9626c8fa46a99d8af31e16bf25e103614e857a045198e9149aac040a4ec33f9193f2f47ea7e5ed3)
set_option maxHeartbeats 0 in
private theorem b999 : ClosedState 218 (0x10000044012000040000000000000000000000000, 0x2000000000000000200081129fff500000000204000000000000000) := (k 6 10 0x57d2f28e42d6909364956fd9792f5147fa58791842759255a045992fb39c6aeaf2b68994f918710e32d0e2af97b1c27e4615e9d24c4eece2e61649d1457bf65ed3)
set_option maxHeartbeats 0 in
private theorem b1000 : ClosedState 218 (0x10000004052000044000000000000000000000000, 0x2000000000000000000041129fff500000000000000000000000000) := (k 6 9 0x4fc5c3d828a4d1151a64d301defa792286f5795a59437916755491131c51893638bc45c9345ccd32ab)
set_option maxHeartbeats 0 in
private theorem b1001 : ClosedState 218 (0x10000004052000040000000000000000000000000, 0x2000000000000000000041129fff504000000000000000000000000) := (k 6 11 0x4fcb1856a4c89579458ba5609b57cbc4fa2e58cababe5e755584be269bb1caf5f893224bd2ac22e814aabda70b15e4fd7ecf)
set_option maxHeartbeats 0 in
private theorem b1002 : ClosedState 218 (0x10000004012000040000000000000000000000000, 0x2000000000000000000041169fff500000000000000000000000000) := (k 5 6 0x17a5ba144aab695b048b98329133bf8bed6e5f0b)
set_option maxHeartbeats 0 in
private theorem b1003 : ClosedState 218 (0x10000040016000040002000000000000000000000, 0x2000000000000000000005121fff500000000000000000000000000) := (k 5 8 0xf2934a9c44a8ad15e2bcfa954998a1c4950713a8713ed6d3a810932df1f53ce253e9291)
set_option maxHeartbeats 0 in
private theorem b1004 : ClosedState 218 (0x10000040016000050000000000000000000000000, 0x2000000000000000000005121fff500002000000000000000000000) := (k 3 6 0x7149a355e1c55ac7)
set_option maxHeartbeats 0 in
private theorem b1005 : ClosedState 218 (0x10000040016000040000000000000000000000000, 0x2000000000000000000005121fff510002000000000000000000000) := (k 6 9 0xc118e9f0bd938af2f44886b26d02b746c8c2064d4fd3a40cc71499498e7d15a639bd221467d18e51a7c8b89b81add02bf03da055e14544a757a12a9d06b4ea244a95b4ea056ed3)
set_option maxHeartbeats 0 in
private theorem b1006 : ClosedState 218 (0x10000002216000040000000000000000000000000, 0x2000000000000000000045121fff500000000000000000000000000) := (k 6 9 0x4b42dcaf4e96b31d2d15f316496d4de0b272ae157adc153a2fc2deaf059bc7c2bed6204912de8fa656e2bda62d31f4dd7f29)
set_option maxHeartbeats 0 in
private theorem b1007 : ClosedState 218 (0x10000000216000040000000000000000000000000, 0x2000000000000000000047121fff500000000000000000000000000) := (k 6 9 0x2e95a15e812256e2bc9badd3217f210a1d6d4b5fc5d272933c64841a2d9e1e432aa22dd135b9b820d6f0504cd6d36bf9489b1369b86f266b7050fe204bd4dafd3b1f)
set_option maxHeartbeats 0 in
private theorem b1008 : ClosedState 218 (0x10008002016000040002000000000000000000000, 0x2000000000000000000045321fff500000000000000000000000000) := (k 5 6 0xbfccc4fa4424cb7489032912d4e52a0c43aa7efe4443ab266e79)
set_option maxHeartbeats 0 in
private theorem b1009 : ClosedState 218 (0x10008002016000040000000000000000000000000, 0x2000000000000000000045321fff500002000000000000000000000) := (k 6 9 0x16660a74c7252958c718f6d3897f2a694c7c2dd1657d3d062de6f0515d51422cafb5cd5022bd8ec9094a7d6e28a999329d28a99a055ed3)
set_option maxHeartbeats 0 in
private theorem b1010 : ClosedState 218 (0x10008000016000040000000000000000000000000, 0x2000000000000000000047321fff500000000000000000000000000) := (k 6 10 0x4dccf252315562ad6d3889d13255adb5308bba933294196b9bc7c949922934b27452652c555c5c5ac5967279558a315a8f678d32725b471a8851917334caad8b11)
set_option maxHeartbeats 0 in
private theorem b1011 : ClosedState 218 (0x10000000016000040000000000000000000000000, 0x2000000000000000008045321fff500000000000000000000000000) := (k 5 8 0x133290e29d23e1c53aab8b94704cb4d272b256cf1461377f9fc7e0b21)
set_option maxHeartbeats 0 in
private theorem b1012 : ClosedState 218 (0x10100000052000044000000000000000000000000, 0x2000000000000000000005125fff500000000000000000000000000) := (k 5 8 0x4ed271125697e22ca91269955c4c08b50c733aaa4299811343d3aa655711)
set_option maxHeartbeats 0 in
private theorem b1013 : ClosedState 218 (0x10100000012000044000000000000000000000000, 0x2000000000000000000005165fff500000000000000000000000000) := (k 6 9 0x5f8c715f4555c4c2ac992e68b111a65584c8c244cf2ab9e8792bd1f82885a273dae91744485a22d3226596161526f0c28d88aae8b27)
set_option maxHeartbeats 0 in
private theorem b1014 : ClosedState 218 (0x1010000001a000040100000000000000000000000, 0x2000000000000000000005125fff504000000000000000000000000) := (k 5 7 0x42cc210b0b48dd505127898911d62222251132bf094dce5ea7a4e1745)
set_option maxHeartbeats 0 in
private theorem b1015 : ClosedState 218 (0x10100000012000040100000000000000000000000, 0x200000000000000000000512dfff504000000000000000000000000) := (k 6 9 0x30dd4575578fcd455e3f052526791785d141571f9a847c5b130a249c2c22cc785cd4186c25cd612465305ba8b9ca4cf14f94c2e8b27)
set_option maxHeartbeats 0 in
private theorem b1016 : ClosedState 218 (0x10100000012000040000000100000000000000000, 0x2000000000000000000005125fff504100000000000000000000000) := (k 6 9 0x1292aebacd52d25296c144a60a15f29a28bf7e89932452cdebf7bc4c24f29a28d347e5b171332669498f27ba881c9dfa15ef70bf8bc0c1337157aca81c9e8a2666f41493d1493b1e5b0b)
set_option maxHeartbeats 0 in
private theorem b1017 : ClosedState 218 (0x10100000012000040004000000000000000000000, 0x2000000000000000000005125fff504100000100000000000000000) := (k 6 9 0x4d52d37c7c274a924cde0927f4cafc45a5ac90c99a885aacc92173512989c16ea0e2c754e5b2719e0eaab10393c1616fd)
set_option maxHeartbeats 0 in
private theorem b1018 : ClosedState 218 (0x10100000052000040000000000000000000000000, 0x2000000000000000000005125fff504104000100000000000000000) := (k 5 6 0x5fbdc2fdef1114f57881ca57e4dca58af93dcc93c45570b)
set_option maxHeartbeats 0 in
private theorem b1019 : ClosedState 218 (0x10140000012000040000000000000000000000000, 0x2000000000000000000005165fff504104000100000000000000000) := (k 5 6 0x13313b171333cc2c444999e90b45d3b5324e56d657b8d38b8b9c9e1745)
set_option maxHeartbeats 0 in
private theorem b1020 : ClosedState 218 (0x10100000012000040000000000000000000000000, 0x2000000000000000040005165fff504104000100000000000000000) := (k 6 9 0x85ccc13e798589189c9c264c21331393a076115781885a2eab93ca488911818f720693d86eb350af94a2e8896544418529b2dc61645d0b818af2fb2916657c4c2653e122abb2c45ef45)
set_option maxHeartbeats 0 in
private theorem b1021 : ClosedState 218 (0x1000002001a000040000000000000000000000000, 0x2000000000000000100005125fff500000000000000000000000000) := (k 6 8 0xa4916b317e64abc5788159848cd495bf5562ccaf2ae489faab9ea54516521165149155c9c2aec21c4df238aae447c7b5f8889448fafc409167e98f3d4ad56c5)
set_option maxHeartbeats 0 in
private theorem b1022 : ClosedState 218 (0x10000060012000040000000200000000000000000, 0x200000000000000010000512dfff500000000000000000000000000) := (k 5 8 0x4bf0ab98389844fb06c2b91291bd6ead18e1c424f16ad5cb248592f49957121abe2e3eab)
set_option maxHeartbeats 0 in
private theorem b1023 : ClosedState 218 (0x10000060012000040000000004000000000000000, 0x200000000000000010000512dfff500000000200000000000000000) := (k 6 8 0x1fca91969f049ae6c28d0aaca561568ad0e215e5330d8573050b628caf3d92f85afc4e8ad1464fd5eb949857a7d3f31d8aab)
set_option maxHeartbeats 0 in
private theorem b1024 : ClosedState 218 (0x10000060012000040000000000000000000000000, 0x200000000000000010000512dfff500000000204000000000000000) := (k 6 10 0x5ca424d53d514fd97a962cc8588596d272f1571fababc5793da5849d4424d9255c2c8584eae4c549dee5ec70614adb0c14a4b2696326162bd5727)
set_option maxHeartbeats 0 in
private theorem b1025 : ClosedState 218 (0x10008020012000040002000000000000000000000, 0x200000000000000010004512dfff500000000000000000000000000) := (k 6 8 0x27d3d13d57a5e2ae2e6d68b8fa4c2bc8b5c847e6a9f23e4a8af5cd967b0b0d649a164446f11124d1f40a2e9a5e52b2b494cf4fac5)
set_option maxHeartbeats 0 in
private theorem b1026 : ClosedState 218 (0x10008020012000040000000000000000000000000, 0x200000000000000010004512dfff500002000000000000000000000) := (k 6 10 0x13d94d2c112379a8a28fb355ca9213a579f442e4415f0b22d261130b243655251f3ecd67ac92ca216949455e2d28b8f9650b2d2d272915e2feaf49c2c55e171f5c827ee6af47cab92b57de58b05)
set_option maxHeartbeats 0 in
private theorem b1027 : ClosedState 218 (0x10000020012000040000000000000000000000000, 0x200000000000000010804512dfff500000000000000000000000000) := (k 6 8 0x67aae17e9950e6a27f7f56d544d537b1a962dc5948557893255570babcf42aeab578bf44864abc90a5ec75699e4142b6ab9fcad8afd)
set_option maxHeartbeats 0 in
private theorem b1028 : ClosedState 218 (0x10000840012000040100000000000000000000000, 0x2000000000000000100025125fff500000000000000000000000000) := (k 6 8 0x4d49a9ef4f07d13e599bedf3b20acb2a2578612aab09f67e16ca36297b1f5eeab2aac5ac2444aa9c4a1ab59220c3895a93d0c9ea7e1c4ee56dad568b)
set_option maxHeartbeats 0 in
private theorem b1029 : ClosedState 218 (0x10000800012000040100000000000000000000000, 0x2000000000000000100065125fff500000000000000000000000000) := (k 6 9 0x62c4442d9294aab21011d268b18aab9385791655c9e1626445ac2c92da60ac24cafe07351352db5d2b35781848845da4736d129abd864e05d0e64e9fdb64305)
set_option maxHeartbeats 0 in
private theorem b1030 : ClosedState 218 (0x10000800012000044000000000000000000000000, 0x2000000000000000100025125fff500100000000000000000000000) := (k 5 9 0x4148897f4dc14cfe51db60b272c25842b5165783888d2b6936f0f3612da055715)
set_option maxHeartbeats 0 in
private theorem b1031 : ClosedState 218 (0x10000800012000040004000000000000000000000, 0x2000000000000000100025125fff504100000000000000000000000) := (k 6 7 0xabc153d15bb093d5256155c544e87320424e16bf0752766ac9b6c0c13a714de0a2049d648c928c4e86f49a2d5727)
set_option maxHeartbeats 0 in
private theorem b1032 : ClosedState 218 (0x10000800012000040000000000000000000000000, 0x2000000000000000100025125fff504104000000000000000000000) := (k 6 10 0x93c2c5b57f03454206069687ba6c1f527618a88a893c2e5a97040b054f14d90db606bf0c14093ac92661e494c2e4e24f157baae7a95)
set_option maxHeartbeats 0 in
private theorem b1033 : ClosedState 218 (0x10000000012000044000000000000000000000000, 0x2000000000000000100825125fff500000000000000000000000000) := (k 5 6 0x156af93c2c102d32da94aadfb17133558d313393aadfb11)
set_option maxHeartbeats 0 in
private theorem b1034 : ClosedState 218 (0x10000000012000040100000000000000000000000, 0x2000000000000000100825125fff504000000000000000000000000) := (k 6 10 0x117026526aabde8a9096115e69dae6b0b07593a7a2fd9f1116b7b8ba98d6b06795f45b5d864e19e85db64305)
set_option maxHeartbeats 0 in
private theorem b1035 : ClosedState 218 (0x10000000012000040000000000000000000000000, 0x2000000000000000100825125fff504100000000000000000000000) := (k 5 9 0x24f0b45c0ab4de4f0b45d119ea5445d059489bc459e1372657f0309b956fdb0c9e16ad)
set_option maxHeartbeats 0 in
private theorem b1036 : ClosedState 218 (0x40084012000240000000000000000000000000, 0x2000000000000010000001121fff500000000000000000000000000) := (k 6 9 0x51662953124f6d7371754889360ca43897360c54449450b72bd1333989825745f9acaf97f3148c2c48893388752be999966507f999c53613e7744933267552664f61612685444d74514699c54fab1)
set_option maxHeartbeats 0 in
private theorem b1037 : ClosedState 218 (0x84012000240000000000000000000000000, 0x2000000000000010040001121fff500000000000000000000000000) := (k 6 8 0x254a50cb2f53e2f4cb52852a055f0b065a94ca0cb60a94f2c513925671a8949174a8a924cf127115565ce562267492fe40d14a4d3d8315)
set_option maxHeartbeats 0 in
private theorem b1038 : ClosedState 218 (0x100080012000240000000000000000000000000, 0x2000000000000010000005121fff500000000000000000000000000) := (k 6 10 0x13a629215c84cdf42c64355a9a533d1558596b2d685d7e4e1974f2173706249944d3e162949962d5607452169b8a2db5374e84d1373f2a69b92b2fd5fa2c2d2b2d)
set_option maxHeartbeats 0 in
private theorem b1039 : ClosedState 218 (0x20080012000240000000000000000000000000, 0x2000000000000010100005121fff500000000000000000000000000) := (k 6 10 0x12960c545b86b22a81a8827e6f2d5883f82de92814993ac14acf457832ada2ae937d157557e91125415556cb2aa94957498ab142be3a0b4d165293315fa2fc498b6d469a88abe2ab9)
set_option maxHeartbeats 0 in
private theorem b1040 : ClosedState 218 (0x80012000240000000000000000000000000, 0x2000000000000010120005121fff500000000000000000000000000) := (k 5 6 0x197290cb28ab9216959ec842d729274558c14ea567b2d)
set_option maxHeartbeats 0 in
private theorem b1041 : ClosedState 218 (0xc4012000050000000000000000000000000, 0x2000000000000010000001121fff700000000000000000000000000) := (k 5 8 0x9c8c74cee2910b90a3969c6b29c8b7a4ac424d5e6467222c5ae7e99a6e92c1)
set_option maxHeartbeats 0 in
private theorem b1042 : ClosedState 218 (0xc0016000050000000000000000000000000, 0x2000000000000010000005121fff700000000000000000000000000) := (k 6 10 0x20457a6671149296999c52658dbcc4891ac4b21648956c91d24be24ea1a576d2575b0d640d24e249c889824522d2b4524e4b44bedb43389334b6b64b4a5c9e92c7)
set_option maxHeartbeats 0 in
private theorem b1043 : ClosedState 218 (0xc0012000050000000000000000000000000, 0x2000000000000010000005125fff700000000000000000000000000) := (k 5 7 0x15aab14655844d7d16b928a28b492928b4a84cd568b568a5a2c88abd732b)
set_option maxHeartbeats 0 in
private theorem b1044 : ClosedState 218 (0x82012000050000000000000000000000000, 0x2000000000000010000041121fff700000000000000000000000000) := (k 6 8 0xbd157453d456a8a54d37516ab03272fd113aa82f6bf31a2855d7d7347e7b210ad256623d4a2a6f318184acf431cfe57cc64f2d)
set_option maxHeartbeats 0 in
private theorem b1045 : ClosedState 218 (0x80012000050000000000000000000000000, 0x2000000000000010000043121fff700000000000000000000000000) := (k 6 9 0x26f0312b2d10d28b2b2d9033587ac9c3d6b7034d84dabca593655c9e7a1497ac9c3d5370399ac4989554ce7a21a48513557e95526f314b6071f)
set_option maxHeartbeats 0 in
private theorem b1046 : ClosedState 218 (0x80212000040800020000000000000000000, 0x2000000000000010000001121fff710000000000000000000000000) := (k 6 8 0x2558a85cc456e3f2d12d7a84ad550b98d14265ea3d426d6e92131a2d6d2d18298d552b291218f8275eb1f091d1662c5ad95b14a3593c989fe1737)
set_option maxHeartbeats 0 in
private theorem b1047 : ClosedState 218 (0x80212000040800000000000000000000000, 0x2000000000000010000001121fff710000020000000000000000000) := (k 6 9 0x4a56ef5037a94fe18c3149e9915217d8a9f5189ba8c9bb1d263d6966b27a4a5ea4b5379893726f2d14394a5a9bc7c5155b9bcc5270b)
set_option maxHeartbeats 0 in
private theorem b1048 : ClosedState 218 (0x80012000048800000000000000000000000, 0x2000000000000010000001321fff710000000000000000000000000) := (k 5 7 0x10d44454c98d544b67a24e274b85c8442d224b42448155d2deb15)
set_option maxHeartbeats 0 in
private theorem b1049 : ClosedState 218 (0x80012000040808000000000000000000000, 0x2000000000000010000001321fff718000000000000000000000000) := (k 6 8 0x4e4c18a8ab90d5498a2b2d25a10d8fa65363148aa4d573f10d21a55a8ea2435822a43d863ca33d89c2e434b)
set_option maxHeartbeats 0 in
private theorem b1050 : ClosedState 218 (0x80012000040800000000000000000000000, 0x2000000000000010000001321fff718008000000000000000000000) := (k 5 7 0x1fd82fd126c52a21272b3fc544458a127378f84cbd44b555adc7e4224c559271f0d65bbd62b3f)
set_option maxHeartbeats 0 in
private theorem b1051 : ClosedState 218 (0x40080012000040002000000000000000000000, 0x2000000000000010000001121fff710800000000000000000000000) := (k 6 8 0x2c42ca5956cf4489624cd2b3113a48d62f514b3d4e22727ab1c49ab522534639c50d2b563150b1a481c549a8a441c44749ac5ea0a5afc2e6327)
set_option maxHeartbeats 0 in
private theorem b1052 : ClosedState 218 (0x2080012000040002000000000000000000000, 0x2000000000000010040001121fff710800000000000000000000000) := (k 6 8 0x9b9ead29d071aaac49991f9f98e4fc889894e4e2552563d6223d499a6ce28157c54296939e93315f3d98899abdeb27)
set_option maxHeartbeats 0 in
private theorem b1053 : ClosedState 218 (0x80012000040002000000000000000000000, 0x2000000000000010042001121fff710800000000000000000000000) := (k 6 7 0x47c9e8c77a8f52a4ca0e2f5b4a74aaac408fb2ca417e7f1f498811026d1033d18e20445a679132c458afd)
set_option maxHeartbeats 0 in
private theorem b1054 : ClosedState 218 (0xc0012000040000000000000000000000000, 0x2000000000000010000001121fff710802000000000000000000000) := (k 5 7 0x272af15f1f059a449f955267492eac6ea1499f88157c468af5)
set_option maxHeartbeats 0 in
private theorem b1055 : ClosedState 218 (0x80012000040000000000000000000000000, 0x2000000000000010000041121fff710802000000000000000000000) := (k 6 10 0x18b3d27a312b6ac5eb2927a28e32e52b17acb45795d2fb519ea5a51d6b15e62b2c5ae7a2757bbf8307895d58b51a7d6e8b310a2a6e622633d4cca5ca5eb27)
set_option maxHeartbeats 0 in
private theorem b1056 : ClosedState 218 (0x240004012000240000000000000000000000000, 0x2000000000000010000081121fff500000000000000000000000000) := (k 6 9 0x1110e248e6289071989373de22a91754457a5ba44a7a164bc30aba358ec308a33e9252609514de45b94a5916e529c53ac114a3a8575969b222833289b3889ec4491875aad740c6653f9acfab1)
set_option maxHeartbeats 0 in
private theorem b1057 : ClosedState 218 (0x20000401a000240000000000000000000000000, 0x2000000000000010040081121fff500000000000000000000000000) := (k 6 10 0x5494f49ca4409822a6be2ae9e13ea794f09f3f4daa4be9611833d53ed227ca8cfeaa933085297aa905355ae5171d1775ae3a21e9f2b)
set_option maxHeartbeats 0 in
private theorem b1058 : ClosedState 218 (0x200004012000240000000000000000000000000, 0x2000000000000010040081129fff500000000000000000000000000) := (k 6 10 0x9bca42bcc525293a7cac079b3d2459ec27d918b4cf4312cb4ee8b552d2585814eeab67093608f54ed035b9787ab045887f609ac525823d549b0a069f15)
set_option maxHeartbeats 0 in
private theorem b1059 : ClosedState 218 (0x200000812000240000000000000000000000000, 0x2000000000000010000085121fff500000000000000000000000000) := (k 5 8 0x11148c7aa6a88a964f4a4cd6472701f6feaf2c73f9e82ad5e91df5697ac844853a2429555a532d)
set_option maxHeartbeats 0 in
private theorem b1060 : ClosedState 218 (0x200040012000240000000000000000000000000, 0x2000000000000010000085921fff500000000000000000000000000) := (k 6 9 0x31460a543251eb9030503494a89d0d640aad8a2c36552572611029e8a4d558a15f5f15957a7e6069f555c9f4444c132552274813255e584909829d5e8a7a4288aa4a495b97871a7a0556f5)
set_option maxHeartbeats 0 in
private theorem b1061 : ClosedState 218 (0x200000012000240000000000000000000000000, 0x20000000000000100000c5921fff500000000000000000000000000) := (k 6 8 0x126fda78af909371525595ef593cc432d374f8cb2e42ad2a24d72991f55f2b18a5142ad321537d3292746b16621073717f4ded6264a947b15eb11)
set_option maxHeartbeats 0 in
private theorem b1062 : ClosedState 218 (0x200004012000050000000200000000000000000, 0x2000000000000010000081121fff700000000000000000000000000) := (k 5 7 0x13123f5f0cf95c2c4aec288cd41733514b37183558fbf416f47b88830b742ee2955258315)
set_option maxHeartbeats 0 in
private theorem b1063 : ClosedState 218 (0x200000012000050000000200000000000000000, 0x2000000000000010000085121fff700000000000000000000000000) := (k 6 8 0x2c35f5ccd44de63211450f29bbd6621555ccae430b2624ad3d0754f5ef31af89ec7cb2875a2cc4a68cfb2bd66f11292555720934aaacaaae63e305eb15)
set_option maxHeartbeats 0 in
private theorem b1064 : ClosedState 218 (0x200000012000050000000004000000000000000, 0x2000000000000010000081121fff700000000200000000000000000) := (k 6 8 0x972dc278bd85abc4de2215ef5858af15f0b15efd86a4c2567a1c5375691140dea4ad3786a6c7ba5a90921858af24c57ac427b654d63ef78888f92d88bde1aab)
set_option maxHeartbeats 0 in
private theorem b1065 : ClosedState 218 (0x200000012000050000000000080000000000000, 0x2000000000000010000081121fff700000000204000000000000000) := (k 6 8 0x4eaa4b713a85abc456aa45503a58a9358b92be169318248886a744ea1b1f5e857d830d8aa6c4b95e1dcc7498852168aab50d4e82635f1534f96c44888ee0a9afc4453ce30da9c7deeab)
set_option maxHeartbeats 0 in
private theorem b1066 : ClosedState 218 (0x200000012000050000000000000000000000000, 0x2000000000000010000081121fff700000000204080000000000000) := (k 6 7 0x10745440e3e556428aae452537888a92bd2d819490814db04c78abd41c55642d35498524bb75136c18a8ab088cdd367f27e60a8dfb0d)
set_option maxHeartbeats 0 in
private theorem b1067 : ClosedState 218 (0x240000012000040002000000000000000000000, 0x2000000000000010000081121fff710000000000000000000000000) := (k 6 8 0x2623d5630742c9893131e468590b085ab523318882c8e3110914d87154d3c06fafa46233186bdc0d656a74a4a4d220e2569f56315)
set_option maxHeartbeats 0 in
private theorem b1068 : ClosedState 218 (0xa00010012000040002000000000000000000000, 0x2000000000000010040081121fff710000000000000000000000000) := (k 6 10 0x1eab1116a888b0b1a8a3c79b2a3a18a8b0f351a2c9c16545c7d26154459958afd13dab8c52a6be47462bf428927459884592b851625cd944588b379574fb163ef7)
set_option maxHeartbeats 0 in
private theorem b1069 : ClosedState 218 (0xa00000012000040002000000000000000000000, 0x2000000000000010040091121fff710000000000000000000000000) := (k 4 5 0x9f7acc47aca462a1657ed64a5fb0d)
set_option maxHeartbeats 0 in
private theorem b1070 : ClosedState 218 (0x200000012000040002000000000000000000000, 0x2000000000000010840081121fff710000000000000000000000000) := (k 6 10 0xac8c5b1cf4a78adcf5457bcc42c64ef51ee1ea628834ec9c2e4c24f53a43bdd3e4854f63c1d0d0cb9f8afa78af27c58c9d2bd3e7d7a831479b0a7c147613ecfe3f15)
set_option maxHeartbeats 0 in
private theorem b1071 : ClosedState 218 (0x202040012000040000000400000000000000000, 0x2000000000000010000081121fff710002000000000000000000000) := (k 4 6 0xc5065d84fab91615e84fcafb09f562f5)
set_option maxHeartbeats 0 in
private theorem b1072 : ClosedState 218 (0x202000012000040000000400000000000000000, 0x20000000000000100000c1121fff710002000000000000000000000) := (k 6 11 0x15ef5136f70d6275061f53627c2bc57a7e8a9b7bc1c1614eabefe4b535a791d8f8b17a857a4c17512a92f64dc2a7068f2befe3169e8f98428cd6658399452d4da666303)
set_option maxHeartbeats 0 in
private theorem b1073 : ClosedState 218 (0x202000012000040000000000000000000000000, 0x2000000000000010000081121fff710002000400000000000000000) := (k 5 7 0x32c18d7a9b15e3d50d548b922acb4f9f44182f5069f20f4b3599699)
set_option maxHeartbeats 0 in
private theorem b1074 : ClosedState 218 (0x200000012000040000000000000000000000000, 0x2000000000000010002081121fff710002000000000000000000000) := (k 5 8 0x4448895e58a762452b98c3425698a7a9d8393d4c617210c12c5ea2c4a4b061b15)
set_option maxHeartbeats 0 in
private theorem b1075 : ClosedState 218 (0x2000000040000012000240000010000000000000000000, 0x2000000000000010200081121fff500000000000000000000000000) := (k 3 4 0x4acf5310af4a616f5)
set_option maxHeartbeats 0 in
private theorem b1076 : ClosedState 218 (0x200000004000001a000040000010000000000000000000, 0x2000000000000010200081121fff700000000000000000000000000) := (k 5 7 0x1c60aad12288cf41967f2452e5f8c713638a45570d)
set_option maxHeartbeats 0 in
private theorem b1077 : ClosedState 218 (0x2000000040000012000040000010000000000000000000, 0x2000000000000010200081129fff700000000000000000000000000) := (k 6 8 0x1454a51f1239891f7ac144ea3e33c4e9ad0b4191f49afc48e0e31e162169704d4ec145291f42e0aad2566209358ca4107694c60b1f0974ec2deb27)
set_option maxHeartbeats 0 in
private theorem b1078 : ClosedState 218 (0x2000000008000412000040000010000000000000000000, 0x2000000000000010240081121fff500000000000000000000000000) := (k 6 9 0x2da89d444a545b0ae405922d4652546f247ec2c511fb090b9c8b0ac652f515e22c314ce1172949aae3e1b61610b37a248faaec55282be532315f0b2a651eea25293a8c7c9731)
set_option maxHeartbeats 0 in
private theorem b1079 : ClosedState 218 (0x2000000008000012000040000010000000000000000000, 0x2000000000000010240081521fff500000000000000000000000000) := (k 6 8 0x9aa7b1f272515ef1120e358519ac9b4687bd2c4993d57c4c7bc45572317211e6b17262c760e08b1268a51b162225c49abc4ba7e16d3)
set_option maxHeartbeats 0 in
private theorem b1080 : ClosedState 218 (0x200000000000041a000040000010000000000000000000, 0x2000000000000010248081121fff500000000000000000000000000) := (k 6 9 0x9ac8c316771d0a2afcaf28a9f95e46163498ecac546920ff611577eae6522a3613166b1f2a24fd0b948b0cd49d9572466b518f832ec34513523ce6570d)
set_option maxHeartbeats 0 in
private theorem b1081 : ClosedState 218 (0x200000000000001a000040000010000000000000000000, 0x2000000000000010248081521fff500000000000000000000000000) := (k 6 10 0x18b3518afd2e21637ec463f0d08e27ebf1314a6289b44ec62269347696bf18a9481c503b4c7656d3045a48bf41e225140f246d14e29bd263a40cc511b499a93f47cb193b07157132c69bc467b23)
set_option maxHeartbeats 0 in
private theorem b1082 : ClosedState 218 (0x2000000000000612000040000010000000000000000000, 0x2000000000000010248081129fff500000000000000000000000000) := (k 6 7 0x94c8c13b2998c7417f49958bf2c29d0bfb1ae66a2fc9d2aeb99893f147991ea914ac5f89d42cf55bd5e531f)
set_option maxHeartbeats 0 in
private theorem b1083 : ClosedState 218 (0x2000000000000212000040000010000000000000000000, 0x2000000000000010248081529fff500000000000000000000000000) := (k 6 9 0x88d7cb74a435b144a65665c7c918a8a3aaacae3e23a3164648e3e6b42d064744ad8a1579acae3f2312b146b98fd5526bf035c1e464a44fe5683b163ad3)
set_option maxHeartbeats 0 in
private theorem b1084 : ClosedState 218 (0x2000000000000012000040000010000000000000000000, 0x2000000000000010248081329fff500000000000000000000000000) := (k 6 9 0x4de631326286882cfc9fa22d36282fcaf94b4e172b2ae0ab88cfe6e4c49aa635729226e17f634de529398cfe0b1f)
set_option maxHeartbeats 0 in
private theorem b1085 : ClosedState 218 (0x800000000012000240000010000000000000000000, 0x2000000002000010200081121fff500000000000000000000000000) := (k 6 8 0x40c40d8a94c1441dee4a4416faf75c87ecac4993e3f663031970762c744a8935c9317e883d5c5c93e910b982d164f0b)
set_option maxHeartbeats 0 in
private theorem b1086 : ClosedState 218 (0x80000000041a000040000010000000000000000000, 0x2000000002000010200081121fff700000000000000000000000000) := (k 6 11 0x13941d31065acaad98ca495894a6f57988b9314b0cac077a8ab4c53da5731bec746585fca4aba49356296115b2925b53989315cc7c5255e4d885abc26a6cde4192b42d7e0e361217310918fd45570d)
set_option maxHeartbeats 0 in
private theorem b1087 : ClosedState 218 (0x800000000412000040000010000000000000000000, 0x2000000002000010200081129fff700000000000000000000000000) := (k 6 8 0x256c542c4a449ae55f1f09aa62c5918ada745fae63f032164b6da4a4499563dc2e6e5b455d8b3110b3f88b5b956f54192928b614c57327)
set_option maxHeartbeats 0 in
private theorem b1088 : ClosedState 218 (0x800000000012000040000010000000000000000000, 0x2000000002000010200081521fff700000000000000000000000000) := (k 6 9 0x131a29ea2be159ea3e1f58b0324688a161270d4448889131e1b2d7baac0b94b53795c3495c2dee17b1d25b1f42c8f8d685a4c4dd8a13caf40a6e06bf)
set_option maxHeartbeats 0 in
private theorem b1089 : ClosedState 218 (0x416000040000010000000000000000000, 0x2000000002000810200081121fff500000000000000000000000000) := (k 5 7 0x8192f213149aa6f0b051aaf6181a5a2ac55ac426a76431f)
set_option maxHeartbeats 0 in
private theorem b1090 : ClosedState 218 (0x412000040000010000000000000000000, 0x2000000002000810200081125fff500000000000000000000000000) := (k 6 10 0x475ef070f79489390aaa24ea327721b0a0e3dc3f526a34ecab5fc7c8e8b993a264a49a8c1948b0cd481ca44757091bde9254493d866a49cb0c0e524f8fb149d8c59790b9484f55e3f0d)
set_option maxHeartbeats 0 in
private theorem b1091 : ClosedState 218 (0x40000012000040000010000000000000000000, 0x2000000002000810200081521fff500000000000000000000000000) := (k 6 9 0x63c1cf62630b1226393b074b818ea598c2c6393a7bc1d56ad09d8383c89155c9e16f517e638ab4289dc449dcc54b0d)
set_option maxHeartbeats 0 in
private theorem b1092 : ClosedState 218 (0x12000040000010400000000000000000, 0x2000000002000810240081521fff500000000000000000000000000) := (k 6 7 0x33e0e7e8d3163238193d1119e9113ad15eeb912383923898d310b239391f23ad32623e8a35fc8e06c5)
set_option maxHeartbeats 0 in
private theorem b1093 : ClosedState 218 (0x12000040000010000000000000000000, 0x2000000002000810240081521fff500000000400000000000000000) := (k 6 10 0x1273790aac31606d322644e1abe898c2e4e7e927222578d6498c57baae460eaad126c5222a28ad5291f62bdc7a8abb14f54182dd02c524537035f83f6161fe0ec510b93bd5a679)
set_option maxHeartbeats 0 in
private theorem b1094 : ClosedState 218 (0x800000000412000040100000200000000000000000, 0x2000000000000010200081121fff500000010000000000000000000) := (k 6 10 0x16c93204a2856a0442987033123e910918fc0c2b4112831beae9f8fbf4306da55d1d17b0747ec247c49a3e9198c9c6089abf6c24a455d243083096c4fbf503610b669b065715)
set_option maxHeartbeats 0 in
private theorem b1095 : ClosedState 218 (0x800000000412000040000001200000000000000000, 0x2000000000000010200081121fff500100010000000000000000000) := (k 5 7 0x1ea86a0c27c83938a6c9e6286cdc156f78fa2b49)
set_option maxHeartbeats 0 in
private theorem b1096 : ClosedState 218 (0x800000000412000041000000200000000000000000, 0x2000000000000010200081121fff500100011000000000000000000) := (k 4 7 0x8aa3f6116d4187eca5964766ec513a8fbd50d)
set_option maxHeartbeats 0 in
private theorem b1097 : ClosedState 218 (0x800000000412000040000000210000000000000000, 0x2000000000000010200081121fff501100011000000000000000000) := (k 6 8 0xf524e1c55620c24d1a7157b14456d293ab42764e868af2ac93ce4fd6292756d4433dee2a71f7e9514de4f31)
set_option maxHeartbeats 0 in
private theorem b1098 : ClosedState 218 (0x800000000412000040000000200000000000000000, 0x2000000000000010200081121fff501100011010000000000000000) := (k 6 8 0x151569c48fcc4568cf49c4355e5b986a23dd1f0e2cf49c528e23dd0b9c8cf49ea2291275b91f5e9866289)
set_option maxHeartbeats 0 in
private theorem b1099 : ClosedState 218 (0x800000000012000050000000200000000000000000, 0x2000000000000010200081521fff500000010000000000000000000) := (k 6 9 0x26f351ea4de8b310952e5377bc342e64e0f59bc9e160ea49e5b317bc447b911938b981886bf503aaa5b1f15662c7e95b555c949038ab6a288ae6560e29314b93a5f4514b93b1dea5c4a4b061b15)
set_option maxHeartbeats 0 in
private theorem b1100 : ClosedState 218 (0x800000000012000040000000200000000000000000, 0x2000000000000010200081521fff510000010000000000000000000) := (k 6 9 0x12b0f25cd4d37c2c23c4c529979be1af713112a932d8f748cb431455bde0e4a52d12f4ad56f786827dfb290de262834fc9e164bc28b275b956f5038a3c7f5b8fd09d5b9c43fb068e156b940cae2ad3)
set_option maxHeartbeats 0 in
private theorem b1101 : ClosedState 218 (0x800412000040000000200000000000000000, 0x2000000000000810200081121fff500000010000000000000000000) := (k 6 9 0x5444e89d938c12465a4de42f50578e32727494a96c22c32909d9aa5303252a6c9d82c5182908ca30471102184c19489d90996c22c3274860eb9)
set_option maxHeartbeats 0 in
private theorem b1102 : ClosedState 218 (0x800012000040000000200000000000000000, 0x2000000000000810200081521fff500000010000000000000000000) := (k 6 8 0x1733d2b429b3193dad0d04f9f6e70b2424349155cb45589bab49bbd64e26ab988896dac4e9319bc2e064fc88bde1ac9)
set_option maxHeartbeats 0 in
private theorem b1103 : ClosedState 218 (0x800000012000040000000200000000000000000, 0x2000000000000810200881121fff500000010000000000000000000) := (k 5 8 0x16f4b40d1d2062bead0b76789f3cbd64f0b024d8afd12696c2e530d18a93840bdcbd24d5713)
set_option maxHeartbeats 0 in
private theorem b1104 : ClosedState 218 (0x412000040000000200000000000000000, 0x2000000000000810a00881121fff500000010000000000000000000) := (k 5 8 0x49c103617b8cf90ae43164f1314390bd44ed2f4a5ef0d)
set_option maxHeartbeats 0 in
private theorem b1105 : ClosedState 218 (0x12000040000000200000000000000000, 0x2000000000000810a00881521fff500000010000000000000000000) := (k 6 9 0x20f21242c11ee3884c64f0b48aac8591142e621277ac2cf707ac9d56c5838296532f86b4c1072785815b277bc4497838db57f93c2e6251e1ac9)
set_option maxHeartbeats 0 in
private theorem b1106 : ClosedState 218 (0x20040012000240000000000000000000000000, 0x2000000000000010200081121fff500000010200000000000000000) := (k 5 7 0x11eb921abd9fc2c28d91840ec2b9aaa0b4513efd)
set_option maxHeartbeats 0 in
private theorem b1107 : ClosedState 218 (0x20040012000040000000000000000000000000, 0x2000000000000010200081121fff700000010200000000000000000) := (k 6 10 0xa5d1440d5ca2945b0c0cb098a12257ae51b05149161093b0cbc7e47c15ee24c11d028296c82d155eab2c2a2972292b326c5ca4c5caf44997740aadee42d5105dec281a2aad5ebf)
set_option maxHeartbeats 0 in
private theorem b1108 : ClosedState 218 (0x40012000040000000000000000000000000, 0x2000000000000010220081121fff500000010200000000000000000) := (k 6 9 0x31ca8c9c55c93d16c255c8c52d5b63a06bf049a8f2f2c323a2b4c828abc8c7e923055c81233582a5af720ab18b6af55c7c10260d5460cb57e2e640cbca2c8da70d)
set_option maxHeartbeats 0 in
private theorem b1109 : ClosedState 218 (0x40000012000040000000000000000000000000, 0x20000000000000102000c1121fff500000010200000000000000000) := (k 5 7 0x94bd428b4758c1c55a0a81c7ca2c449c95a58895aaea22ae223dda70d)
set_option maxHeartbeats 0 in
private theorem b1110 : ClosedState 218 (0x8000012000040000000000000000000000000, 0x20000000000000102400c1121fff500000010200000000000000000) := (k 6 8 0x24707135649a70b15a515727aa6e91c44a28af23ec52bab9308c53d6a22e51f0c74195aa2bd6521229bbd67305)
set_option maxHeartbeats 0 in
private theorem b1111 : ClosedState 218 (0x1a000040000000000000000000000000, 0x20000000000000102480c1121fff500000010200000000000000000) := (k 6 10 0x2fc9c8abc2f022b6a30586ca42ae6e28ab98289ab245eaae4e593371513057e6993964d545867228a572bf030586cac2ae1a2ccab09586d55921632915155cd60b1f)
set_option maxHeartbeats 0 in
private theorem b1112 : ClosedState 218 (0x12000040000000000000000000000000, 0x20000000000000102480c1129fff500000010200000000000000000) := (k 6 8 0x57b4e172b05ca1b55648b9135abaa32982c7c544fd9b84453ec5918173555f89d1729f828a8ac2b964cd63f03)
set_option maxHeartbeats 0 in
private theorem b1113 : ClosedState 218 (0x110000044042000050000000100000000000000000, 0x2000000000000000000001111fff400000000000000000000000000) := (k 5 7 0x163624bfadf1b09de06c6b2ca44fe27211025f95b58e2e28c9345cd22fcc689b26c5caf33)
set_option maxHeartbeats 0 in
private theorem b1114 : ClosedState 218 (0x10000044042000050000000100000000000000000, 0x2000000000000100000001111fff400000000000000000000000000) := (k 6 8 0x12e1a6be57cbc8b91724eab331f64b83acf5468314628cad30838ab42cd264babcde2f45190d5917a5799c57c5d6b5b15e5f8aacfc45cbd2713)
set_option maxHeartbeats 0 in
private theorem b1115 : ClosedState 218 (0x10000044042000050000000000100000000000000, 0x2000000000000000000001111fff400000000100000000000000000) := (k 6 9 0x22c62af136551363d502b50bd558a78fd66910573f9496783acd4ab8a72fb992f1254db3c0ea931face9ea924a1333f926650379a52655b28499566a1164999e4bcccadcbceaad)
set_option maxHeartbeats 0 in
private theorem b1116 : ClosedState 218 (0x10000044042000050000000000000000000000000, 0x2000000000000000000001111fff400000000100100000000000000) := (k 6 9 0x8115bbc933a4a442056a489042b77d1476548840c5291bc89b102a90be56d6691209941feca4d5021264103d9fc93309172fd2422d5249c4ceaad)
set_option maxHeartbeats 0 in
private theorem b1117 : ClosedState 218 (0x10004040042000050000002000000000000000000, 0x2000000000000000000005111fff400000000000000000000000000) := (k 5 6 0x828d244ad29245d03a2857a358e712522358ea1)
set_option maxHeartbeats 0 in
private theorem b1118 : ClosedState 218 (0x10004040042000050000000000000000000000000, 0x2000000000000000000005111fff400000002000000000000000000) := (k 6 9 0x4da445fd66208bd106928115240ab49da2e81897638c8cedfe710ca90859a051a5ea842f52240d494095a1671b04daf5533f14f8d8a37fc0ce2cf)
set_option maxHeartbeats 0 in
private theorem b1119 : ClosedState 218 (0x10000040046000050000000000000000000000000, 0x2000000000000000004005111fff400000000000000000000000000) := (k 6 9 0x1c4911274ce2e53d0341899c5eb68118e4fd0618f2fadaf4147037f830b1e4e11748e044695a2cd236502eacc892b50222eb348dd65349)
set_option maxHeartbeats 0 in
private theorem b1120 : ClosedState 218 (0x10000040042000050000000000000000000000000, 0x2000000000000000004005115fff400000000000000000000000000) := (k 6 8 0x1d552710c7adcf46385ec6d4349057b1e6a90824d165fd544993546cf5422e7351522bd6590d548dd255b13)
set_option maxHeartbeats 0 in
private theorem b1121 : ClosedState 218 (0x100002040420000d0000000000000000000000000, 0x2000000000000000000041111fff400000000000000000000000000) := (k 5 8 0x20447aa45980d4eaa94d9c4342750eb65549f44f50259ab426a56eae815789b137bb94d7a89)
set_option maxHeartbeats 0 in
private theorem b1122 : ClosedState 218 (0x100000040420000d0000000000000000000000000, 0x2000000000000000000241111fff400000000000000000000000000) := (k 6 11 0x10b0af1ccfc5687315e458c5122bc128aa4084cabc8b18a2440d0244996aa4f4ac8ce895ac845188157856cfcbea05eb292064a49aaca870e67f25)
set_option maxHeartbeats 0 in
private theorem b1123 : ClosedState 218 (0x100000000420000d0000000000000000000000000, 0x2000000000000000000045111fff400000000000000000000000000) := (k 5 8 0xb2a4cb389ab494847af622f50b32f62649c93c0e165442ce925ee842a6067d2b63725)
set_option maxHeartbeats 0 in
private theorem b1124 : ClosedState 218 (0x20010000002042000050000000100000000000000000, 0x2000000000000000000041111fff480000000000000000000000000) := (k 6 8 0x44c44d619aab49088131c63d95579acf463a52f515e2bd8e24c975994b9e92f20c5ba6463abeaf0d)
set_option maxHeartbeats 0 in
private theorem b1125 : ClosedState 218 (0x20010000002042000050000000000000000000000000, 0x2000000000000000000041111fff480000000100000000000000000) := (k 6 9 0x126a94f50d15e40bd418ebfa392b486be4349397a5c6383e8df2f4b8972a2c7499ee3dd4b40cfe40c46d3646c814b9d429f033790d3ea4d5eb3)
set_option maxHeartbeats 0 in
private theorem b1126 : ClosedState 218 (0x10000002042000050000000000000000000000000, 0x2000000000020000000041111fff480000000000000000000000000) := (k 6 9 0x8986d145e92b86bd44094286857af5ea2841d4b544c34868bd9bbd41c4a149c952e18f35284a296a2a4b53889b25d130d106f50e231d422c26511a71116a149c956769)
set_option maxHeartbeats 0 in
private theorem b1127 : ClosedState 218 (0x10000000042000050000000000000000000000000, 0x2000000000000000000043111fff480000000000000000000000000) := (k 6 10 0x1492054f225ea5264b170f608ab2cfe4a2caad2042ce7e917ac34524428859aa862612e59cac60815d528b59994156771565acfd2e2a48892691598a9609f4598b5204c157a261af7)
set_option maxHeartbeats 0 in
private theorem b1128 : ClosedState 218 (0x1000062000050000000100000000000000000, 0x2000000000000010000001111fff400000000000000000000000000) := (k 6 8 0x13625f0d57af42e63686a2ca4a1a2e549938b7a1b3f29286d94d218f273dc5415e4cd55725661b0b)
set_option maxHeartbeats 0 in
private theorem b1129 : ClosedState 218 (0x1080042000050000000100000000000000000, 0x2000000000000010000001131fff400000000000000000000000000) := (k 4 6 0xaf2a63fcaaae516135362e6171f)
set_option maxHeartbeats 0 in
private theorem b1130 : ClosedState 218 (0x201000042000050000000100000000000000000, 0x2000000000000010000081131fff400000000000000000000000000) := (k 6 8 0x34d95731542c5b5155c88d95c22e37534beaa9bc7c554526ab2f2ab0bbe860d2c34cdca485e9ccea32d56cb0d)
set_option maxHeartbeats 0 in
private theorem b1131 : ClosedState 218 (0x1000042000050000000100000000000000000, 0x2000000000000010200081131fff400000000000000000000000000) := (k 5 7 0x18e4d11663c4c67a1623caf42e561a44baab0b8fae43d939859474551f2770bac90b5f6530d)
set_option maxHeartbeats 0 in
private theorem b1132 : ClosedState 218 (0x10000420000d0100000000000000000000000, 0x2000000000000010000001111fff400000000100000000000000000) := (k 5 7 0x24c9712f4992e812445a8214ef258197a10a36cf51699)
set_option maxHeartbeats 0 in
private theorem b1133 : ClosedState 218 (0x10000420000d0000000000000000000000000, 0x2000000000000010000001111fff400100000100000000000000000) := (k 6 9 0x1dcbf2673d1373723657bec23c9b5489313d41a2d3708b2cac2fb52994498aa9d61a08151967875a93726f0d998990ff59a149aa0a8192857a0449aa5f6ad)
set_option maxHeartbeats 0 in
private theorem b1134 : ClosedState 218 (0x1002042000050000002000000000000000000, 0x2000000000000010000001111fff480000000100000000000000000) := (k 6 7 0x252ad226c8c34528fa49473125a3c355b6111669a521332563a845456992857d162055f255989104557a062ab9)
set_option maxHeartbeats 0 in
private theorem b1135 : ClosedState 218 (0x1000042000050000002000000000000000000, 0x2000000000000010000003111fff480000000100000000000000000) := (k 6 10 0x595054cc4cecb0d2664164a494869722e5554de6621aa592d94d24942e51699a4b0d45e5f1f0434d28ba4b49568691f692d949996592cbd420d23d99432a441569a3d92597a057315)
set_option maxHeartbeats 0 in
private theorem b1136 : ClosedState 218 (0x1000042000050000000000000000000000000, 0x2000000000000010000001111fff480000002100000000000000000) := (k 6 8 0x1333eceaad24aa11422930db29a44ae1a435f615f9dbfe4a7b13d17eb62bd173ee262772f15baea67478691f18f3d04dadab44f53bae93b56e8f0d04baccafa2d8e22b4786c94ff0b)
set_option maxHeartbeats 0 in
private theorem b1137 : ClosedState 218 (0x16042000050000000000000000000000000, 0x2000000000000010001001111fff400000000000000000000000000) := (k 5 8 0x3ec15d57d5e7a9c93995d7c2d3579a859d3d332eabcd5e7a3d67246e8b37)
set_option maxHeartbeats 0 in
private theorem b1138 : ClosedState 218 (0x14042000050000000000000000000000000, 0x2000000000000010001003111fff400000000000000000000000000) := (k 6 9 0x1ec45966267379f899d94d31f04b9ac59a2c570ee459a6be11ba7a676526a94d4e6ef72364dd293d85991737045cce6f1f4a6cacf)
set_option maxHeartbeats 0 in
private theorem b1139 : ClosedState 218 (0x10046000050000000000000000000000000, 0x2000000000000010001005111fff400000000000000000000000000) := (k 6 9 0x9d8b595d7c95bec26f294f6561f7699a825e57374a49bb1cff0b08f2acc7af82f667157d863953292570b9ba4ccf)
set_option maxHeartbeats 0 in
private theorem b1140 : ClosedState 218 (0x10042000050100000000000000000000000, 0x2000000000000010001005115fff400000000000000000000000000) := (k 5 9 0x59c7c2f52e23ea7a2d175985ea2d170578bf5f45cacfb8aa4c59a06cf)
set_option maxHeartbeats 0 in
private theorem b1141 : ClosedState 218 (0x10042000050004000000000000000000000, 0x2000000000000010001005115fff400100000000000000000000000) := (k 6 9 0x819b41533fb298454aba7526e54d0ba891b23f3fb288fcfc54d6ceb3526f2905b6565f16713af91718e294db8509f95d6663cd66f3d16b7b8a7d9463acb1595819f375484596b655995e3f49)
set_option maxHeartbeats 0 in
private theorem b1142 : ClosedState 218 (0x10042000050000000000000000000000000, 0x2000000000000010001005115fff400104000000000000000000000) := (k 5 6 0x14f2532b3ec166618fbdc2a965349293d91a93137598c726eb33f82cd4a6d0c752cd5273d)
set_option maxHeartbeats 0 in
private theorem b1143 : ClosedState 218 (0x810000042000050000000000000000000000000, 0x2000000000000010001011111fff400000000000000000000000000) := (k 6 10 0xa13eaa73f09badc0c7a8814d8f5285163d4a89a6a5cbd27170b949899d853d5091740e3e5a41668149943611428fa07519286392f5b33deb0b16a5290334eb621693295830d)
set_option maxHeartbeats 0 in
private theorem b1144 : ClosedState 218 (0x200014000042000050000000000000000000000000, 0x2000000000000010801011111fff400000000000000000000000000) := (k 5 5 0x16542c8ba4c85d84a494f859036794942ca4c5d2751)
set_option maxHeartbeats 0 in
private theorem b1145 : ClosedState 218 (0x200010000042000050000000000000000000000000, 0x2000000000000010805011111fff400000000000000000000000000) := (k 6 10 0x2e48b8b8acb4f8ad2424e8dcfe9e29f1542efe16b1542c2461624cb72fc5eb645c13522596a315a4bd416a7f598652b62ab09153dc53d2fada2a931ea5c8d3ade056148849d6c8ad25830d)
set_option maxHeartbeats 0 in
private theorem b1146 : ClosedState 218 (0x10000042000050000000000000000000000000, 0x2000000000000210801011111fff400000000000000000000000000) := (k 6 9 0x2e525216112b98f9ea2864b0316a60c3442d615c85ac56922a749040943615c891116a1a4ace3e081d6e169323e4893f81b3e4b05)
set_option maxHeartbeats 0 in
private theorem b1147 : ClosedState 218 (0x42000050000100100000000000000000, 0x2000000000000010011011111fff400000000000000000000000000) := (k 5 7 0x89a4c1f71542d8eaf083459135262eb30ff8a905196aa455eabd)
set_option maxHeartbeats 0 in
private theorem b1148 : ClosedState 218 (0x42000050000100000000000000000000, 0x2000000000000010011011111fff400000000100000000000000000) := (k 6 9 0xb39b892acd8f0b12b2cb2563c5427a4dea3178f845b1c5583fc958ea518e7b845eef514f516b3859170df6f08b28d0222d6622d7ab922e42d6592b1e2a93)
set_option maxHeartbeats 0 in
private theorem b1149 : ClosedState 218 (0x42000050000001000000000000000000, 0x2000000000000010011011111fff400000100000000000000000000) := (k 6 9 0x14b42d174340b392d44e233d513d50d3e8e44dc59c2d2621a997b80fb9fc96277167934b88a33ec9d8933dce3718689fd7cb8d2dea22cf70bd49d4573150b9598f55e9152d4a55861a89)
set_option maxHeartbeats 0 in
private theorem b1150 : ClosedState 218 (0x42000050000000010000000000000000, 0x2000000000000010011011111fff400000101000000000000000000) := (k 6 10 0x3d5492be33e92b912b525ea22cb521697bd44ad0bafc94e315216ac90b49c85c7d136114d5a9350895ac4c4d4b544c5c5a8beadb2b8b9f7155c895c55ea216711178a9152ce16931465eb3e4b51)
set_option maxHeartbeats 0 in
private theorem b1151 : ClosedState 218 (0x42000050000000000000000000000000, 0x2000000000000010011011111fff400000101010000000000000000) := (k 6 10 0x25d1347c8fc3419eb5898898b84ba342a92e1b546898a84ad8f157a825d8f0b1178a85fa6e7ab1c59a2abd85a4c5eb3e4b51)
set_option maxHeartbeats 0 in
private theorem b1152 : ClosedState 218 (0x80000100620000c0000000000000000000000000, 0x2000000000000000000001111fff410000000000000000000000000) := (k 6 9 0x50692a90af8990d2644548aa9a0cc441972141869a42e577399ed2e594264a9b2d066622c1eeb2bba5e6f2106915ef62c29e9a52e1321d44f54d053615e5aa6457ae4f71b)
set_option maxHeartbeats 0 in
private theorem b1153 : ClosedState 218 (0x100620000c0000000000000000000000000, 0x2000000000000008000001111fff410000000000000000000000000) := (k 6 7 0x4349aa3a141408694752e8b90ccc2bcee52453d52631dd365253521b4f032d5d6e264a94dcdd171b)
set_option maxHeartbeats 0 in
private theorem b1154 : ClosedState 218 (0x10062000044000000000000000000000000, 0x2000000000000000000001111fff490000000000000000000000000) := (k 6 9 0x2acbe2aeb73f0c79bc74a0a2a236c16882fd32c12961b3308a98333a784ce6ec1b78a511bb6a540f747b691ba7d257e22b6d53d5e0a5a4a834f0bf4cdde7f2b)
set_option maxHeartbeats 0 in
private theorem b1155 : ClosedState 218 (0x10062000040000000000000000000000000, 0x2000000000000000000001111fff494000000000000000000000000) := (k 6 10 0xc72dca7852516a99aa42172bd11aa99f8ab133a7852561bbaf67eb99593f8ba4c2fe560b4caede7f9b85b9fc86881434ea151455732b49abe9f0b)
set_option maxHeartbeats 0 in
private theorem b1156 : ClosedState 218 (0x100000100420000c0000010000000000000000000, 0x2000000000000000000001131fff410000000000000000000000000) := (k 4 5 0x13d3d45e67a2b6370d21a13e7b13e4aa8e36bf)
set_option maxHeartbeats 0 in
private theorem b1157 : ClosedState 218 (0x10000010042000044000010000000000000000000, 0x2000000000000000000001131fff490000000000000000000000000) := (k 6 8 0xadc345a97e55cac6991d0e73f558ada573f46d7e41422ebe1ce7eab27e7b90d8dafcbf311a24a851b460a6989889ea8c770d266266a395bfd7ec1)
set_option maxHeartbeats 0 in
private theorem b1158 : ClosedState 218 (0x10000010042000040000010000000000000000000, 0x2000000000000000000001131fff494000000000000000000000000) := (k 6 7 0xf50d346e8f5b10d5f942c1127bca7a4f52657caf26656d4f8dafceb3117e9e9a22bcc1868af0ea9eafe62f7)
set_option maxHeartbeats 0 in
private theorem b1159 : ClosedState 218 (0x10000010042000040001000000000000000000000, 0x2000000000000000000001131fff410000010000000000000000000) := (k 6 10 0xd2c50b3859155e830536f708360b153e1bc0b2d261a758d9f59ebf25626e2b636cf4ae920c58db3e1ab51317b88690d7b9d52e050ca26f3aa548dd2445cfe2aab)
set_option maxHeartbeats 0 in
private theorem b1160 : ClosedState 218 (0x10000010042000040000000001000000000000000, 0x2000000000000000000001131fff410001010000000000000000000) := (k 6 10 0x2f33109598d641f4ad0453aa557f492925e827ab585a2a812168aaf4fe2ac3d62abd49a844dd0d26a7a1353d4993124f693a82d64e98a7deed1)
set_option maxHeartbeats 0 in
private theorem b1161 : ClosedState 218 (0x10000010042000040000000000000000000000000, 0x2000000000000000000001131fff410001010001000000000000000) := (k 5 8 0x56a7c2b53ebfa490d18b49688f513f305ee95d245258a8aaad4269)
set_option maxHeartbeats 0 in
private theorem b1162 : ClosedState 218 (0x10442000140000000000000000000000000, 0x2000000000000010000001131fff410000000000000000000000000) := (k 6 8 0xc23aa7c2acb9939611a695d267f651539884ad573f0b4cad313da6692c504da64ac97225cb3a4a7e3ef7)
set_option maxHeartbeats 0 in
private theorem b1163 : ClosedState 218 (0x10442000040000010000000000000000000, 0x2000000000000010000001131fff510000000000000000000000000) := (k 5 8 0x16d47c5ea62f705d69f314084ee56a7a627b0bbcad8e3da9692c5)
set_option maxHeartbeats 0 in
private theorem b1164 : ClosedState 218 (0x10442000040000000000000000000000000, 0x2000000000000010000001131fff510000010000000000000000000) := (k 6 10 0x47cf712931b1f4999eb912633c2d8cab34ad7201a5269f9491f3dcc50d293a4a8424d6b18a8adee4e4dd153165605b95a7cbd8fae5174f027e9f2ba49ee2058a08acad3ec509f8fb3d72b5)
set_option maxHeartbeats 0 in
private theorem b1165 : ClosedState 218 (0x800010042000044040000000000000000000000, 0x2000000000000010000001531fff410000000000000000000000000) := (k 6 9 0x3441fd0b40869689729f15b348955c88d8a790e576f3dd3e10dacc6cb2929c38b7a7d0d256f32b4ccfc4588587b4fa661acf)
set_option maxHeartbeats 0 in
private theorem b1166 : ClosedState 218 (0x800010042000044000110000000000000000000, 0x2000000000000010000001531fff410040000000000000000000000) := (k 5 7 0x5db6b440f55a346627b102256ab45a944f846e929f2c9492925d688a49652ac1)
set_option maxHeartbeats 0 in
private theorem b1167 : ClosedState 218 (0x800010042000044000100000000000000000000, 0x2000000000000010000001531fff410040010000000000000000000) := (k 6 9 0x3442a5a208bb29a67e6d2369f9a27b07b9c898952d13288b368a4916344f73f1160ba24d25a2c1348369a33f4c5029f0618b8559a516a5)
set_option maxHeartbeats 0 in
private theorem b1168 : ClosedState 218 (0x800010042000044000000000000000000000000, 0x2000000000000010000001531fff410040100000000000000000000) := (k 6 9 0x4c8d1b49445694a65256b5898a65a219ea928a1665246e62992564fed65153168da4a219e52aa4cabf06d9f854b46620a58baa4d132834a9447e7e2a49998b46d2ab)
set_option maxHeartbeats 0 in
private theorem b1169 : ClosedState 218 (0x8000100420000c0000000000000000000000000, 0x2000000000000010000001531fff414000000000000000000000000) := (k 6 9 0x51c6ed69921611d4dc6e7e039dad371b4fccc4d67a569ea42c146514a95a9f86856d250d5489ea2c1ed3e59c4c42856ca49acf50234c3572b5)
set_option maxHeartbeats 0 in
private theorem b1170 : ClosedState 218 (0x80001004a000140000000000000000000000000, 0x2000000000000010000001531fff494000000000000000000000000) := (k 5 8 0x17908b2149550842d95263aa64bc8b59388b09560a6e3e1d6369f)
set_option maxHeartbeats 0 in
private theorem b1171 : ClosedState 218 (0x80001004a000040000000000000000000000000, 0x2000000000000010000001531fff594000000000000000000000000) := (k 6 8 0x4fe931f17f0d1434f04ad257a5944e552650ad559854fd315f9e61b330b4a7e9715a5face922e49acf44fd525e84fe1c4fdad67498f99b2f35346c2d69f9fca61ab5)
set_option maxHeartbeats 0 in
private theorem b1172 : ClosedState 218 (0x800012042000040000000008000000000000000, 0x2000000000000010000001539fff494000000000000000000000000) := (k 6 9 0x9ba98a51829395ccc4c8ad27da2d309ea9468d9499bd6a6254a5182f595868d5d519aa843453e4b90d528409a2792a566b5)
set_option maxHeartbeats 0 in
private theorem b1173 : ClosedState 218 (0x800012042000040000000000000000000000000, 0x2000000000000010000001539fff494000000008000000000000000) := (k 6 9 0x4a4d34cc93cd44ccd34f9335fcac27d425fc0c17f332d55213156863afd2a791ea8d2d5320b516a9f12aabac9e42ae629924e608c1b2aa5a275)
set_option maxHeartbeats 0 in
private theorem b1174 : ClosedState 218 (0x810010042000040000000000000000000000000, 0x2000000000000010000003539fff494000000000000000000000000) := (k 6 8 0x95cfc5498e2bd9495863a7f2b50d3c27c8696d95a56ea2fdea2950d12ef5b2ccc9995b9f80d30d9fd95562b4b9698d31a6296672b3d54317)
set_option maxHeartbeats 0 in
private theorem b1175 : ClosedState 218 (0x800010042000040000000000000000000000000, 0x2000000000000010010003539fff494000000000000000000000000) := (k 6 9 0x2a6ca8ecfc908a11830d4853e5957756d9b05fde57a54dae7f331365989adacd316698aad1627c69a6cb2ad6cdaae7ed11562c76b2ad1614aa12ae66284c132da717)
set_option maxHeartbeats 0 in
private theorem b1176 : ClosedState 218 (0x1000000000010042000040000000000000000000000000, 0x2000000000000010800001531fff410000000000000000000000000) := (k 6 9 0x10b45c7b929499492f4a55a849c7e2ea116a4995a62a5642cc55766227c85af5ea992164fd8a1392f8691335342c9b5b0754c93b4f8754989962d263ed1)
set_option maxHeartbeats 0 in
private theorem b1177 : ClosedState 218 (0x10042000040100000000000000000000000, 0x2000000001000010800001531fff410000000000000000000000000) := (k 5 8 0x86aac4ad0d55b14344689dc908c1ae9a28b1968ac5e3e11b3531417d168bc565693)
set_option maxHeartbeats 0 in
private theorem b1178 : ClosedState 218 (0x10042000040000000000000000000000000, 0x2000000001000010800001531fff410100000000000000000000000) := (k 6 7 0xf523eff0798bd2447d6a2571f8b89322ec59ca8447cf21831f1ee79a4945156c52167b17a979cb44285a22aef2284f7182c5a489097b1f418529572b4c4e299)
set_option maxHeartbeats 0 in
private theorem b1179 : ClosedState 218 (0x100000442000144000000000000000000000000, 0x2000000000000000000011111fff410000000000000000000000000) := (k 6 9 0x2b450aac127375ba2489a3e0e65f6390305f5688f8e65f559dc224812a8baa1a990327e930812a9492ea866e99)
set_option maxHeartbeats 0 in
private theorem b1180 : ClosedState 218 (0x442000144000000000000000000000000, 0x2000000000000000100011111fff410000000000000000000000000) := (k 6 9 0x2367b24a14699ad8ad9379fadd131d0f21e41427956956999f8175429960839a8c9f12749add1341)
set_option maxHeartbeats 0 in
private theorem b1181 : ClosedState 218 (0x400042000144000000000000000000000000, 0x2000000000000000000011511fff410000000000000000000000000) := (k 6 8 0x2d4608c147e926916a810fb0d2b544adc0cea13c8f6ab17e147510a35fa267e10e9bd25822b42866eab1261e4ee1465d50afc56efa60b4e6299)
set_option maxHeartbeats 0 in
private theorem b1182 : ClosedState 218 (0x42000144000000000000000000000000, 0x2000000000000000000411511fff410000000000000000000000000) := (k 5 8 0xb717e45c51ecb251570d3dcfc93a1a116ab2faa189949214a18dcc48d8a31467aafe1ac1)
set_option maxHeartbeats 0 in
private theorem b1183 : ClosedState 218 (0x4a000140400000000000000000000000, 0x2000000000000000000011111fff414000000000000000000000000) := (k 6 9 0x9709f26ace0b1f26f1311b82acb250898d94989a4a1694fd7e9f112b586d04435a612e9326b0d11342ea32547d7f39)
set_option maxHeartbeats 0 in
private theorem b1184 : ClosedState 218 (0x4a000140000000000000000000000000, 0x2000000000000000000011111fff414400000000000000000000000) := (k 6 9 0x98c6c5f96b130a6d256a034afe931b16a2923b5fc4d1b35149496362e4598b32e834a5cb356d263f0508da857e46ca9a087b24cad2e60a99)
set_option maxHeartbeats 0 in
private theorem b1185 : ClosedState 218 (0x2042000140000000100000000000000000, 0x2000000000000000000011119fff414000000000000000000000000) := (k 6 8 0x236b323e3f91b5fa6c1fcbf50a6486a6e34c4c9527fa7837a6f050de3fb4e3e34c8f9319bc0d7eb70fe6397e26e5ca2d1b8284193745adc98a1a8daf5a69f)
set_option maxHeartbeats 0 in
private theorem b1186 : ClosedState 218 (0x2042000140000002000000000000000000, 0x2000000000000000000011119fff414000000100000000000000000) := (k 6 10 0xb90ab1529ccdd16818a963acc5c8992667343682c10a8af43a9715ea0b69564f20ea8d548496830d18e47d2781cdd3211f698bf818dc4dd172731d7331)
set_option maxHeartbeats 0 in
private theorem b1187 : ClosedState 218 (0x2042000140000000000000000000000000, 0x2000000000000000000011119fff414000002100000000000000000) := (k 6 10 0xa92642a5662645b8d34fcdd1b60d0482881c16b25051d548f516f052fc505eaab4ccc460937598d3166206792a663374356e27cb31d44fcc434d5198967395e93717f0d31c4cc814c66e86b05327f)
set_option maxHeartbeats 0 in
private theorem b1188 : ClosedState 218 (0x100000442000140000000100000000000000000, 0x2000000000000000000013119fff414000000000000000000000000) := (k 5 7 0xb312725d66bd29239d14135369dcdc4c8995193f43845a7eaeb9)
set_option maxHeartbeats 0 in
private theorem b1189 : ClosedState 218 (0x442000140000000100000000000000000, 0x2000000000000000100013119fff414000000000000000000000000) := (k 6 9 0x5ca6f3f0b18b75b535a616c4fd34a9a5f5b8dcd409a575991b1a52e236574d96e0bf5196e5701c95546b94c869bfc28e37371461335745ae53f21)
set_option maxHeartbeats 0 in
private theorem b1190 : ClosedState 218 (0x42000340000000100000000000000000, 0x2000000000000000000013519fff414000000000000000000000000) := (k 6 10 0x4f91a1729bc6d3335086da5490ffbbac75590a720d3554c539a68b526c8da7eb2434909729bc6e6abd)
set_option maxHeartbeats 0 in
private theorem b1191 : ClosedState 218 (0x42000140000000100000000000000000, 0x2000000000000000000013519fff614000000000000000000000000) := (k 5 8 0x136bd09926a9b8da5426546b91460a28d95c5e9cd362647aaf54211626a574e5594daf56b37)
set_option maxHeartbeats 0 in
private theorem b1192 : ClosedState 218 (0x442000140000000000000000000000000, 0x2000000000000000000013119fff414000000100000000000000000) := (k 6 8 0xad9563065e99097b2ae440ab24c89918573311725440d36555cfcda40d661655cb4c2aea22acb9b2cfd2f49)
set_option maxHeartbeats 0 in
private theorem b1193 : ClosedState 218 (0x42000140000000000000000000000000, 0x2000000000000000000013519fff414000000100000000000000000) := (k 6 9 0x971824ae7ea317a8ec0c8189dc7499116bd5084ba2cb329a9aa3b3f55cdc2e47513f5912f655e90d9a8ada5c7fa8a9b87f9d6aac12b7394c63ad3)
set_option maxHeartbeats 0 in
private theorem b1194 : ClosedState 218 (0x10000442000041000000000000000000000000, 0x2000000000000000000011111fff510000000000000000000000000) := (k 5 9 0x16162d74990b9b68c50a5a6f4f4fae6c21215cdb5332b1020b6c0d12811729a9674f4593331)
set_option maxHeartbeats 0 in
private theorem b1195 : ClosedState 218 (0x10004042000241000000000000000000000000, 0x2000000000000000000011511fff510000000000000000000000000) := (k 5 6 0x44845a25461153556a7c5262e19479be89345ed2a5)
set_option maxHeartbeats 0 in
private theorem b1196 : ClosedState 218 (0x10800042000241000000000000000000000000, 0x2000000000000000000015511fff510000000000000000000000000) := (k 5 9 0x284ac9032b5268b0cba4a7b171590b94a9423ca4eba0a185d75321425ca4ca2a262f69)
set_option maxHeartbeats 0 in
private theorem b1197 : ClosedState 218 (0x10000042000241000000000000000000000000, 0x2000000000000000000815511fff510000000000000000000000000) := (k 6 8 0x9fc0c205315253e4f440822a4d3f498b842cc532a942250222b3342cca9f45839902c509f408e6950955fae5332b)
set_option maxHeartbeats 0 in
private theorem b1198 : ClosedState 218 (0x10000042000041800000000000000000000000, 0x2000000000000000000011511fff710000000000000000000000000) := (k 6 9 0x5853d2e48bafa126954683d9269950d241431b4ccc4a4969292794cc344f9574a90b45d4242d178f8930c586a173345e07370c53e8614f862bfd32254752066f2369998851b161b41)
set_option maxHeartbeats 0 in
private theorem b1199 : ClosedState 218 (0x10000042000041000000000000000000000000, 0x2000000000000000000011511fff710800000000000000000000000) := (k 4 5 0x5248d09f62849a8d2a9908bcad3e314caa5)
set_option maxHeartbeats 0 in
private theorem b1200 : ClosedState 218 (0x100000442000041000010000000000000000000, 0x2000000000000000010011111fff510000000000000000000000000) := (k 5 7 0x40cbd44cdc21743a983acdeb262a044f90b31606b9)
set_option maxHeartbeats 0 in
private theorem b1201 : ClosedState 218 (0x100000042000041000010000000000000000000, 0x2000000000000000010011511fff510000000000000000000000000) := (k 6 10 0x5e6167bcd42bcbd8d9418692b484a0c3616fb0b75148ecdcb985862d6636d30c58ea823154104f955125548195f414a943352b81758a27d2b41868469268588d67cd572bf)
set_option maxHeartbeats 0 in
private theorem b1202 : ClosedState 218 (0x100000062000041000000000000000000000000, 0x2000000000000000010011111fff510000010000000000000000000) := (k 6 10 0x474aca3aa50579cc5485253fa0d5d5e8144af4578acaa54a07557aa40e55e895ec2ca090590a1a12a0ea8aa555e792a413745995524fc392375757a257acf)
set_option maxHeartbeats 0 in
private theorem b1203 : ClosedState 218 (0x100000042000041000000200000000000000000, 0x2000000000000000010011131fff510000010000000000000000000) := (k 6 8 0x216bd17b4111531486a4cf25c84faf512d31020e6bd216456b281448a29964766e8911f2075940ae69f05)
set_option maxHeartbeats 0 in
private theorem b1204 : ClosedState 218 (0x100000042000041000000000000000000000000, 0x2000000000000000010011131fff510000010200000000000000000) := (k 6 7 0x2f485a2b0343440a3a8a8bf8da240838da357ea92820f244af5a6237415f94111a2b33752afc5eb4cdf33)
set_option maxHeartbeats 0 in
private theorem b1205 : ClosedState 218 (0x420000c1000000000000000000000000, 0x2000000000000000110011111fff510000000000000000000000000) := (k 6 9 0x2664cc4ad0532bf1724ce1a5545fd2636095a4c6c5ca4c4d9060eaaf2a52e8121aa59f85ba2c8e87a926451eefaaca5e6efb)
set_option maxHeartbeats 0 in
private theorem b1206 : ClosedState 218 (0x42000041000000000000000000000000, 0x2000000000000000110011111fff590000000000000000000000000) := (k 6 8 0x1352fc5c932d31730526e26469af6aa4d4bf13665b4e2e890aacce3e8987daf61a24d731511b9e90520a935ca1b0b)
set_option maxHeartbeats 0 in
private theorem b1207 : ClosedState 218 (0x104000442000040100000000000000000000000, 0x2000000000000000000011111fff511000000000000000000000000) := (k 5 7 0x47ccf2c28f9ee67de429f35859491ef1f9fca440a9ec5)
set_option maxHeartbeats 0 in
private theorem b1208 : ClosedState 218 (0x100000462000040100000000000000000000000, 0x2000000000000000004011111fff511000000000000000000000000) := (k 4 7 0x11d5ea4c97857a4f2b5e857af5130b17acf)
set_option maxHeartbeats 0 in
private theorem b1209 : ClosedState 218 (0x100000442000040100000000000000000000000, 0x2000000000000000004011131fff511000000000000000000000000) := (k 6 9 0x2e60f69f81c9c13e93959ee85c74112519a844acd0213e895ec7c5e848cd450af4a22f4498c29948a9f40c549485f8598a42c4197f1f2f51242c7b88b8f8bd85a269e99)
set_option maxHeartbeats 0 in
private theorem b1210 : ClosedState 218 (0x100000042000040100010000000000000000000, 0x2000000000000000000011511fff511000000000000000000000000) := (k 6 8 0x284cf19f591036990b05149c366f2915542830de529216146515fa252a62c74519a61448d8582aaab0b10b2aa852625c46bed9f35)
set_option maxHeartbeats 0 in
private theorem b1211 : ClosedState 218 (0x100000042000040500000000000000000000000, 0x2000000000000000000011511fff511000010000000000000000000) := (k 6 9 0x69ccc5783506a4aabe2afb08b81834cc32505f69a2c2bd1616f7995bee1602fa2d42d3050c2c8d9aa3afb8aa4c928448ca8b29e12751328458e55744abdf6cf)
set_option maxHeartbeats 0 in
private theorem b1212 : ClosedState 218 (0x100000042000040100000000000000000000000, 0x2000000000000000000011511fff511400010000000000000000000) := (k 6 9 0x2ec9443666d314269849c2c28b3df73518a3155622da62546524df71d039196aa0e64a3ee2a44881c94d324b37948cf055b4d268b09367bee6a8d)
set_option maxHeartbeats 0 in
private theorem b1213 : ClosedState 218 (0x14000442000040100000000000000000000000, 0x2000000000000000100011111fff511000000000000000000000000) := (k 5 7 0x4fc24d674f1564bcac27d2e27e935990367d8424d719f8cf24d6633e06910b0cfd26a1)
set_option maxHeartbeats 0 in
private theorem b1214 : ClosedState 218 (0x10000442000040100000000000000000000000, 0x2000000000000000104011111fff511000000000000000000000000) := (k 6 9 0x524a119e818872856761099448cfaec8445424ec33f4f8c516140a7e930a5c553f4f4584558a9f5a8a12d244c85332b)
set_option maxHeartbeats 0 in
private theorem b1215 : ClosedState 218 (0x810000042000040100000000000000000000000, 0x2000000000000000100011511fff511000000000000000000000000) := (k 6 9 0x1210b50a25a986a219eb5909429907d0459a95325498b350a344c925314495669355825cab352c223a85d86d3253154213ec52248fb3d6a81)
set_option maxHeartbeats 0 in
private theorem b1216 : ClosedState 218 (0x10000042000040100000000000000000000000, 0x2000000000000000900011511fff511000000000000000000000000) := (k 6 8 0x8b0818ba249291a45d02ab1124b88925e5692a647b88d2652622eab265a63dc4c8b0c553ec55a881ad424d562ac9f5aa061a204498bf67a34a1050a4d1a40c8191d03610934688d5f8cb5ad464b4b)
set_option maxHeartbeats 0 in
private theorem b1217 : ClosedState 218 (0x420000c0100000000000000000000000, 0x2000000000000000110011111fff511000000000000000000000000) := (k 6 8 0x9908317a3daa85855ebd32bec0ab5544a7a2bcff8e840cf63ed852873d45cd532b506192857a2df705)
set_option maxHeartbeats 0 in
private theorem b1218 : ClosedState 218 (0x42000040100002000000000000000000, 0x2000000000000000110011111fff591000000000000000000000000) := (k 6 9 0x12e25c899b92f69af426656adaca59a4b0513225da60ca8905b516bd97a5df622c30c960b0b1177da0a1f71d15f0540844a0b591f682a057b15)
set_option maxHeartbeats 0 in
private theorem b1219 : ClosedState 218 (0x42000040100000000000000000000000, 0x2000000000000000110011111fff591000002000000000000000000) := (k 6 9 0x9f057bee3a4fa047d87a82af45793e0692055efb5e8b50af5ad6d330b08b2542373f10b4ad6eaab54c8d35ea0b1f)
set_option maxHeartbeats 0 in
private theorem b1220 : ClosedState 218 (0x420000c0000000000000000000000000, 0x2000000000000000000011111fff511100000000000000000000000) := (k 6 8 0x4fc9b851a66aa43525a0c6c15a8fcfc56a068fc6d4621a8945ad45957a2053f57832abd261025ea6c890af8da545aa820ca9b26e895ec3516fb)
set_option maxHeartbeats 0 in
private theorem b1221 : ClosedState 218 (0x2042000040000000000000000000000000, 0x2000000000000000000011111fff591100000000000000000000000) := (k 5 8 0x10d494132af46eaabf0a6d4e265f55915b4ba2b478691592d0412a86a4c869d486a255efb)
set_option maxHeartbeats 0 in
private theorem b1222 : ClosedState 218 (0x40042000040000000000000000000000000, 0x2000000000000000000013111fff591100000000000000000000000) := (k 6 11 0x23a2d512bd27e14aa30bd9f99c5e94a8b0a55188ecfcce1a49f61c4f8a12f4663fd073f459fd6b4b1fe9282d512bd86d045ea6a112bda088f14993abe3afb)
set_option maxHeartbeats 0 in
private theorem b1223 : ClosedState 218 (0x42000040000000000000000000000000, 0x2000000000000000000053111fff591100000000000000000000000) := (k 5 8 0x13f868f550cdc2d6364fc59a2ca105ea862e08dcfd7a575aa266f1f)
set_option maxHeartbeats 0 in
private theorem b1224 : ClosedState 218 (0x1000040a000140000010000000000000000000, 0x2000000000000000000001151fff400000000000000000000000000) := (k 5 8 0x40a6cad09b3989f10620e7e9b3f8d34bac463ae42c69b9ec37c2d4a1266d0f64d9fd42bf)
set_option maxHeartbeats 0 in
private theorem b1225 : ClosedState 218 (0x1000040a000140010000000000000000000000, 0x2000000000000000000001151fff400000010000000000000000000) := (k 6 10 0x269067b216c703fb4d5a05aa0e1a92b4c1d9fcf69f12e4ad0b11a7b3facc1b4c228725a891209b75055a1a0420e867509e0ec833f9b4929b)
set_option maxHeartbeats 0 in
private theorem b1226 : ClosedState 218 (0x1000040a000140000400020000000000000000, 0x2000000000000000000001151fff400010010000000000000000000) := (k 6 7 0x24a6c3487524a7c9d93b9b8492361265a5d85afc52cd285911244f62d485da4bab310b8690d21b6d4dc92c1)
set_option maxHeartbeats 0 in
private theorem b1227 : ClosedState 218 (0x1000040a000140000400000000000000000000, 0x2000000000000000000001151fff400010010020000000000000000) := (k 6 10 0x2072b103959b50713f15524cc42bba93f0c224cc43092f49d0b2489b60d7426d835136cdc23c11e6136a6d6a222509a50711a9d88d42e066d5f91f08d36a4c83951369fd6725)
set_option maxHeartbeats 0 in
private theorem b1228 : ClosedState 218 (0x1000040a000140000000000000000000000000, 0x2000000000000000000001151fff400010410000000000000000000) := (k 6 9 0xc713691060a84fe3048fad25d48acc2049fa6337524fead23e5088109b91a0e612227524841c1c3facc69ab4319a641cfe7b34ad42445b49848a364e26230463b4a4e16b9)
set_option maxHeartbeats 0 in
private theorem b1229 : ClosedState 218 (0x10000000040a000140010000000000000000000000, 0x2000000000000000010001151fff400000000000000000000000000) := (k 6 9 0x9d9edff699fc441669712e49b4e56205371f29b1b09305b4bacd1a27d8a1fe6d27da622427e8a515028d945479e53723)
set_option maxHeartbeats 0 in
private theorem b1230 : ClosedState 218 (0x10000000040a000140000080000000000000000000, 0x2000000000000000010001151fff400010000000000000000000000) := (k 6 12 0x2a36144454456d1502515fe5cc7c4eea2151349724496ca29ad1a113453fda6225362b463ad58b2324648d6a22566225514685ea25361134d48d8b1b)
set_option maxHeartbeats 0 in
private theorem b1231 : ClosedState 218 (0x10000000040a000140000000000000000000000000, 0x2000000000000000010001151fff400010080000000000000000000) := (k 5 6 0x42acc1fcb559a84134718fa6c042bf5086b09a9b0a145b1d5a99)
set_option maxHeartbeats 0 in
private theorem b1232 : ClosedState 218 (0x10000040a000140000010000000000000000000, 0x2000000000000100010001151fff400000000000000000000000000) := (k 6 8 0x7f9ba6c7b09b4085464b0b5fa943f8ac9353624a8b63ab450a064990d24c4dc46f223c49b1ed2b10c75893eb9)
set_option maxHeartbeats 0 in
private theorem b1233 : ClosedState 218 (0x10000040a000140000000000000000000000000, 0x2000000000000100010001151fff400000010000000000000000000) := (k 6 9 0x4949b98f591513f881b49693aacc8892328b11ad862a3e4ab111f4348323f3759841cdc41afd4a24e49083b0da562891264b844a353eb9)
set_option maxHeartbeats 0 in
private theorem b1234 : ClosedState 218 (0x1040a000140000000000000000000000000, 0x2000000000000100110001151fff400000000000000000000000000) := (k 6 9 0x1fcd307f5696ac518a116c5968bf92a9426c7f5687f184755a97a25b5b0c207b9fbfd6325b49e4b298a0fec14d4434c783cb6f218f2d18b0d2b71f18a3fcc758c96d299162a0a4a27e86c7e8ab9)
set_option maxHeartbeats 0 in
private theorem b1235 : ClosedState 218 (0x40a000140000000000000000000000000, 0x2000000000000100110011151fff400000000000000000000000000) := (k 6 8 0x4c899ac9731b0b9598b38dc942c5324bd2e1e4b9598b12b29f266363145ca66570d0c14f96b3fc5997b593c827eff5b135ba89b2fe9faccdd1225c9f5c97f1425cb043fa5d331f)
set_option maxHeartbeats 0 in
private theorem b1236 : ClosedState 218 (0x10200402000140010000000000000000000000, 0x2000000000000000000001159fff400000000000000000000000000) := (k 6 8 0x2dc4c146772508fadd46b329247e821322da24fa53d131131f96d6c28b498fa4a28ca7a4a8311a4da5deb3f16da4a4b23)
set_option maxHeartbeats 0 in
private theorem b1237 : ClosedState 218 (0x10200402000140000000000000000000000000, 0x2000000000000000000001159fff400010000000000000000000000) := (k 6 10 0x135adc7c124147752e9829f0de0c35b5f8a369adc5c93f23a663e89246898c18f8492441168e48d6c245eb3fba92329452923d8924294b685a4444eaec1ae8ada931f23f253d6a2c5)
set_option maxHeartbeats 0 in
private theorem b1238 : ClosedState 218 (0x18000402000140000002000000000000000000, 0x2000000000000000000201159fff400000000000000000000000000) := (k 6 9 0x9fa9e834dc9f825f16306af694fd731f13e2466ab3a471327ea7847e7eab2ca46a2ed644e965054b0919a8c7b3d449ada61731)
set_option maxHeartbeats 0 in
private theorem b1239 : ClosedState 218 (0x18002402000140000000000000000000000000, 0x2000000000000000000201159fff400000002000000000000000000) := (k 5 7 0x121b0c7c8f92d89da41169fa9a9e22c45a0e770718d5a4ce47eb331)
set_option maxHeartbeats 0 in
private theorem b1240 : ClosedState 218 (0x18000402000140010000000000000000000000, 0x2000000000000000000203159fff400000002000000000000000000) := (k 5 7 0x6b13f0d70741cec3f8298f85741a6c0cf752b5021ad47918989639fe6c5763e287319fdae22ab)
set_option maxHeartbeats 0 in
private theorem b1241 : ClosedState 218 (0x18000402000140000000000000000000000000, 0x2000000000000000000203159fff400010002000000000000000000) := (k 6 8 0x2dc15ec69b0395ccec4d85e26d5a5289d95d414756e07f89d2d3b4f8b50529250641cfaa3099a8967b4a2d56c5)
set_option maxHeartbeats 0 in
private theorem b1242 : ClosedState 218 (0x10000602000140010000000000000000000000, 0x2000000000000000008201159fff400000000000000000000000000) := (k 6 8 0x5992d21b51adcdc9196f9ba3c106a548d6e59bfc34d265994611a5a9544699c1369292b4d371f0469eea21a624c772b5b96d28a36d6c279a6b526e699067f4d824ad2c52476d11a41d45473f)
set_option maxHeartbeats 0 in
private theorem b1243 : ClosedState 218 (0x10000602000140080000000000000000000000, 0x2000000000000000008201159fff400010000000000000000000000) := (k 6 8 0x22c15c9a9b122519374c85b8e8a327e8fa6d1ac505f9b5324ac9b0b29b5a6992b8608ce9b46a4c4b5515f95b0b95fd0c56eb298cde3f0b)
set_option maxHeartbeats 0 in
private theorem b1244 : ClosedState 218 (0x10000602000140000000000000000000000000, 0x2000000000000000008201159fff400090000000000000000000000) := (k 6 9 0x932e4ad11f1372bafd8aa316626cd31127f860c8f128d21a2268669c752648c8f946c12768e84dcdd1abf628a8afc5dd319bc7e16a5)
set_option maxHeartbeats 0 in
private theorem b1245 : ClosedState 218 (0x11002402000140000000000000000000000000, 0x2000000000000000008201359fff400000000000000000000000000) := (k 4 7 0x41c3055b49a568389d93449ae63ed3)
set_option maxHeartbeats 0 in
private theorem b1246 : ClosedState 218 (0x11000402000140000002000000000000000000, 0x2000000000000000008203359fff400000000000000000000000000) := (k 6 8 0x1352dc9596f4b26ac723e959364acab22d6f3f04d27f230c12e6b72f868694a4db6af2f0b28e6fa26cb2936db3f95860a7eb90be224c20912b49b89b2d6e3ed3)
set_option maxHeartbeats 0 in
private theorem b1247 : ClosedState 218 (0x11000402000140000000000000000000000000, 0x2000000000000000008203359fff400000002000000000000000000) := (k 6 9 0x1352dc9584c935365bcfc2dcbea4972d30a50974cbfea25442476d51cfd365b8adcbc0ee973d957074aca489944c7da6b1)
set_option maxHeartbeats 0 in
private theorem b1248 : ClosedState 218 (0x10000402000140000000000000000000000000, 0x2000000000000000009201359fff400000000000000000000000000) := (k 6 9 0x41c83a0c09149860a0d4b2f8690b1dc3d956445633f83860c34489754498446851c350b4497e3f5b11a4ca0e0b130aac122ad30d6e3f49)
set_option maxHeartbeats 0 in
private theorem b1249 : ClosedState 218 (0x1002402000140100000000000000000000000, 0x2000000000000000010001159fff400000000000000000000000000) := (k 5 7 0x9aab16e559622dd129908f9d5169f06f45889305a693)
set_option maxHeartbeats 0 in
private theorem b1250 : ClosedState 218 (0x1002402000140000000000000000000000000, 0x2000000000000000010001159fff400100000000000000000000000) := (k 6 8 0x4ed7f0d0add1e1ac718e9f2b647d26ab2be8f89da949f69852cbcadc7e368923e20cbf17f03868d31cc8b558ad17c2fd262fceaa52b29ac1d8e99)
set_option maxHeartbeats 0 in
private theorem b1251 : ClosedState 218 (0x100002402000140000000000000000000000000, 0x2000000000000000011001159fff400000000000000000000000000) := (k 6 8 0x24b51a789bd463f030c79289f9b8ab31ed2183691665bcdd12635532ac49956c74c95931c4592263da57327)
set_option maxHeartbeats 0 in
private theorem b1252 : ClosedState 218 (0x2402000140000000000000000000000000, 0x2000000000000000111001159fff400000000000000000000000000) := (k 6 9 0x60a7d130d23a2ce4a56c4d89b5bb049b972b2ace3f0316e31c7f1734d0f21e489469eb695989f0bc8ca8babcdc5a522b960c9c59896a25829295b3045aace3f1b)
set_option maxHeartbeats 0 in
private theorem b1253 : ClosedState 218 (0x100000a00402000140000000100000000000000000, 0x2000000000000000010003159fff400000000000000000000000000) := (k 6 10 0x38dfc4b45a1455185b4fb4c1ce5a17b519aa5efe28c55da69f30d6caca833f1a64b5215b88d27ca0adc8f4d)
set_option maxHeartbeats 0 in
private theorem b1254 : ClosedState 218 (0xa00402000140000000100000000000000000, 0x2000000000000100010003159fff400000000000000000000000000) := (k 6 8 0xb127c4fd646d1355c85193ed326efe9917244d592b98a3145a5e44d85b97d473713e484c14cae48e25cbcac451a64aca7eff41)
set_option maxHeartbeats 0 in
private theorem b1255 : ClosedState 218 (0xa00402000140000000000000000000000000, 0x2000000000000000010003159fff400000000100000000000000000) := (k 5 7 0x9f26683590519a54b4912e1a6975c8a32cc69a5a975344eede1326d3ecfe92b1)
set_option maxHeartbeats 0 in
private theorem b1256 : ClosedState 218 (0x8800402000140100000000000000000000000, 0x2000000000000000010203159fff400000000000000000000000000) := (k 6 10 0x12e6b0814baac03951cacd617c7905bd6583311324fc85168929a30546a292b2bb4d0733f2561827153716abda682097c5d9495a9a4ad83570c12b94d2cb3fa096239908ab099a2cae6293)
set_option maxHeartbeats 0 in
private theorem b1257 : ClosedState 218 (0x8800402000140000000000000000000000000, 0x2000000000000000010203159fff400100000000000000000000000) := (k 6 8 0x27eaed6490ab33b2622269bd05122831311292d4ed249454d5d45a7737aca0422d8a44c5be7ea9c941b4b562d64f231417d4613e774bac532ab)
set_option maxHeartbeats 0 in
private theorem b1258 : ClosedState 218 (0x800602000140000020000000000000000000, 0x2000000000000000018203159fff400000000000000000000000000) := (k 6 8 0x2926d1415fd4938a2460a462f28915198a66b737182449254de62162599e4459a689a4a0413537448c1226830d)
set_option maxHeartbeats 0 in
private theorem b1259 : ClosedState 218 (0x800602000140000000000000000000000000, 0x2000000000000000018203159fff400000020000000000000000000) := (k 6 10 0x25b41058d154628cff5134c49931506f6486be28c17e69d968234e62935c844adc810f2ff0b734d26b9a4cac598b95b8ff2e6568b)
set_option maxHeartbeats 0 in
private theorem b1260 : ClosedState 218 (0x1800402000340000000000000000000000000, 0x2000000000000000018203359fff400000000000000000000000000) := (k 6 10 0x1fe55a640ee9960965165269a52eb91fe5c8ab4c455c1c3fa5d32b10b70eeb106b2f89f9ac9b38c34ffad8b1276ffa485192b1ac8b4c8e49589945d5d7289)
set_option maxHeartbeats 0 in
private theorem b1261 : ClosedState 218 (0x1800402000140000000000000000000000000, 0x2000000000000000018203359fff600000000000000000000000000) := (k 5 7 0x151055a66a2b10734dab695a2426e8a2266a112bf132ab5b8894582c557430d67f0b144a6d2f3f)
set_option maxHeartbeats 0 in
private theorem b1262 : ClosedState 218 (0x800402000140000000000000000000000000, 0x2000000000000000019203359fff400000000000000000000000000) := (k 5 7 0x5f4c5135b1622c5134905baaf5b44c344c5320e2930a5629a692ab)
set_option maxHeartbeats 0 in
private theorem b1263 : ClosedState 218 (0x1000000000402000144000000000000000000000000, 0x2000000000000000010803159fff400000000000000000000000000) := (k 6 11 0x2932313f92803b3fa6cf6b127e91a2448c8a9ba6663032269b98226e8929628d569998c9c34851b053221b2d28512113352267acbd3f12d92c8e931b)
set_option maxHeartbeats 0 in
private theorem b1264 : ClosedState 218 (0x20000000200402000144000000000000000000000000, 0x2000000000001000010803159fff400000000000000000000000000) := (k 6 9 0x4dd3551a643c851b05321837944d043ee5e95a829297b494224c335ba9412832b2f725c081c5121849152d3c898c5a25237acbe5b49)
set_option maxHeartbeats 0 in
private theorem b1265 : ClosedState 218 (0x20000000000402000144000000000000000000000000, 0x2000000000001000010a03159fff400000000000000000000000000) := (k 6 9 0x14a692655314a44c3424749348a34caac3feba31e5a2769fd749f94a96b032b8e88f2dc4de468923a197a7cb64699989490fe51a662303)
set_option maxHeartbeats 0 in
private theorem b1266 : ClosedState 218 (0x402000144000000000000000000000000, 0x2000000000021000010803159fff400000000000000000000000000) := (k 6 8 0x2462d64aab1319192b1374ccb623032620a5304fe9988c9c4b553ac81112ba8d32c1a08a50793dac45ee4a97a833f12f96c8e931b)
set_option maxHeartbeats 0 in
private theorem b1267 : ClosedState 218 (0x100000000402000140000000000000000000000000, 0x2000000000000000010803159fff404000000000000000000000000) := (k 6 8 0xb48d3ae89da568f91c0ca193b15655a8847c0cc7968b79f92f30a97ae4ff69c84698b734e7e4fc0c32bbac45213e92f163a8a3e5b1b)
set_option maxHeartbeats 0 in
private theorem b1268 : ClosedState 218 (0x402000140100000000000000000000000, 0x2000000000000100010803159fff404000000000000000000000000) := (k 5 7 0x48ca287da0c6c929560f33f5a6821266b2ae63270ab9396e25ea325da721)
set_option maxHeartbeats 0 in
private theorem b1269 : ClosedState 218 (0x1000000000000402000140000000000000000000000000, 0x2000000000000100010803159fff404100000000000000000000000) := (k 5 7 0x44441a5623e47031318984ba3c3688f4baac899e6232710734731419122c6989cc7fa26b721)
set_option maxHeartbeats 0 in
private theorem b1270 : ClosedState 218 (0x402000140000000000000000000000000, 0x2000000001000100010803159fff404100000000000000000000000) := (k 6 8 0x11b25b5b24e24cc441869d84e20fea142c844b496c6e8226c8334c69a5e420ff69c860e49c4191e97c866299)
set_option maxHeartbeats 0 in
private theorem b1271 : ClosedState 218 (0x5002402000040100000000000000000000000, 0x2000000000000000000001151fff500000000000000000000000000) := (k 6 9 0x2c497d0497d2c5ee8e25e93a5cc451d3b590a0a86cf3089724ca1b245863e41d5f475898c0af22d42cf3091b34c1c4ca95abd621ec639162aa5c5ba56b32630315e8f96f93b3d3b55)
set_option maxHeartbeats 0 in
private theorem b1272 : ClosedState 218 (0x1002422000040100000000000000000000000, 0x2000000000000000004001151fff500000000000000000000000000) := (k 6 9 0xaf1a62ae4d57cac28b2b57893698af13149b4d7a17b26961aa955ababcd345cbc3182ae932de8945abeab27)
set_option maxHeartbeats 0 in
private theorem b1273 : ClosedState 218 (0x1002402000040100000000000000000000000, 0x2000000000000000004001171fff500000000000000000000000000) := (k 6 9 0xa1c1c2ccea265131f06344a530d2b217e56b3c898f826653450754ccd60e2661b790a6c9d47aa8add15271822b6838d9a616f4d57db63e2aeb7564579a64ef0a2bcd340cbc514c628b5baad1e1b41)
set_option maxHeartbeats 0 in
private theorem b1274 : ClosedState 218 (0x10004020000c0180000000000000000000000, 0x2000000000000000000003151fff500000000000000000000000000) := (k 4 7 0x27481a0963253ec17a6f3253a8b)
set_option maxHeartbeats 0 in
private theorem b1275 : ClosedState 218 (0x90004020000c0100000000000000000000000, 0x2000000000000000000003151fff500080000000000000000000000) := (k 6 9 0x3dabc1eeca2bd6b2b23e8388941e962cb2519257d75419591f41c204894bcacc641cb2d2c2bd42057d96829315e814bcace28b)
set_option maxHeartbeats 0 in
private theorem b1276 : ClosedState 218 (0x10004020000c0100000000000000000000000, 0x2000000000000000008003151fff500080000000000000000000000) := (k 6 7 0xaf2570314252d2e11540a8440a5d5e8b20ead9f62be3612e810fb5e95747d172f08ddb63e92d04e335)
set_option maxHeartbeats 0 in
private theorem b1277 : ClosedState 218 (0x1800402000040100000100000000000000000, 0x2000000000000000000003151fff580000000000000000000000000) := (k 6 9 0x5dd4669083de516992ca565656989fcec1323969d96922b33508b5b881a049fa2d32392eea28cb93d5eaa4d4b700cd2e8b4c86f5b8e6db41)
set_option maxHeartbeats 0 in
private theorem b1278 : ClosedState 218 (0x1800402000040100000000000000000000000, 0x2000000000000000000003151fff580000000100000000000000000) := (k 6 9 0x25cc11a6b0aaa8b16e26460adeab41069a5cb3aaa7f2518227d4d2ccc14584b967659284ed167713b4b982bf1824bab4458996092703922b4d2f2ba0a4c1952b5990720e7d9290717a4fa5d32b1)
set_option maxHeartbeats 0 in
private theorem b1279 : ClosedState 218 (0x1040402000040100000000000000000000000, 0x2000000000000000000803151fff580000000000000000000000000) := (k 5 6 0x5fa22554589f6c207d58c9d8e2dc5e8af5ba247f8af15f3f93a4d16fb)
set_option maxHeartbeats 0 in
private theorem b1280 : ClosedState 218 (0x1000402000040100000000000000000000000, 0x2000000000000000000843151fff580000000000000000000000000) := (k 6 8 0x2b54943486834d2f2baea645e98e27e7b41cc21a73f41cb33ec9460895da5264ac5b9a69d0d395a4d325a89fa5ed314769cae8329)
set_option maxHeartbeats 0 in
private theorem b1281 : ClosedState 218 (0x10000040402000040100000000000000000000000, 0x2000000000000000001001151fff500000000000000000000000000) := (k 6 9 0x9aa5313011d23619a935a4c7c47c4fa45575144fb1e6a4fcc77d89131cccc0c51448d867ebd524126ada28448d446b14adb0cd51731)
set_option maxHeartbeats 0 in
private theorem b1282 : ClosedState 218 (0x40422000040100000000000000000000000, 0x2000000000000010001001151fff500000000000000000000000000) := (k 5 6 0xa4b1531216c912267545584e207d46a4c1a785a4ac622bd)
set_option maxHeartbeats 0 in
private theorem b1283 : ClosedState 218 (0x40402000040140000000000000000000000, 0x2000000000000010001001171fff500000000000000000000000000) := (k 5 8 0x27d5b35b0ca49591f4ac234289f53e67cd6c210759c7c4f827d8b4f67cae9311)
set_option maxHeartbeats 0 in
private theorem b1284 : ClosedState 218 (0x100040402000040100000200000000000000000, 0x2000000000000010001001171fff500040000000000000000000000) := (k 6 10 0x11437d84a298e2d37d15f459594581834e72888acd5d11b0caf0a810c70e471514ab98e1a855236ab61959615167ebd0d357e8b4918ea28a35158218a26915222b4c335)
set_option maxHeartbeats 0 in
private theorem b1285 : ClosedState 218 (0x40402000040100000200000000000000000, 0x2000000000000010101001171fff500040000000000000000000000) := (k 6 8 0x29242c85a7e6b29292102cd95e9f9ac7c040de4b69f608aaadac10c1b6957b0cd456d265205787b4fa4f0e5b2ae232b)
set_option maxHeartbeats 0 in
private theorem b1286 : ClosedState 218 (0x40402000040100000000000000000000000, 0x2000000000000010001001171fff500040000200000000000000000) := (k 5 7 0x4d45855e4d4ada4cac9aa4e525358f8932369113ea359451abe5711)
set_option maxHeartbeats 0 in
private theorem b1287 : ClosedState 218 (0x10000040a000040100000000000000000000000, 0x2000000000000000001041151fff500000000000000000000000000) := (k 6 9 0x812170d31c88a9286885c34b62cd2263a2c11b490a30d2225593e81458c718e812170d4cd0481a1a22d492d3032170d488acb14a5c2d8f25)
set_option maxHeartbeats 0 in
private theorem b1288 : ClosedState 218 (0x1000040a000040100000000000000000000000, 0x2000000000000000101041151fff500000000000000000000000000) := (k 5 7 0x12524b71166a2d245760727045a44b586b4c5165628b2bb88cf14fb4d2c65aae41d8e48ce61b0b)
set_option maxHeartbeats 0 in
private theorem b1289 : ClosedState 218 (0x40a000040100000000000000000000000, 0x2000000000000000111041151fff500000000000000000000000000) := (k 6 8 0x21693a36458b0cad0d4c8244c586a65833924e8694909128a9958af50d8f9271565889120f8162cfe4b11)
set_option maxHeartbeats 0 in
private theorem b1290 : ClosedState 218 (0x100000602000040100010000000000000000000, 0x2000000000000000001041159fff500000000000000000000000000) := (k 6 8 0x91abc146779f893cfd4fa3b144367ea0848cfe4b292d24d5275189111695a8eae17a9aa2444d3e8b1f09f9398e47cbf5ac3dd3e8b0b)
set_option maxHeartbeats 0 in
private theorem b1291 : ClosedState 218 (0x100000602000040100000000000000000000000, 0x2000000000000000001041159fff500000010000000000000000000) := (k 6 9 0x9fca413f6993c2c4f8cf42e9e2d30b9387b28e7e61086a4e7e8589d2ae892d6938f89124e5b678a311fb4a464a28ecf0d395ad71f122a2c2e9e8b)
set_option maxHeartbeats 0 in
private theorem b1292 : ClosedState 218 (0x14000602000040100000000000000000000000, 0x2000000000000000101041159fff500000000000000000000000000) := (k 5 8 0x4eca0a771b47c95a473718a2b48d3156a5b4bf31a5ad8449adac696b812863b90d49da5233f)
set_option maxHeartbeats 0 in
private theorem b1293 : ClosedState 218 (0x10004602000040100000000000000000000000, 0x2000000000000000105041159fff500000000000000000000000000) := (k 4 6 0x1832baea2c2250642d7e9918a34d0b56932b5)
set_option maxHeartbeats 0 in
private theorem b1294 : ClosedState 218 (0x10000602000040100000000000000000000000, 0x2000000000000000105045159fff500000000000000000000000000) := (k 6 9 0x4089f30511aea2c526824d6ba9903da7d8a0f6b32228b67ad4b0830a64c1a08b6867d4c9fb0ad66a0cf30ad433d6b81516922d48b16a5d26451832d852b45b06bb1f)
set_option maxHeartbeats 0 in
private theorem b1295 : ClosedState 218 (0x602000040100000000000000000000000, 0x2000000000000000111041159fff500000000000000000000000000) := (k 5 8 0x2824ad3252448947256292315d4885b459355acac5ac959f11)
set_option maxHeartbeats 0 in
private theorem b1296 : ClosedState 218 (0x8000402000048100000000000000000000000, 0x2000000000000000001041359fff500000000000000000000000000) := (k 6 8 0xef310e28889398ac41fa0e11627c5a511733ba569315e4953f5998c2c9189aa4e625bcb5c2e0f29)
set_option maxHeartbeats 0 in
private theorem b1297 : ClosedState 218 (0x8000402000040500000000000000000000000, 0x2000000000000000001041359fff508000000000000000000000000) := (k 5 6 0x1fc2c505450fb4758c444591f3393f4ad2642c85cacb616347256235171f12b49c2d2331)
set_option maxHeartbeats 0 in
private theorem b1298 : ClosedState 218 (0x8000402000040120000000000000000000000, 0x2000000000000000001041359fff508400000000000000000000000) := (k 6 9 0x22ecacf4a4cc9292c311aec7c05b5791145d959e4e531859410b0d06235d8fcac8893185849c442455945cc63e145a7a2cb6ad65335)
set_option maxHeartbeats 0 in
private theorem b1299 : ClosedState 218 (0x8000402000040100000000000000000000000, 0x2000000000000000001041359fff508420000000000000000000000) := (k 6 8 0x1170b23e23e81a0cc43e82aa5cf6154c54595d8fc445ce621d4c52af318f90715383de4b08276c27d83d745a94641d1f45d3e5335)
set_option maxHeartbeats 0 in
private theorem b1300 : ClosedState 218 (0x402000040100000000000000000000000, 0x2000000000000000009041359fff500000000000000000000000000) := (k 6 10 0x1a60a1a3a5f3567857c361633c51b15833917a3ea3e091a093e752dd9e15b3dcacc714fa4b021dd479cc358b1116e47c8fad45a93f47d23259a845d14a342c9296b3559862cac8592362c958f29)
set_option maxHeartbeats 0 in
private theorem b1301 : ClosedState 218 (0x5002402000050000400000000000000000000, 0x2000000000000000000001151fff500100000000000000000000000) := (k 4 7 0xb108bbbaba9d162590b129ab463847a8962a1)
set_option maxHeartbeats 0 in
private theorem b1302 : ClosedState 218 (0x5002402000050000000000000000000000000, 0x2000000000000000000001151fff500100400000000000000000000) := (k 6 9 0x4348113abd126c70b2ce6a6a19515c4a124ca8a3eb1a396507d2855eb1cb98c4e8b8d1d0347d5a2c2b32c3073e8b316663d9493c0c2757a46d662cd8e4d1476398d4355)
set_option maxHeartbeats 0 in
private theorem b1303 : ClosedState 218 (0x5000402000050000000000000000000000000, 0x2000000000000000000003151fff500100000000000000000000000) := (k 6 8 0x6398424e7f599f42ccab436ca1748196e4fda70d4e89da7f0d2048687f434fab358c7c9f9022056e11b3fd0ab323e276068156951174a4ce426f3f46d3613a8b93d9542cf)
set_option maxHeartbeats 0 in
private theorem b1304 : ClosedState 218 (0x4000602000050000000000000000000000000, 0x2000000000000000001001151fff500100000000000000000000000) := (k 6 7 0x27eff21a13b538f8a9c9c4898f3785cc4a18a9cd5438f8a9ac35d08b5198f519b95107f67d4c4e9267b07b3b8fa5aac67f29)
set_option maxHeartbeats 0 in
private theorem b1305 : ClosedState 218 (0x4000402000050000000000000000000000000, 0x2000000000000000001001351fff500100000000000000000000000) := (k 6 9 0x85af431d0b5888b0aebd28c3ead59e284b131e531b11b151a98a1b2af59e162814d4b48b567af41fe0ec7858cf88853ea33526e274859fea6bd15385b1e6327)
set_option maxHeartbeats 0 in
private theorem b1306 : ClosedState 218 (0x1004402000050000000000000000000000000, 0x2000000000000000004001151fff500100000000000000000000000) := (k 6 9 0x44d653904d9f56226c9b494dc645069b89d2d41342754a7785a64b220e59c7c41d06266b70b3ed744196e10669cbe16fb)
set_option maxHeartbeats 0 in
private theorem b1307 : ClosedState 218 (0x440a000050000000000000000000000000, 0x2000000000000000005001151fff500100000000000000000000000) := (k 6 10 0xab0af1227112b579667fa9a5f4f11b32294d4e22b508fd244596a7155b4c4c8cfa784ccde56988a7a76834de530b)
set_option maxHeartbeats 0 in
private theorem b1308 : ClosedState 218 (0x4402000050000000000000000000000000, 0x2000000000000000005001159fff500100000000000000000000000) := (k 5 7 0x2d494a928b19e9890b216992a65b56285ad6530323e4d59e12f51e6acf12f53eb69bc2e731b)
set_option maxHeartbeats 0 in
private theorem b1309 : ClosedState 218 (0x100000402000050000000000000000000000000, 0x2000000000000000004005151fff500100000000000000000000000) := (k 6 9 0x10349e3f5314581c2c819038f9658ad242062f93a23370a9c0e3e09d2be4b5ec9c4a63f038587bb1c13b538f92785c0e9e9904e912bd4ae160fe5895ac78a88a8c749e16a10522162945a2642fb)
set_option maxHeartbeats 0 in
private theorem b1310 : ClosedState 218 (0x406000050000000000000000000000000, 0x2000000000000000104005151fff500100000000000000000000000) := (k 5 6 0x9ba370b08f67a371121611642e36b3a78c712258c0d6b29)
set_option maxHeartbeats 0 in
private theorem b1311 : ClosedState 218 (0x402000050004000000000000000000000, 0x2000000000000000104005155fff500100000000000000000000000) := (k 6 9 0x1514b70a590b53a962a29b53511b31d03a78cf3dd6b4923e6384acfec7a789ac4457a068118e40d03495aca4454cfa49f721)
set_option maxHeartbeats 0 in
private theorem b1312 : ClosedState 218 (0x402000050000000000000000000000000, 0x2000000000000000104005155fff500104000000000000000000000) := (k 6 8 0x26f3925210a60c863e42d29a7a2c49ca8c861622481a4e529923e9a9364a44dc7c9a9298fd3d1625e44c7c63bdd3209b90b3c5e87f63c55f749)
set_option maxHeartbeats 0 in
private theorem b1313 : ClosedState 218 (0x4402000041000010000000000000000000, 0x2000000000000000000001151fff510100000000000000000000000) := (k 6 9 0x10b2164d04ea0d624e47dc861627c41a6c4dafdee590b72fa6e1fc44d5f0b4b8b1067248feb72062765aa3418af23ea35fa242fd4628e722fc9f7b8b4cb49f851a0e9f31146244a3aeca606c5)
set_option maxHeartbeats 0 in
private theorem b1314 : ClosedState 218 (0x402000045000010000000000000000000, 0x2000000000000000000005151fff510100000000000000000000000) := (k 5 9 0x20440a535d127252a0c6d473511f1969b848946244a3bfd863f5d9489d53c48a066303)
set_option maxHeartbeats 0 in
private theorem b1315 : ClosedState 218 (0x406000041000010000000000000000000, 0x2000000000000000000005151fff514100000000000000000000000) := (k 6 9 0x90921b4af449c41aa69bc0e6228e9a8a128e4dbcd54bc9424fc40eb6acd55134190c7c8185ea0c8193893af6730b)
set_option maxHeartbeats 0 in
private theorem b1316 : ClosedState 218 (0x402000041000010000000000000000000, 0x2000000000000000000005155fff514100000000000000000000000) := (k 5 7 0x93a829f13a0fe9d93a42bd2aaa98811b6525066f0303484f92513218f89aca662a1)
set_option maxHeartbeats 0 in
private theorem b1317 : ClosedState 218 (0x422000041000000000000000000000000, 0x2000000000000000000001151fff510100010000000000000000000) := (k 6 9 0x1424dd12cf05e59f2144816222d4b2f85c842958a26d9f1b9cc344c4f214557bd446d6e85c34063bcc2e428acc512bd)
set_option maxHeartbeats 0 in
private theorem b1318 : ClosedState 218 (0x10000000402000041000000300000000000000000, 0x2000000000000000000001171fff510100010000000000000000000) := (k 6 9 0x20c14332a06daaf10d24224e1a57274ba2271524d02b70a334896c349a857b6c84ba4847adc49bd5c4feaf590f590d0c9340a7c7aa1a26e5b5378fbd50d909031578f9455a4a185c9ca2c5662bd)
set_option maxHeartbeats 0 in
private theorem b1319 : ClosedState 218 (0x10000000402000041000000200000000000000000, 0x2000000000000000000001171fff510100010100000000000000000) := (k 5 7 0x2dc858e24e5ea08351a7d8a1eb211eb394a542690bd8993917b2740e6e79)
set_option maxHeartbeats 0 in
private theorem b1320 : ClosedState 218 (0x40000000000402000041000000200000000000000000, 0x2000000000000010000001171fff510100010000000000000000000) := (k 6 8 0x33d2126e1349d86849dea50cdd9e1519a9a44b6370d62ce43389d968cf24d42143354348f99655ca39bc0d8b29)
set_option maxHeartbeats 0 in
private theorem b1321 : ClosedState 218 (0x402000041000000200000000000000000, 0x2000000000040010000001171fff510100010000000000000000000) := (k 5 8 0x7926e42c93d4ccb4dd13311ea54e626595142c1eb2b85c9e6f39041b1465a266a59a1b29)
set_option maxHeartbeats 0 in
private theorem b1322 : ClosedState 218 (0x402000041000000000000000000000000, 0x2000000000000000000001171fff510100010200000000000000000) := (k 6 10 0x4d869aca5321034d13214fab4c52221131f90bd49392728b159a9372a69ba2455cad40ca6073108598a9f18a799c89d2b6521fe9f0834dc40e6f7126b574f9745696e184bf4fa048d9ee8faf5130d)
set_option maxHeartbeats 0 in
private theorem b1323 : ClosedState 218 (0x5000402000040010010000000000000000000, 0x2000000000000000000001151fff511100000000000000000000000) := (k 6 8 0x12f2dc888b79893f83855c44ff4bc7c42d564b89734c4fd3683ce483aab795e856cc41c4ee56a5d8f47)
set_option maxHeartbeats 0 in
private theorem b1324 : ClosedState 218 (0x5000402000040010000000000000000000000, 0x2000000000000000000001151fff511100010000000000000000000) := (k 6 8 0x4fd4310327d5aa3b4ca1aca4fd2fa890d1ff0346c9fa061f53ed38f8b331c869a663d7c63e1e8e59015e81a9a77278583ba0e2ac59ceccb2c9f68f39)
set_option maxHeartbeats 0 in
private theorem b1325 : ClosedState 218 (0x1000422000040010000000000000000000000, 0x2000000000000000004001151fff511100000000000000000000000) := (k 5 7 0xa49dc2bc9ca065f0b0499c48544932bd24e29616c7)
set_option maxHeartbeats 0 in
private theorem b1326 : ClosedState 218 (0x1000402000040050000000000000000000000, 0x2000000000000000004001171fff511100000000000000000000000) := (k 6 11 0x23c81a19fc5e93e9b02987f83a7cd203d8e69b5e98e9938848d244d9c5390c783936992c84daf419ce28144c342c91227d474c850db5111872ca6652f5)
set_option maxHeartbeats 0 in
private theorem b1327 : ClosedState 218 (0x1000402000040010000000000000000000000, 0x2000000000000000004001171fff511140000000000000000000000) := (k 6 9 0xad94a92691ea7f8ad69a244368e2068da0c39b4c5e93f3f4490d47c86c4469bfc8597a63d1d2e4ac3bc3493a8ef51ea1370d94c8eba99)
set_option maxHeartbeats 0 in
private theorem b1328 : ClosedState 218 (0x14000602000040010000000000000000000000, 0x2000000000000000001001151fff511100000000000000000000000) := (k 6 9 0x2bccf19f6f15d9da86ff2871f2c21338d11e15a7f42d3ec7a892b24761aecdcae87dc083ed6c628fb5d48891142699432498499c695db4862dbc7d4acf514a0fb6136a6d6b3f)
set_option maxHeartbeats 0 in
private theorem b1329 : ClosedState 218 (0x14000402000040010000000000000000000000, 0x2000000000000000001001351fff511100000000000000000000000) := (k 5 7 0xa1cfd4b2969fad2b32962647d46a16c71a652e165ad4b42ea30d27e28d66284f50fac542d8f1b)
set_option maxHeartbeats 0 in
private theorem b1330 : ClosedState 218 (0x10000402000040010010000000000000000000, 0x2000000000000000005001151fff511100000000000000000000000) := (k 6 8 0x3fc2de7f1b1311ea4fa26920874dc9b4936c0c316ba1fc98b1692c70f6659514da1648c96ad4ae96e85891d756ba8a0e070d)
set_option maxHeartbeats 0 in
private theorem b1331 : ClosedState 218 (0x10000402000040050000000000000000000000, 0x2000000000000000005001151fff511100010000000000000000000) := (k 6 9 0x8ad0cf5314a1826c93612224dd43b0cad8a7ac0c22b2b24f07629117ab1c22469d85117b89b52422441b14936116162c46070d)
set_option maxHeartbeats 0 in
private theorem b1332 : ClosedState 218 (0x10000402000040010000000000000000000000, 0x2000000000000000005001151fff511140010000000000000000000) := (k 5 8 0x2937510386d7442e1b39112434f2ad056d15663d53918aad6385f537abada9b42e1b4f)
set_option maxHeartbeats 0 in
private theorem b1333 : ClosedState 218 (0x100000200402000040010000000000000000000000, 0x2000000000000000011001151fff511100000000000000000000000) := (k 6 8 0xb54fb1456b4c2f5f628495b14f55a8ec3167e918bd31d6a67051ad53e27da6434315062cd1b4f2c96551c699b44f97b234c886b4c2cd239d84fefb0d9c89b9bd44f27d)
set_option maxHeartbeats 0 in
private theorem b1334 : ClosedState 218 (0x100000000402000040010000000000000000000000, 0x2000000000000000011201151fff511100000000000000000000000) := (k 6 10 0x8fa574f063cad8ab5142256c563bec2a34f1e5325aa6218b6957515959512b695b3e4b0324655cb503ed460e0d33692f3b9fc34b38f83dcec1f43eb16ea18b61276ffb4cfc9fd464af7)
set_option maxHeartbeats 0 in
private theorem b1335 : ClosedState 218 (0x402000040010000000000000000000000, 0x2000000000000100011001151fff511100000000000000000000000) := (k 6 8 0x3d4559030da31eba5e9c5ef2510d968a384386cb60e0f786cb66240c41d8ac7103569b47aaf6d29908163862a6662107ab932f704dd466e0fa411646998a7badc6e1b39)
set_option maxHeartbeats 0 in
private theorem b1336 : ClosedState 218 (0x40200004c000010000000000000000000, 0x2000000000000000000001151fff511110000000000000000000000) := (k 6 9 0x13125aa8c8c09f2cd452940846d445e60e98ca66b2727e524a548e8f1b065ced2383a624ed514fe4af7)
set_option maxHeartbeats 0 in
private theorem b1337 : ClosedState 218 (0x402000044000010000000000000000000, 0x2000000000000000000001151fff519110000000000000000000000) := (k 6 9 0x46c929279883fde43fca51f3de0f3527e9692d8393f8f8adce42fd4627c4d5ad45232eea58dc3427d6a125b19519ba7e465dc7b5293f122ad2ae9fafe6303)
set_option maxHeartbeats 0 in
private theorem b1338 : ClosedState 218 (0x440a000040000010000000000000000000, 0x2000000000000000000001151fff515110000000000000000000000) := (k 6 8 0x10756d374945de772911665c7c0cb949fc399c6a60ab389ce83350ab36a8215b9f9639dc1d3e27f0346cf69b)
set_option maxHeartbeats 0 in
private theorem b1339 : ClosedState 218 (0x40a000040000010000000000000000000, 0x2000000000000000000005151fff515110000000000000000000000) := (k 6 8 0xa8af4246c7a8a73070c783ab46387b31d5b312a21fe9bd457a16a613fc9fca4c693f5acde060cb3fd449fcd58f25)
set_option maxHeartbeats 0 in
private theorem b1340 : ClosedState 218 (0x402000040000010000000000000000000, 0x2000000000000000000001159fff515110000000000000000000000) := (k 5 6 0x6995627eab4b88b27e45a0c848698e4fd252b60729)
set_option maxHeartbeats 0 in
private theorem b1341 : ClosedState 218 (0x10000402000040000000000000000000000000, 0x2000000000000000000001151fff511110010000000000000000000) := (k 6 10 0x15f572cca8857d5cb31ee49883d458ac7a7a2c5241a55a7f10222c9fab63f9ecd2c54f8628b3b29a48187f599ec8d8c595a7d9eb509f96ab3246c7a893527f5d5460725)
set_option maxHeartbeats 0 in
private theorem b1342 : ClosedState 218 (0x1000000402000040000000000000000000000000, 0x2000000000000000010001151fff511110010000000000000000000) := (k 6 8 0x355bcffa49fc98bdc3dcff46e92cf0694588126e1773dcae36695a8b5059459f6ab1157da958ec5)
set_option maxHeartbeats 0 in
private theorem b1343 : ClosedState 218 (0x100000000402000040000000000000000000000000, 0x2000000000000001010001151fff511110010000000000000000000) := (k 6 10 0x610c5958c31523f5157451d8a2f62afb1512aca8b1def250fb2ee4f9fe2a2cd3522a468fe9f7b895c0d2122a4dea27f679031231b207510b58f8fb2d65715629a46782f63e92d45ee5445ad0e2a79)
set_option maxHeartbeats 0 in
private theorem b1344 : ClosedState 218 (0x402000040000000000000000000000000, 0x2000000000000101010001151fff511110010000000000000000000) := (k 6 7 0x83242cf0c233e4b272428a9ea12790b3e4a7f23696a2a26f3f22b2b638b8c9606c517a8a931207257b8f54c59e79)
set_option maxHeartbeats 0 in
private theorem b1345 : ClosedState 218 (0x10000046006000050000000000000000000000000, 0x2000000000000000000001551fff400000000000000000000000000) := (k 5 8 0x15a932fe8306f0de57cb68e8b8639226f0bd44ad65f5b165568569e4e22cd8295)
set_option maxHeartbeats 0 in
private theorem b1346 : ClosedState 218 (0x10000044006000250000000000000000000000000, 0x2000000000000000000003551fff400000000000000000000000000) := (k 6 9 0x26cb508bbfab42d5020be9ccfce2950e22ad2a0459549538d947556a4c7d89508b968a3499c6fe3043aacaada484d88151984569bc4aad6b689)
set_option maxHeartbeats 0 in
private theorem b1347 : ClosedState 218 (0x10000044006000050000000000000000000000000, 0x2000000000000000000003551fff600000000000000000000000000) := (k 6 7 0x139112c1524968b51beb6711124fd022c4ee830c11467122a5445e5a8f88fa8c9dc0f122d6ab8b522e7ea340ef6b7)
set_option maxHeartbeats 0 in
private theorem b1348 : ClosedState 218 (0x110000040006000050000000000000000000000000, 0x2000000000000000000005551fff400000000000000000000000000) := (k 5 8 0x459672724f174a445e8615e2bd02fb93b1c58a5a116ad2acb3a182d917035b9a6ff)
set_option maxHeartbeats 0 in
private theorem b1349 : ClosedState 218 (0x100000c0006000050000004000000000000000000, 0x2000000000000100000005551fff400000000000000000000000000) := (k 6 10 0x30431c60a8c8a1ccde18e6f17d169318e312713585747d3db7a246090b59856e628fd14ff0c1a28b37f877124ccd62dc85acc85859d3e4e574cede7f)
set_option maxHeartbeats 0 in
private theorem b1350 : ClosedState 218 (0x100000c0006000050000000000000000000000000, 0x2000000000000100000005551fff400000004000000000000000000) := (k 6 9 0xbd09b2ba66810e226cc72ad7a3040c2935797c999455bd5e7140d6c3f95f5d431e8f951752231c94acd1a1454891a935e82be8a930b17d8544ff6f5090c3fd0b2b89357acd0325)
set_option maxHeartbeats 0 in
private theorem b1351 : ClosedState 218 (0x10000040206000050000000000000000000000000, 0x2000000000000100000085551fff400000000000000000000000000) := (k 6 8 0x63af45163e48e9e81063af444a04de2f4815ad6c5167e31d7a47c5468b3f07f5093b51bfd032529e8f8c7c293b4cece14681146715a8a1bfd1695)
set_option maxHeartbeats 0 in
private theorem b1352 : ClosedState 218 (0x10000040006000050000000000000000000000000, 0x2000000000000100000085751fff400000000000000000000000000) := (k 5 6 0x3fc7d92fa885895efb93b1c918e6102377d98ebd)
set_option maxHeartbeats 0 in
private theorem b1353 : ClosedState 218 (0x100000050006000050000000000000000000000000, 0x2000000000000010000001551fff400000000000000000000000000) := (k 6 9 0xb31525998e31cd223d293fcc73d88f184599043c88295469fc48d521c52a348c73d8548ee8f4a4c746a4c3a91a1547538927247175984698455c5cb50a947bed8eb1)
set_option maxHeartbeats 0 in
private theorem b1354 : ClosedState 218 (0x50006000050000000000000000000000000, 0x2000000000000110000001551fff400000000000000000000000000) := (k 6 9 0x12948c5a892abd8f5f0af99a3611eb11fd8efb129928715a87fa8b25095d94fe58ad6be11abd0519b51a58aa4928a12a6ca125a8aa562c77dcfc17cb30e663923bba4d1a31c9888d2c84338aa56317)
set_option maxHeartbeats 0 in
private theorem b1355 : ClosedState 218 (0x14040006000050000000000000000000000000, 0x2000000000000010000011551fff400000000000000000000000000) := (k 4 6 0x9fa2e22e9fdb607232a24c5519f8a8c5e174b)
set_option maxHeartbeats 0 in
private theorem b1356 : ClosedState 218 (0x10040006000050000000000000000000000000, 0x2000000000000010004011551fff400000000000000000000000000) := (k 6 8 0x3dab49ca0c56a544c61aa48831625d292ad308559528325517330955452240d62224bc912919c82eaa28156ad428c4dad92a5542fd6c58d24ba605514bc2fac69a2b64ac2c0c27f598612fac55b17)
set_option maxHeartbeats 0 in
private theorem b1357 : ClosedState 218 (0x100044006000050000000000000000000000000, 0x2000000000000010010011551fff400000000000000000000000000) := (k 5 7 0x10b169858a7d7ecb33216133859bc4ce1645afc5c5b8d33d8a916e4558899a0d5b16599a5616fb)
set_option maxHeartbeats 0 in
private theorem b1358 : ClosedState 218 (0x100040006000050000000000000000000000000, 0x2000000000000010010015551fff400000000000000000000000000) := (k 6 9 0x1274ce17170fb4a8546171727efb07315e898be24e2c71168b822713177d9030c14a925b8c5e174511715210245b8bed622a226d5baac5e171b)
set_option maxHeartbeats 0 in
private theorem b1359 : ClosedState 218 (0x40006000050000000000000000000000000, 0x2000000000000010110011551fff400000000000000000000000000) := (k 6 10 0x15f46e7691933a6e248d951489836503f8a344bfd6a31df73f03fb1d6a5144b4af5aa5ec7858c72373f18f0b7dcac52c85bec5e87140ad6e30d)
set_option maxHeartbeats 0 in
private theorem b1360 : ClosedState 218 (0x10000206000050010000000000000000000000, 0x2000000000000000000041551fff400000000000000000000000000) := (k 6 7 0x1365d2b4a58ad918ad26d2429a81448f7370ba21a5d9988d17454d84409534d5aa0c58531ba91748d37b8a9248d5325)
set_option maxHeartbeats 0 in
private theorem b1361 : ClosedState 218 (0x10002206000050000000000000000000000000, 0x2000000000000000000041551fff400010000000000000000000000) := (k 5 7 0x4d9be2eaf22e5063eb32eaa8a2e45d5e544a0aa3695163f3104ca0c4ca2e3ecf)
set_option maxHeartbeats 0 in
private theorem b1362 : ClosedState 218 (0x10000206000050000000000000000000000000, 0x2000000000000000000043551fff400010000000000000000000000) := (k 6 10 0x15a811024ca345a8b74c95ca08a5943add062e2a3251274a8b322d040add150341a6a4a8d8fa4c236464d42dcae2d42de451a8b4ae3e4d61acf)
set_option maxHeartbeats 0 in
private theorem b1363 : ClosedState 218 (0x100000206000050000000000000000000000000, 0x2000000000000000010041551fff400000000000000000000000000) := (k 6 9 0x99c5c378a326c545135311258d15028dc7c22e3e4ae8a86b3c514de2dc9b941a2a04599371b8f8b367892a2e24c73510b38b9d57e2668b2369907545a0c28317378449b4869fd335b09a58c955f0b)
set_option maxHeartbeats 0 in
private theorem b1364 : ClosedState 218 (0x4206000050000000000000000000000000, 0x2000000000000000110041551fff400000000000000000000000000) := (k 6 10 0x2db3c4fcb767c8c1d5662cc26969574b095ecac14982b9c445adc4ac2d9e0eec12cd622b769085d6d6d564af2d01e4e267a285796e24514ca40d5d131f)
set_option maxHeartbeats 0 in
private theorem b1365 : ClosedState 218 (0x206000050000000000000000000000000, 0x2000000000000000110045551fff400000000000000000000000000) := (k 5 8 0x2dc2d44a563eff0b385b1c1feb3116cf8f8c716ba2b3e1725)
set_option maxHeartbeats 0 in
private theorem b1366 : ClosedState 218 (0x200006000050000000000000000000000000, 0x2000000000000000000041751fff400000000000000000000000000) := (k 6 11 0x4ad0d117ad8c18893715e4192a1e66e8b28a4894f1173786a64aa89b22c8d9bc5e6215bb89830d0c745eb72914f45935435321372f2be2f3144c2c1370b8b9f622f0b94812eaf23e469baa622b1)
set_option maxHeartbeats 0 in
private theorem b1367 : ClosedState 218 (0x108002006000050000000000000000000000000, 0x2000000000000000000241751fff400000000000000000000000000) := (k 6 10 0x2651719411d2b49837a2caf3aaac9796b4dc5892725afb1c22f330894ad2654a2f454092f09392abd8e4b1179485eaf67f13667ccc5ae6a95a2f454084d2c41e516755586324c599bc92cbd8e2d)
set_option maxHeartbeats 0 in
private theorem b1368 : ClosedState 218 (0x8002006000050000000000000000000000000, 0x2000000000000000100241751fff400000000000000000000000000) := (k 5 8 0xb327ac712e3428167c9422507638839fc95a6ea0b3e4b390959e5562cd0763c44267079aa2f29)
set_option maxHeartbeats 0 in
private theorem b1369 : ClosedState 218 (0x8000006000050000000000000000000000000, 0x2000000000000000000243751fff400000000000000000000000000) := (k 6 9 0x4a56223d2967c1c095a0cad561355588b26f35b5d96520b54acaba4b1c638b64de561948f4d83eabc8f55aa5624a42a3415ea3d9f11)
set_option maxHeartbeats 0 in
private theorem b1370 : ClosedState 218 (0x6000050000000000000000000000000, 0x2000000000000000008241751fff400000000000000000000000000) := (k 5 7 0x2824a44a84595d13418fc34948ab958306831f09748ca61b0b)
set_option maxHeartbeats 0 in
private theorem b1371 : ClosedState 218 (0x50026000040001000000000000000000000, 0x2000000000000000000001551fff410000000000000000000000000) := (k 6 9 0x42c4fd268d0c62bcf22bc5247d5a892caca8c84ca4328e974784856a20ccb32d643f891e351b1f56a46d267eb1)
set_option maxHeartbeats 0 in
private theorem b1372 : ClosedState 218 (0x2050006000040001000000000000000000000, 0x2000000000000000000001571fff410000000000000000000000000) := (k 6 9 0x5b652a694940a7c4fd9617a8d27e8a4fd49032c87979fa7e527f14f9f93f236924aca294394cfe4a2ae2e931913e92e25cf20feb34693f2931b04538a5d6ab1)
set_option maxHeartbeats 0 in
private theorem b1373 : ClosedState 218 (0x50006000040001000000000000000000000, 0x2000000000000000002001571fff410000000000000000000000000) := (k 5 6 0x7fa7e67210b5b7a532b13e1b47120e661864b5f)
set_option maxHeartbeats 0 in
private theorem b1374 : ClosedState 218 (0x50026000040010000000000000000000000, 0x2000000000000000000001551fff410001000000000000000000000) := (k 5 7 0x2362433f46d8e3cd642d636234469e57a31411f1715f43469658f49)
set_option maxHeartbeats 0 in
private theorem b1375 : ClosedState 218 (0x50006000040010000000000000000000000, 0x2000000000000000000001571fff410001000000000000000000000) := (k 6 9 0x45d215242ae2e24eaba49e40e3175e8a19e6b22f41e57a59aac2cd1a2bd43307273cd141f4518f3174696b1ba4845cb321015e7e8da4acc9096627f434940767b17d1b498ba065323)
set_option maxHeartbeats 0 in
private theorem b1376 : ClosedState 218 (0x50006000040000000000000000000000000, 0x2000000000000000000001551fff410011000000000000000000000) := (k 6 9 0x7927227e92811f6ff46c1fe2e2568ba043faf49192b698c55599e69ac8ff23c919f72b2be4a91badcfe721172873f4fc8e52a1)
set_option maxHeartbeats 0 in
private theorem b1377 : ClosedState 218 (0x210006000040010000000000000000000000, 0x2000000000000000000041551fff410000000000000000000000000) := (k 6 10 0x14d0a968933312b2a11279f89913e47aa52eb515126ec53d84d9e58213faca8ea94bbec086a2f33a2e25522fe9fdec50db6b222f5b20e5222ead85f998bd2ceea8d24e3d89f2fad69323)
set_option maxHeartbeats 0 in
private theorem b1378 : ClosedState 218 (0x210006000040000000000000000000000000, 0x2000000000000000000041551fff410010000000000000000000000) := (k 6 10 0x2630d4d4688bf9f899608d1262ab11aa493f304d216b3f10269942c154a7cad87b98982999b84caa49f8559328da2b4468857d162e26428aa48b97b9fd153999a7e46c5)
set_option maxHeartbeats 0 in
private theorem b1379 : ClosedState 218 (0x8080100060000c0000000000000000000000000, 0x2000000000000000000241551fff410000000000000000000000000) := (k 5 6 0x13b0794f8a308fb2a2d32b513f25d7a1fd3e242b52f516a1)
set_option maxHeartbeats 0 in
private theorem b1380 : ClosedState 218 (0x808010006000040010000000000000000000000, 0x2000000000000000000241551fff490000000000000000000000000) := (k 5 6 0xab48cc12527b11e8f87e4ac99b1ebe28485a0d3e97)
set_option maxHeartbeats 0 in
private theorem b1381 : ClosedState 218 (0x808010006000040000000000000000000000000, 0x2000000000000000000241551fff490010000000000000000000000) := (k 6 9 0x2a49f4853f13e638d15bca4abaa29a84995297a69350a9b4d4e6213ed360c2c0a35aadc4ca46ab68891aad521a22d4c134ce49a9a3290c1689699aa642d4da60aa53ec5)
set_option maxHeartbeats 0 in
private theorem b1382 : ClosedState 218 (0xa010006000040000000000000000000000000, 0x2000000000000000800241551fff410000000000000000000000000) := (k 6 8 0x9f95653e8b470bfac4cfa494929317a291712e45d5eb155ccc156d1b287f4cd3e1a3435249fa8b4f4989f6794327e8332c22f754694d5ad256329)
set_option maxHeartbeats 0 in
private theorem b1383 : ClosedState 218 (0x8010006000040000000000000000000000000, 0x2000000000000000802241551fff410000000000000000000000000) := (k 6 9 0x4fcb35146289967a3c25d62c71a24b9663441a3314c9d6166286726612ed1b49e498a6562ab1358f8ab95855c7c68ca52641c99156d11319ca92a08ab2628fb4a7d8ad3)
set_option maxHeartbeats 0 in
private theorem b1384 : ClosedState 218 (0x10026000040010000000000000000000000, 0x2000000000000000008241551fff410000000000000000000000000) := (k 6 8 0x14950caf15e9fa933d27e2a95e31d513f860a6536305652a2ac925304bb9fe97b499411e9721ad55333)
set_option maxHeartbeats 0 in
private theorem b1385 : ClosedState 218 (0x10006000040010000000000000000000000, 0x2000000000000000008241571fff410000000000000000000000000) := (k 6 8 0x1492ac99051b3d42040d4546cf5a8a915226d439fc7c152b5a8cad2f3725233ca3a52afab8af15ea99982f74951ad44cebea1a5e7f23)
set_option maxHeartbeats 0 in
private theorem b1386 : ClosedState 218 (0x100060000c0000000000000000000000000, 0x2000000000000000008241551fff410010000000000000000000000) := (k 5 7 0x5695efb09bd94fe9c89bcce52a11f63fc8f4a54227c712cab75a8999348f1f65b8fb9acfe8299)
set_option maxHeartbeats 0 in
private theorem b1387 : ClosedState 218 (0x10006000040000000000000000000000000, 0x2000000000000000008241551fff490010000000000000000000000) := (k 6 9 0x3044344fe1b65348ff4fda4594a1609659fcdc1436513760d64d2114146d314942c14cd0427cd19f850cfe6e1a2a1cfe4729)
set_option maxHeartbeats 0 in
private theorem b1388 : ClosedState 218 (0x10000006000140010000000000000000000000, 0x2000000000000000000011551fff410000000000000000000000000) := (k 6 10 0x83b09330d1564ce47071065587f85c9c2d88f47d462468308f1fd361ed473750807bba955464dc18c8d373f03d976c20869b2d5ac0c7f90b9688f0b7a2bfe471b)
set_option maxHeartbeats 0 in
private theorem b1389 : ClosedState 218 (0x10000006000140000010000000000000000000, 0x2000000000000000000011551fff410010000000000000000000000) := (k 6 9 0x20eab0a362885c6d564dc7fa5434a4c1cc20ce76944a0f0b69adc20e9d9089b0be549ad0b819031fe9d42e36bf)
set_option maxHeartbeats 0 in
private theorem b1390 : ClosedState 218 (0x10000006000140000000400000000000000000, 0x2000000000000000000011551fff410010010000000000000000000) := (k 6 9 0x48c91c1c59c2c9198a24e9d8382d29ccd4bb2713a2cd319ac6e16ab10785841cb3d35a70b93844c2e360fe44c2c4482fd3419ed25d51b146991f91a4e06b7)
set_option maxHeartbeats 0 in
private theorem b1391 : ClosedState 218 (0x10000006000140000000000000000000000000, 0x2000000000000000000011551fff410010010400000000000000000) := (k 6 9 0x1528d88590ba6aa5a6b704d6d30b46c4ec86c246e9aab21634d0b8d91b13e28d2ad323651ad56e48d0b13d48d8a2634b85c6d5681)
set_option maxHeartbeats 0 in
private theorem b1392 : ClosedState 218 (0x1000006000140010000000000000000000000, 0x2000000000000000010011551fff410000000000000000000000000) := (k 6 8 0x151624e2890890ca9738aa4558ab28942990819fe712a3894484b9d5334107f246b5818bf8ef0d41d2e15640eb692cb44bcde3e11b54bfd032862ac9d54c1e6759)
set_option maxHeartbeats 0 in
private theorem b1393 : ClosedState 218 (0x6000140010000000000000000000000, 0x2000000000000000011011551fff410000000000000000000000000) := (k 6 10 0x2372320616b0328f07a6cb4858266e3251424fee32d81d044dcc78589bc7c0a38b913373f91ea1818a49534d12d3eef64b4fba88ab85d663731)
set_option maxHeartbeats 0 in
private theorem b1394 : ClosedState 218 (0x2006000140400000000000000000000000, 0x2000000000000000010011551fff410010000000000000000000000) := (k 5 7 0x12549c49e824344de4f69448bf49d1b4ccc49b9414de4a285352263739)
set_option maxHeartbeats 0 in
private theorem b1395 : ClosedState 218 (0x6000140400000000000000000000000, 0x2000000000000000010013551fff410010000000000000000000000) := (k 6 8 0x9b26241e72ab24283a1a9f099868b30bf28682998193126486ce53a50416ed381cc44d96a16f0341c0e6b65666f0d69c85131f)
set_option maxHeartbeats 0 in
private theorem b1396 : ClosedState 218 (0x6000140000010000000000000000000, 0x2000000000000000010011551fff410410000000000000000000000) := (k 6 8 0x47d0b13185c9c21ac59c90b98c6c45c11c1d7e41e3f2110d60886a3f2140d7e40cab256d31a689314819279885fc0d2760c2d6f41)
set_option maxHeartbeats 0 in
private theorem b1397 : ClosedState 218 (0x6000140000000000000000000000000, 0x2000000000000000010011551fff410410010000000000000000000) := (k 5 8 0x42c5f9555b93955c6c18a8fc1c4b6730b938ff42e360b32264f0b40e828d)
set_option maxHeartbeats 0 in
private theorem b1398 : ClosedState 218 (0x1000006000041010000000000000000000000, 0x2000000000000000000011551fff510000000000000000000000000) := (k 5 8 0x10d24e890a32f5121029b54915165506aa5067f0d4189b0834dd36bd21aac9558aaa52efb)
set_option maxHeartbeats 0 in
private theorem b1399 : ClosedState 218 (0x1000006000041400000000000000000000000, 0x2000000000000000000011551fff510010000000000000000000000) := (k 6 10 0xc6224994fccc7f93f9ba84aa90d4568227c9309b838b4aaaa95061a9d21a27dff1599b4c1422be82898a82255e9b2dd9efb)
set_option maxHeartbeats 0 in
private theorem b1400 : ClosedState 218 (0x1000006000041000000000000000000000000, 0x2000000000000000000011551fff510410000000000000000000000) := (k 5 8 0x155040d3ed3aac7ccf0a9aa826eb640e37558f99e20686c7c86b3e8299)
set_option maxHeartbeats 0 in
private theorem b1401 : ClosedState 218 (0x100000006000041000010000000000000000000, 0x2000000000000000001011551fff510000000000000000000000000) := (k 5 7 0x42e82107072d70b4ec9c54d378f9415f9430312e1e4a15ea6b1b)
set_option maxHeartbeats 0 in
private theorem b1402 : ClosedState 218 (0x100000006000041000000000000000000000000, 0x2000000000000000001011551fff510000010000000000000000000) := (k 6 10 0x1032074103c844a7e07375091513e22b0d37ccc04d4ec2e4e434a0d162a8b6990b46c3c8a2abd1254c55f6bd12746c206930d0af25d1225cf2bd2b20cb15b2aa5f6b1)
set_option maxHeartbeats 0 in
private theorem b1403 : ClosedState 218 (0x6000041000000000000000000000000, 0x2000000000000000101011551fff510000000000000000000000000) := (k 4 7 0x10b4366a990a0941a290b5250d99b4e2abd)
set_option maxHeartbeats 0 in
private theorem b1404 : ClosedState 218 (0x1000026000040010000000000000000000000, 0x2000000000000000000011551fff511000000000000000000000000) := (k 6 10 0x264a90a2aa8389329b5e98e2927143449589524e31554d9496a7e2b6a4c35122f5334104dabe1a23d3f12313fb68ab96bfcaf54c1e6614663a3c2d523b0cfc4491754abe2b59)
set_option maxHeartbeats 0 in
private theorem b1405 : ClosedState 218 (0x1000086000040050000000000000000000000, 0x2000000000000000000011571fff511000000000000000000000000) := (k 5 7 0x42a244fca4236834fadc46d060972ca0d329288f09722d6428d124bd94e2a9)
set_option maxHeartbeats 0 in
private theorem b1406 : ClosedState 218 (0x1000006000040050000000000000000000000, 0x20000000000000000000115f1fff511000000000000000000000000) := (k 6 9 0x94c8c7d2145e89754a6440891a6d7a71129252afcde4648ccf9684fc8e3616d9496491a6438a255f0305593f23b2861ec205d9695e9f4cc8e5307)
set_option maxHeartbeats 0 in
private theorem b1407 : ClosedState 218 (0x1000006000040010000000000000000000000, 0x2000000000000000000011571fff511040000000000000000000000) := (k 6 9 0x15586809f7f9d506a996a6413e453f894c0d361034ca0c4c9c64613647893c8e53039ba84265521535908babe6723838969f441c9796a65feab)
set_option maxHeartbeats 0 in
private theorem b1408 : ClosedState 218 (0x206000040050000000000000000000000, 0x2000000000000000001011551fff511000000000000000000000000) := (k 6 10 0x20d3220c418b792c8c91cdcb22661a31421adc2687941976929f0b64fc44abd06106a128e965b4c549e464fc20d3f752266e8107f4d85b831a3d96438a84793f238388f0fe65d3512a9)
set_option maxHeartbeats 0 in
private theorem b1409 : ClosedState 218 (0x206000040010000000000000000000000, 0x2000000000000000001011551fff511040000000000000000000000) := (k 5 9 0x33c3f99e7fd240cbba9245d8b96d92a049293293925b6aa492892a0c8a49444cdd02a1)
set_option maxHeartbeats 0 in
private theorem b1410 : ClosedState 218 (0x200006000040010000000000000000000000, 0x2000000000000000001011751fff511000000000000000000000000) := (k 5 9 0x15f1722f2d2b622f499680b320cc2a9b6cfc0d68d5bc5e46ff)
set_option maxHeartbeats 0 in
private theorem b1411 : ClosedState 218 (0x6000040010000000000000000000000, 0x2000000000000000001211751fff511000000000000000000000000) := (k 6 9 0xb5a2f0b1494962e25c672bd8e32c9fa0d52434315ff170794f88963ad6821615aaa42d60f490fa5ac34869960a37faae9317968495533f14b51c5cc48b5b6c364715)
set_option maxHeartbeats 0 in
private theorem b1412 : ClosedState 218 (0x10000006000040000000000000000000000000, 0x2000000000000000000011551fff511010000000000000000000000) := (k 5 7 0x139050cccb54fab426e5156a2e750c21a8694b84d1a64bab430a0ca221a8b9452699)
set_option maxHeartbeats 0 in
private theorem b1413 : ClosedState 218 (0x6000040400000000000000000000000, 0x2000000000000000010011551fff511010000000000000000000000) := (k 6 10 0x40c288ae28454e73559793f0712e44d9448e065544d8d2d348e0f5920e41c930e21365799a25a640d3f9bc7c9289f2256a5549ca4a9f0c32fac850c945083490c895a8495a657289c6cb15)
set_option maxHeartbeats 0 in
private theorem b1414 : ClosedState 218 (0x6000040000000000000000000000000, 0x2000000000000000010011551fff511410000000000000000000000) := (k 5 7 0x1a42b6aa9f12d15e1acab5f9460e9926e41eaa40c2aaab83a75331f)
set_option maxHeartbeats 0 in
private theorem b1415 : ClosedState 218 (0xa000040040000000000000000000000, 0x2000000000000000000001555fff400000000000000000000000000) := (k 6 8 0x12e26e7eb10f226d12bd27647cea1373f588349241ee072552ca40979fa6d6221634ca49ba5aa95283491e42dfc529666124a968f2949ed3f11)
set_option maxHeartbeats 0 in
private theorem b1416 : ClosedState 218 (0xa000240000080000000000000000000, 0x2000000000000000000001555fff400040000000000000000000000) := (k 6 9 0x2b2b10bf2c44baf6b29ace454c77588999e44ba257b41047ccc99a0d4a10620e6ea5608295075727f3358ca494896d5c2965b37858a2cec09ac14dd6e3e4a4a95fc94929529843ccc66711)
set_option maxHeartbeats 0 in
private theorem b1417 : ClosedState 218 (0xa000240000000000000000000000000, 0x2000000000000000000001555fff400040080000000000000000000) := (k 6 11 0x14b0934bd0413c3b9fe7e496622628515a0a097d26855ccac9b1254a4da3f9ed2eb11339c9292c5064a55a2532f2c44b56997945360bbcae5269085359120df2941c2c4ee522f70b969ed7ea5)
set_option maxHeartbeats 0 in
private theorem b1418 : ClosedState 218 (0x4000000a000040800400000000000000000000, 0x2000000000000000000001555fff600040000000000000000000000) := (k 6 8 0x41cee526915220d1e26d0a9f0fe4d8349fc3fa6411c7fbba15261238b4f5070b063ce50a22522139bba527f0a8449fcca7b)
set_option maxHeartbeats 0 in
private theorem b1419 : ClosedState 218 (0xa000040800400000000000000000000, 0x2000000000000000040001555fff600040000000000000000000000) := (k 6 7 0x9ace424d3985885a4e9769125ac840ed30b948a93144a511b4c2e6e6526a5a4bb9524cd69859965355)
set_option maxHeartbeats 0 in
private theorem b1420 : ClosedState 218 (0xa000040800000000000000000000000, 0x2000000000000000000001555fff600040400000000000000000000) := (k 5 8 0x2a6ea5d3aca44dd53110628ea8354a6442c9b4f8226bf4121642cf244ce566bd)
set_option maxHeartbeats 0 in
private theorem b1421 : ClosedState 218 (0xa000040000000000000000000000000, 0x2000000000000000000001555fff600840000000000000000000000) := (k 4 5 0x3fa7c4dac40fe855e962b3)
set_option maxHeartbeats 0 in
private theorem b1422 : ClosedState 218 (0x202000040800400000000000000000000, 0x200000000000000000000155dfff400000000000000000000000000) := (k 6 9 0x25a62ca406b94b4d264f452ed296ca58a692964a4c5bf92992c74297314969e25b11125ac84997f41d7481bb96998ca66f0b)
set_option maxHeartbeats 0 in
private theorem b1423 : ClosedState 218 (0x202000040800000000000000000000000, 0x200000000000000000000155dfff400000400000000000000000000) := (k 6 8 0x2249b2a511095a4d461d537290b94eaf44c56e4a4c503fcc66f0b41842cceb74d8932744e8699bb154699)
set_option maxHeartbeats 0 in
private theorem b1424 : ClosedState 218 (0x202000240000000000000000000000000, 0x200000000000000000000155dfff400800000000000000000000000) := (k 6 8 0x8f91d1ee52a516a18b312241267f293f91b247250892bd6e3eb10919a55a8f8a547e161594a4da44a4d62b7)
set_option maxHeartbeats 0 in
private theorem b1425 : ClosedState 218 (0x202000040000000000000000000000000, 0x200000000000000000000155dfff600800000000000000000000000) := (k 6 8 0x42c4fd2d94b14a0af4252449bc4a65a7f85a94043478fea55b8528632d46d462942234f47c8c1b5520e289a083194cfd36b1)
set_option maxHeartbeats 0 in
private theorem b1426 : ClosedState 218 (0x210002000044000000000000000000000000, 0x200000000000000000000175dfff400000000000000000000000000) := (k 5 9 0x1842eab54c562528a54b4b33911647aa4518be25b39558671374193742a8d7e99)
set_option maxHeartbeats 0 in
private theorem b1427 : ClosedState 218 (0x200002000044000000000000000000000000, 0x200000000000000000001175dfff400000000000000000000000000) := (k 6 8 0x13b2fa52cb44f97e5aa3e15b3b90b2da953596ce48fa3a4c4518f254c8c698a35aa256220c97cb4ab2464b47bae87760afd3341)
set_option maxHeartbeats 0 in
private theorem b1428 : ClosedState 218 (0x200002000240010000000000000000000000, 0x200000000000000000000175dfff404000000000000000000000000) := (k 6 8 0x8893b4445f99cfc215335193656d334bcbc16b3fb79514e6b6222a94e66620c894c6169f02b8db59ad9115067f1f)
set_option maxHeartbeats 0 in
private theorem b1429 : ClosedState 218 (0x200002000040010000000000000000000000, 0x200000000000000000000175dfff604000000000000000000000000) := (k 6 9 0x25aa525b551254d87549552ab09b3389f2228f0bd47a26b613922546b7222a99f8b72a646b505ecfd1fa891128223e234747d5297)
set_option maxHeartbeats 0 in
private theorem b1430 : ClosedState 218 (0x200002000040000000000000000000000000, 0x200000000000000000000175dfff404010000000000000000000000) := (k 6 8 0x2dcd32953513e4cd7a4cd045067696898ce57a0d3a0dfe3e9d18225b315f85eacc96a95565551128219d6a31d7eb31375057f313a84cd7a9f18e6093598afc56d7a52ad5130b)
set_option maxHeartbeats 0 in
private theorem b1431 : ClosedState 218 (0x1002002000040000000000000000000000000, 0x200000000000000000020175dfff400000000000000000000000000) := (k 6 9 0x835f888afe0e7f09f0529de5b2f5589f112a55a8a514b4741d7ec7021e66a55f852cb4bd09fa5aae33a4e5e1630729541107296aa9ed8ca0cee3ed3)
set_option maxHeartbeats 0 in
private theorem b1432 : ClosedState 218 (0x1000002000240010000000000000000000000, 0x200000000000000000020375dfff400000000000000000000000000) := (k 6 9 0x2e448d2d1d6aa4456a1234fd273712db292daad6d4b2902a623855aa4a127574b6aa0893a8279c48952de42b51152ca6cb3326e8392b4ee7e2527f12e52a4c2e47135a26b71f)
set_option maxHeartbeats 0 in
private theorem b1433 : ClosedState 218 (0x1000002000040010008000000000000000000, 0x200000000000000000020375dfff600000000000000000000000000) := (k 6 9 0xb527447eb32d09d38a521d5129b14a20c71328ab157472776d156998a514b29b6cb42d6762965b512196d27f1f338a5126651d53aa9)
set_option maxHeartbeats 0 in
private theorem b1434 : ClosedState 218 (0x1000002000040010000000000000000000000, 0x200000000000000000020375dfff600000008000000000000000000) := (k 6 7 0x26c4f936b509f5a8b520e24d66ab54b1c5b94a2a4ca11e435588fd4448eb294cb44d8359a56e1346954cfd6aa3)
set_option maxHeartbeats 0 in
private theorem b1435 : ClosedState 218 (0x1800002000040000000000000000000000000, 0x200000000000000000020375dfff400010000000000000000000000) := (k 6 8 0x56e6ea5029512bf5b9370a32ad3341a8cfc5fa22a0ccc5e8bf5285687554c445caf41d53e34a952616abd29512d3)
set_option maxHeartbeats 0 in
private theorem b1436 : ClosedState 218 (0x1000002000040000000000000000000000000, 0x2000000000000000000a0375dfff400010000000000000000000000) := (k 6 10 0x13ea52e4990a9b285cd957b411652f6ab1d28218226d513ba965a1a6a93136916e699954112f0ad266a2b6d5ceb551564d865a884184fa475725e6ebf69a952729)
set_option maxHeartbeats 0 in
private theorem b1437 : ClosedState 218 (0x2000040010000000000000000000000, 0x200000000000000000120175dfff400000000000000000000000000) := (k 6 8 0x50488af2a915a8890b47d5244d64295364b91f2235b23f7b518a514ac5ab8a557444936529ad6b390fe41841a953a16c519066b25d1329)
set_option maxHeartbeats 0 in
private theorem b1438 : ClosedState 218 (0x2000040000400000000000000000000, 0x200000000000000000120175dfff400010000000000000000000000) := (k 6 8 0x8962d640d2c554c441c45baca228f88944462848b14b244d66173912f4fec224c3f9126927e4d9124dad842c93b6cbd061365f9fc9fad224b143fccc4985585a0e6f29)
set_option maxHeartbeats 0 in
private theorem b1439 : ClosedState 218 (0x2000040000000000000000000000000, 0x200000000000000000120175dfff400010400000000000000000000) := (k 5 10 0x13f0b216629a413b0b9c82724ba625f20d0a9f2d512bd)

set_option maxHeartbeats 0 in
theorem branchClosed : ClosedState 218 (branchR, branchB) :=
(br 128 (br 100 (br 69 (br 87 (br 68 (br 144 b0 (br 134 b1 (br 124 b2 b3))) (br 58 (br 56 b4 (br 50 b5 b6)) (br 73 b7 (br 63 b8 b9)))) (br 77 (br 103 b10 (br 63 b11 (br 71 b12 (br 55 b13 b14)))) (br 89 (br 68 b15 (br 122 b16 (br 59 b17 (br 158 (br 32 b18 b19) b20)))) (br 85 (br 73 b21 (br 78 b22 (br 58 b23 b24))) (br 91 (br 78 b25 (br 84 b26 b27)) (br 81 (br 96 b28 b29) (br 99 b30 b31))))))) (br 125 (br 99 b32 (br 87 (br 139 b33 (br 159 (br 134 b34 b35) b36)) (br 81 (br 124 b37 (br 134 b38 b39)) (br 105 b40 (br 141 b41 b42))))) (br 139 (br 77 (br 87 (br 145 b43 (br 160 b44 b45)) (br 63 (br 153 b46 b47) (br 105 b48 (br 81 b49 (br 129 b50 b51))))) (br 85 (br 73 b52 b53) (br 141 b54 (br 133 b55 (br 53 b56 b57))))) (br 129 (br 77 (br 90 b58 (br 146 b59 (br 132 b60 (br 153 b61 b62)))) (br 81 (br 90 b63 b64) (br 73 (br 133 b65 (br 61 b66 b67)) (br 89 b68 (br 87 b69 b70))))) (br 99 (br 133 (br 73 b71 b72) (br 141 (br 126 b73 b74) (br 85 (br 126 b75 (br 84 b76 b77)) (br 61 b78 b79)))) (br 89 (br 90 (br 87 b80 (br 75 b81 (br 81 b82 b83))) (br 132 (br 159 b84 b85) (br 146 b86 b87))) (br 124 (br 153 (br 55 b88 (br 62 b89 b90)) b91) (br 94 (br 77 (br 159 (br 90 b92 (br 62 b93 b94)) (br 169 b95 b96)) (br 85 (br 159 b97 (br 169 b98 (br 59 b99 b100))) (br 73 b101 (br 61 b102 b103)))) (br 134 (br 59 (br 153 b104 b105) (br 84 (br 77 b106 (br 95 b107 b108)) (br 74 b109 b110))) (br 144 (br 84 (br 146 b111 b112) b113) (br 90 b114 (br 62 b115 b116)))))))))))) (br 130 (br 104 (br 147 (br 85 (br 124 b117 (br 148 b118 b119)) (br 79 (br 92 b120 (br 148 b121 b122)) (br 82 b123 (br 88 (br 73 b124 b125) b126)))) (br 141 (br 79 (br 164 b127 b128) (br 82 b129 (br 85 b130 (br 88 b131 b132)))) (br 144 (br 105 b133 b134) (br 123 (br 79 b135 b136) b137)))) (br 124 (br 125 (br 147 (br 87 b138 b139) b140) (br 69 (br 167 b141 (br 160 b142 b143)) (br 62 (br 167 b144 b145) b146))) (br 144 (br 146 (br 92 b147 (br 156 (br 88 b148 b149) b150)) (br 125 (br 94 b151 b152) (br 90 (br 174 b153 (br 188 b154 b155)) b156))) (br 134 (br 141 (br 68 b157 (br 92 b158 (br 156 b159 b160))) b161) (br 99 (br 147 (br 159 b162 b163) (br 133 b164 (br 98 b165 b166))) (br 94 (br 164 (br 141 b167 b168) (br 159 (br 92 b169 (br 156 (br 90 b170 b171) b172)) (br 147 b173 b174))) (br 164 b175 (br 90 b176 b177)))))))) (br 124 (br 125 (br 147 (br 150 b178 (br 162 b179 (br 138 b180 (br 142 b181 b182)))) (br 138 (br 139 b183 (br 153 (br 159 b184 b185) b186)) b187)) (br 85 (br 153 (br 150 b188 (br 105 b189 (br 160 b190 b191))) (br 147 (br 160 (br 122 b192 (br 162 b193 b194)) (br 104 b195 b196)) (br 123 b197 (br 144 b198 b199)))) (br 105 (br 88 (br 104 b200 b201) (br 91 (br 133 b202 b203) (br 79 (br 94 b204 b205) b206))) (br 95 (br 104 b207 (br 139 b208 b209)) (br 75 (br 150 b210 b211) (br 138 b212 b213)))))) (br 94 (br 90 (br 68 (br 142 (br 126 b214 (br 56 (br 176 b215 b216) b217)) (br 160 (br 64 b218 (br 91 b219 (br 55 b220 b221))) (br 172 (br 61 b222 b223) (br 178 (br 156 (br 40 b224 b225) b226) (br 56 b227 b228))))) (br 84 (br 71 (br 103 b229 b230) (br 77 b231 b232)) (br 132 (br 80 b233 b234) (br 156 (br 44 (br 172 b235 b236) b237) b238)))) (br 105 (br 138 (br 92 b239 (br 68 (br 160 b240 (br 166 b241 b242)) (br 84 b243 b244))) (br 146 (br 92 (br 73 b245 (br 78 b246 b247)) (br 84 b248 (br 132 b249 b250))) (br 122 (br 144 b251 b252) (br 170 (br 66 b253 (br 50 (br 84 b254 (br 68 b255 b256)) (br 74 b257 b258))) (br 74 (br 178 b259 (br 186 b260 b261)) (br 66 (br 178 b262 b263) b264)))))) (br 125 (br 99 b265 (br 87 (br 68 (br 144 b266 b267) (br 92 b268 b269)) (br 75 (br 159 (br 126 b270 b271) (br 147 b272 (br 153 b273 b274))) (br 69 (br 159 b275 (br 153 b276 b277)) b278)))) (br 95 (br 84 (br 77 b279 b280) (br 132 (br 80 b281 (br 68 b282 b283)) (br 104 (br 141 b284 b285) (br 139 b286 (br 146 b287 (br 153 b288 b289)))))) (br 85 (br 160 (br 84 b290 (br 92 b291 b292)) (br 150 (br 84 b293 b294) (br 145 (br 70 b295 (br 84 b296 b297)) (br 132 b298 (br 141 b299 b300))))) (br 80 (br 155 (br 77 (br 146 b301 b302) (br 69 b303 b304)) (br 145 b305 (br 99 b306 b307))) (br 75 (br 150 (br 68 b308 (br 84 b309 b310)) (br 104 b311 (br 132 b312 b313))) (br 141 b314 (br 92 b315 b316))))))))) (br 88 (br 104 (br 105 (br 79 b317 (br 75 (br 127 b318 b319) (br 77 b320 (br 81 b321 b322)))) (br 75 (br 147 (br 145 b323 b324) (br 161 b325 (br 175 b326 (br 84 b327 b328)))) (br 85 b329 (br 90 (br 77 b330 (br 81 b331 b332)) (br 125 b333 b334))))) (br 90 (br 84 (br 77 (br 82 b335 b336) (br 71 (br 101 b337 b338) (br 68 b339 b340))) (br 99 (br 133 b341 (br 98 b342 b343)) (br 79 (br 144 b344 (br 134 b345 (br 129 (br 148 b346 b347) b348))) (br 64 (br 129 b349 b350) b351)))) (br 125 (br 99 (br 87 b352 (br 71 b353 b354)) (br 84 (br 159 (br 136 b355 (br 160 b356 b357)) (br 144 b358 b359)) (br 134 (br 59 b360 b361) b362))) (br 62 (br 105 (br 79 b363 (br 84 b364 (br 129 b365 b366))) (br 85 (br 99 b367 (br 84 b368 b369)) (br 80 b370 b371))) (br 132 (br 34 (br 105 b372 (br 85 b373 b374)) (br 27 (br 105 (br 79 b375 b376) (br 85 b377 (br 80 (br 145 b378 b379) b380))) (br 105 b381 (br 85 b382 b383)))) (br 139 (br 34 (br 105 b384 b385) (br 105 b386 b387)) (br 105 b388 (br 85 b389 b390)))))))) (br 82 (br 90 (br 148 (br 68 b391 (br 84 b392 b393)) (br 136 (br 84 b394 b395) (br 142 (br 68 b396 b397) (br 68 b398 b399)))) (br 125 (br 142 (br 84 b400 b401) (br 136 b402 (br 172 b403 b404))) (br 95 (br 104 (br 141 (br 150 b405 b406) (br 129 b407 b408)) (br 139 (br 141 b409 (br 129 b410 b411)) (br 146 (br 84 b412 b413) (br 48 b414 b415)))) (br 145 (br 104 b416 (br 139 b417 b418)) (br 150 (br 85 b419 b420) b421))))) (br 136 (br 85 (br 84 (br 58 (br 160 b422 b423) (br 70 b424 (br 46 b425 b426))) (br 104 (br 90 b427 b428) (br 92 (br 134 b429 b430) (br 72 (br 58 b431 b432) b433)))) (br 79 (br 90 (br 64 (br 145 b434 b435) (br 58 b436 b437)) (br 80 (br 64 b438 (br 46 b439 b440)) (br 105 b441 (br 95 (br 104 b442 b443) b444)))) (br 91 (br 70 (br 89 b445 (br 84 b446 b447)) (br 64 b448 (br 52 b449 b450))) (br 129 b451 (br 134 b452 (br 89 b453 b454)))))) (br 142 (br 64 (br 85 (br 143 b455 (br 164 b456 b457)) (br 91 b458 (br 90 b459 b460))) (br 70 (br 104 (br 91 b461 b462) (br 129 (br 91 b463 b464) (br 139 b465 (br 89 b466 b467)))) (br 52 (br 91 (br 105 b468 b469) (br 85 (br 84 b470 b471) (br 79 (br 80 b472 b473) b474))) (br 84 (br 160 b475 (br 148 b476 (br 28 b477 b478))) (br 68 b479 b480))))) (br 148 (br 70 (br 91 (br 129 (br 145 b481 b482) (br 104 b483 b484)) (br 85 (br 104 b485 b486) (br 79 (br 96 b487 (br 46 b488 b489)) b490))) (br 64 (br 85 (br 98 b491 (br 58 b492 (br 73 b493 b494))) (br 91 (br 105 b495 b496) (br 79 (br 90 b497 b498) b499))) (br 85 (br 84 b500 b501) (br 91 (br 90 b502 (br 105 b503 b504)) (br 90 b505 b506))))) (br 104 b507 (br 139 (br 91 b508 (br 85 b509 b510)) (br 129 (br 91 b511 b512) (br 89 b513 b514))))))))))))) (br 132 (br 88 (br 90 (br 104 (br 75 b515 (br 77 b516 (br 81 (br 159 b517 b518) b519))) (br 134 (br 77 b520 b521) (br 122 (br 99 b522 (br 64 b523 (br 84 b524 b525))) (br 146 (br 80 b526 (br 56 b527 (br 62 b528 b529))) (br 98 b530 (br 80 (br 158 b531 b532) b533)))))) (br 130 (br 104 (br 152 (br 73 b534 b535) (br 146 (br 75 b536 (br 145 b537 b538)) (br 149 b539 b540))) (br 99 (br 133 b541 (br 98 (br 73 b542 b543) (br 147 b544 b545))) (br 144 (br 133 b546 (br 163 b547 b548)) (br 81 (br 129 b549 (br 124 b550 b551)) (br 63 (br 149 (br 171 b552 b553) (br 129 b554 b555)) (br 54 (br 171 b556 (br 189 b557 b558)) (br 45 (br 171 (br 124 b559 b560) b561) (br 94 b562 (br 124 b563 b564))))))))) (br 122 (br 99 (br 125 b565 (br 100 b566 (br 150 b567 b568))) (br 63 (br 155 (br 79 b569 b570) (br 148 b571 b572)) (br 81 (br 155 b573 (br 85 b574 (br 125 b575 (br 100 b576 b577)))) (br 153 (br 75 (br 77 b578 b579) (br 87 (br 85 b580 b581) b582)) (br 144 b583 (br 45 (br 171 b584 b585) b586)))))) (br 146 (br 100 (br 129 b587 (br 136 b588 (br 150 b589 b590))) (br 150 (br 99 (br 70 b591 (br 75 b592 b593)) (br 104 b594 (br 134 b595 (br 127 b596 b597)))) (br 145 (br 99 (br 70 b598 b599) (br 153 b600 (br 81 b601 (br 63 b602 b603)))) (br 105 (br 79 b604 (br 104 b605 b606)) (br 125 (br 99 b607 b608) (br 80 (br 129 b609 b610) b611)))))) (br 98 (br 134 (br 85 (br 150 b612 b613) (br 105 b614 b615)) (br 150 (br 99 b616 b617) (br 158 (br 105 b618 b619) (br 142 b620 b621)))) (br 138 (br 134 (br 105 b622 (br 77 b623 b624)) (br 152 (br 148 b625 b626) (br 158 b627 (br 164 (br 86 b628 b629) b630)))) (br 170 (br 66 (br 134 b631 (br 150 b632 (br 142 b633 b634))) (br 50 (br 150 (br 104 b635 b636) (br 134 b637 (br 142 b638 b639))) (br 150 b640 b641))) (br 178 (br 66 (br 134 b642 b643) b644) (br 134 b645 (br 158 b646 b647)))))))))) (br 103 (br 92 (br 69 (br 125 (br 87 b648 b649) (br 130 b650 (br 100 (br 149 b651 b652) b653))) (br 73 (br 149 (br 45 (br 87 b654 b655) b656) (br 125 b657 b658)) (br 89 b659 (br 61 (br 75 b660 b661) b662)))) (br 80 (br 94 (br 146 (br 63 b663 b664) (br 122 b665 (br 158 b666 b667))) (br 84 (br 64 b668 (br 70 b669 (br 100 b670 b671))) (br 89 (br 64 (br 154 (br 155 b672 b673) (br 133 b674 (br 147 b675 b676))) (br 70 b677 (br 100 b678 b679))) (br 129 (br 69 b680 (br 81 b681 b682)) (br 79 (br 154 b683 b684) b685))))) (br 84 (br 146 (br 70 b686 (br 100 b687 b688)) (br 134 (br 90 b689 (br 100 b690 b691)) (br 98 b692 b693))) (br 96 (br 81 b694 (br 86 b695 (br 87 b696 b697))) (br 76 (br 90 b698 (br 95 b699 (br 100 b700 b701))) (br 100 (br 86 (br 89 b702 b703) b704) (br 64 b705 b706))))))) (br 123 (br 85 (br 80 (br 98 b707 (br 78 b708 (br 48 (br 154 b709 (br 149 b710 b711)) b712))) (br 92 (br 136 b713 (br 64 (br 73 b714 b715) (br 152 b716 b717))) (br 84 (br 98 b718 (br 134 b719 b720)) (br 76 (br 134 b721 (br 99 b722 b723)) (br 100 b724 b725))))) (br 79 (br 136 (br 155 b726 b727) (br 80 (br 149 (br 130 b728 (br 154 b729 (br 142 b730 b731))) (br 146 b732 b733)) (br 92 b734 (br 104 (br 94 b735 b736) (br 96 b737 (br 76 b738 b739)))))) (br 100 (br 134 b740 (br 152 (br 74 b741 (br 92 b742 b743)) (br 149 (br 92 b744 (br 86 b745 b746)) b747))) (br 94 (br 80 (br 146 (br 63 b748 b749) (br 149 b750 b751)) (br 92 b752 b753)) (br 90 (br 134 b754 b755) (br 80 b756 (br 87 b757 b758))))))) (br 133 (br 155 (br 99 (br 79 (br 152 b759 b760) (br 95 b761 (br 151 b762 b763))) (br 129 (br 79 (br 148 b764 b765) b766) (br 79 (br 136 b767 (br 171 (br 149 b768 b769) (br 122 b770 b771))) (br 63 b772 b773)))) (br 99 (br 151 (br 160 (br 152 b774 b775) b776) (br 163 (br 95 b777 b778) (br 147 (br 79 b779 b780) b781))) (br 87 (br 152 (br 187 (br 139 b782 b783) (br 37 b784 (br 163 b785 (br 151 b786 b787)))) (br 146 b788 (br 149 (br 92 (br 73 b789 b790) (br 85 b791 b792)) (br 137 (br 147 b793 b794) (br 125 b795 b796))))) (br 63 (br 148 b797 (br 78 (br 183 b798 b799) b800)) (br 79 (br 147 (br 105 b801 (br 75 b802 b803)) (br 167 b804 b805)) (br 95 b806 (br 151 (br 85 (br 73 b807 b808) b809) (br 167 b810 b811)))))))) (br 98 (br 76 (br 99 (br 80 b812 (br 136 b813 (br 152 b814 b815))) (br 124 (br 81 b816 b817) (br 79 (br 63 b818 (br 153 b819 (br 173 b820 b821))) (br 84 b822 (br 74 (br 129 b823 (br 149 b824 b825)) (br 69 b826 b827)))))) (br 85 (br 104 (br 124 b828 (br 136 (br 159 b829 b830) (br 130 b831 (br 142 b832 b833)))) (br 80 (br 70 b834 (br 52 (br 136 b835 b836) b837)) (br 84 (br 124 b838 b839) b840))) (br 79 (br 80 (br 70 b841 (br 52 (br 136 b842 b843) b844)) (br 96 (br 130 b845 (br 105 b846 b847)) (br 104 (br 90 b848 b849) (br 92 b850 b851)))) (br 104 (br 81 b852 b853) (br 96 b854 b855))))) (br 138 (br 63 (br 100 (br 134 b856 (br 99 b857 (br 127 b858 b859))) (br 94 (br 80 (br 127 b860 b861) b862) (br 79 b863 b864))) (br 73 (br 99 (br 84 b865 (br 70 b866 b867)) (br 81 (br 100 b868 (br 85 b869 b870)) (br 153 (br 92 (br 149 b871 b872) (br 80 b873 (br 84 (br 125 b874 b875) b876))) (br 171 (br 45 (br 147 b877 (br 87 b878 b879)) b880) (br 54 (br 180 b881 b882) (br 92 b883 b884)))))) (br 68 (br 94 (br 96 b885 (br 80 b886 b887)) (br 91 (br 124 b888 b889) (br 105 b890 b891))) (br 99 b892 (br 81 b893 (br 153 (br 45 b894 b895) (br 171 b896 b897))))))) (br 148 (br 73 (br 122 (br 159 b898 (br 147 b899 (br 151 b900 (br 139 b901 b902)))) (br 146 (br 159 (br 145 b903 b904) (br 149 b905 b906)) (br 152 (br 130 b907 (br 154 (br 70 b908 b909) b910)) (br 134 (br 154 b911 b912) (br 149 (br 130 (br 104 b913 b914) (br 154 b915 b916)) b917))))) (br 91 b918 (br 85 (br 84 b919 b920) (br 100 b921 (br 76 b922 b923))))) (br 146 (br 75 b924 (br 131 b925 b926)) (br 122 (br 94 b927 b928) (br 154 (br 134 b929 (br 149 b930 b931)) (br 170 b932 (br 178 (br 74 b933 b934) b935)))))))))))) (br 124 (br 125 (br 138 (br 159 (br 92 (br 73 (br 176 b936 b937) b938) (br 134 b939 (br 176 (br 86 b940 b941) (br 162 b942 (br 183 b943 b944))))) (br 147 (br 87 (br 164 b945 b946) (br 71 b947 b948)) (br 167 (br 99 b949 (br 87 b950 (br 105 b951 b952))) (br 139 b953 (br 153 (br 103 b954 b955) b956))))) (br 147 (br 133 (br 87 (br 92 b957 b958) b959) b960) (br 144 (br 133 b961 (br 103 b962 b963)) b964))) (br 104 (br 123 (br 130 (br 143 b965 (br 134 b966 b967)) (br 95 (br 82 b968 b969) (br 105 b970 b971))) (br 129 (br 95 (br 143 b972 b973) (br 105 b974 (br 130 b975 b976))) (br 147 (br 85 (br 143 b977 (br 133 b978 b979)) (br 130 (br 143 b980 b981) b982)) (br 126 (br 143 b983 b984) (br 88 b985 (br 133 b986 b987)))))) (br 160 (br 134 (br 123 (br 76 b988 (br 62 (br 85 b989 b990) (br 55 (br 85 b991 b992) b993))) (br 138 (br 153 (br 85 b994 b995) (br 139 b996 (br 69 b997 (br 62 b998 b999)))) (br 126 (br 98 b1000 b1001) b1002))) (br 122 (br 138 (br 85 b1003 (br 100 b1004 b1005)) (br 129 (br 133 b1006 b1007) (br 147 (br 133 (br 85 b1008 b1009) b1010) b1011))) (br 152 (br 98 (br 126 b1012 b1013) (br 92 (br 123 b1014 b1015) (br 68 b1016 (br 86 b1017 (br 126 b1018 (br 150 b1019 b1020)))))) (br 137 (br 123 b1021 (br 138 (br 69 b1022 (br 62 b1023 b1024)) (br 147 (br 85 b1025 b1026) b1027))) (br 143 (br 92 (br 138 b1028 b1029) (br 98 b1030 (br 86 b1031 b1032))) (br 98 b1033 (br 92 b1034 b1035))))))) (br 139 (br 105 (br 134 (br 150 b1036 b1037) (br 152 b1038 (br 149 b1039 b1040))) (br 100 (br 138 (br 134 b1041 (br 122 b1042 b1043)) (br 133 b1044 b1045)) (br 95 (br 129 (br 77 b1046 b1047) (br 99 b1048 (br 87 b1049 b1050))) (br 85 (br 150 b1051 (br 145 b1052 b1053)) (br 138 b1054 b1055))))) (br 153 (br 105 (br 134 (br 150 b1056 (br 123 b1057 b1058)) (br 131 b1059 (br 138 b1060 b1061))) (br 100 (br 69 (br 134 b1062 b1063) (br 62 b1064 (br 55 b1065 b1066))) (br 85 (br 150 b1067 (br 155 (br 136 b1068 b1069) b1070)) (br 145 (br 70 (br 138 b1071 b1072) b1073) b1074)))) (br 76 (br 181 (br 150 (br 105 b1075 (br 123 b1076 b1077)) (br 147 (br 130 b1078 b1079) (br 123 (br 130 b1080 b1081) (br 129 (br 130 b1082 b1083) b1084)))) (br 167 (br 105 b1085 (br 130 (br 123 b1086 b1087) b1088)) (br 130 (br 122 b1089 b1090) (br 150 b1091 (br 70 b1092 b1093))))) (br 69 (br 167 (br 130 (br 92 b1094 (br 72 b1095 (br 96 b1096 (br 64 b1097 b1098)))) (br 100 b1099 b1100)) (br 143 (br 130 b1101 b1102) (br 155 b1103 (br 130 b1104 b1105)))) (br 138 (br 149 (br 105 b1106 b1107) b1108) (br 150 b1109 (br 147 b1110 (br 123 b1111 b1112))))))))))) (br 126 (br 100 (br 160 (br 138 (br 134 (br 68 (br 164 b1113 b1114) (br 56 b1115 b1116)) (br 146 (br 73 b1117 b1118) (br 122 b1119 b1120))) (br 103 (br 134 (br 141 b1121 b1122) b1123) (br 133 (br 173 (br 68 b1124 b1125) b1126) b1127))) (br 144 (br 68 (br 125 b1128 (br 139 b1129 (br 153 b1130 b1131))) (br 103 (br 92 b1132 b1133) (br 73 (br 133 b1134 b1135) b1136))) (br 136 (br 134 (br 133 b1137 b1138) (br 122 b1139 (br 92 b1140 (br 86 b1141 b1142)))) (br 148 (br 155 b1143 (br 165 (br 146 b1144 b1145) b1146)) (br 80 (br 68 b1147 b1148) (br 72 b1149 (br 64 b1150 b1151))))))) (br 136 (br 125 (br 103 (br 159 b1152 b1153) (br 98 b1154 b1155)) (br 160 (br 76 (br 103 b1156 (br 98 b1157 b1158)) (br 84 b1159 (br 60 b1160 b1161))) (br 130 (br 104 b1162 (br 76 b1163 b1164)) (br 155 (br 98 (br 90 b1165 (br 80 (br 76 b1166 b1167) b1168)) (br 103 b1169 (br 123 (br 104 b1170 b1171) (br 133 (br 63 b1172 b1173) (br 148 b1174 b1175))))) (br 180 b1176 (br 92 b1177 b1178)))))) (br 104 (br 98 (br 130 (br 152 b1179 b1180) (br 142 b1181 b1182)) (br 123 (br 94 b1183 b1184) (br 133 (br 68 b1185 (br 73 b1186 b1187)) (br 68 (br 130 (br 152 b1188 b1189) (br 105 b1190 b1191)) (br 130 b1192 b1193))))) (br 96 (br 148 (br 130 b1194 (br 105 (br 134 b1195 (br 143 b1196 b1197)) (br 95 b1198 b1199))) (br 152 (br 76 (br 130 b1200 b1201) (br 125 b1202 (br 69 b1203 b1204))) (br 103 b1205 b1206))) (br 92 (br 152 (br 130 (br 146 b1207 (br 125 b1208 b1209)) (br 76 b1210 (br 94 b1211 b1212))) (br 148 (br 130 (br 146 b1213 b1214) (br 155 b1215 b1216)) (br 103 b1217 (br 73 b1218 b1219)))) (br 103 b1220 (br 133 b1221 (br 138 b1222 b1223)))))))) (br 130 (br 104 (br 123 (br 148 (br 76 b1224 (br 88 b1225 (br 82 (br 65 b1226 b1227) b1228))) (br 164 (br 88 b1229 (br 79 b1230 b1231)) (br 152 (br 76 b1232 b1233) (br 136 b1234 b1235)))) (br 148 (br 141 (br 88 b1236 b1237) (br 147 (br 73 b1238 (br 133 b1239 (br 88 b1240 b1241))) (br 129 (br 88 b1242 (br 91 b1243 b1244)) (br 144 (br 133 b1245 (br 73 b1246 b1247)) b1248)))) (br 133 (br 144 (br 92 b1249 b1250) (br 152 b1251 b1252)) (br 143 (br 141 (br 68 (br 164 b1253 b1254) b1255) (br 147 (br 92 b1256 b1257) (br 129 (br 77 b1258 b1259) (br 144 (br 105 b1260 b1261) b1262)))) (br 98 (br 168 b1263 (br 173 (br 141 b1264 b1265) b1266)) (br 164 b1267 (br 92 b1268 (br 180 b1269 b1270)))))))) (br 92 (br 144 (br 133 (br 146 b1271 (br 125 b1272 b1273)) (br 103 (br 91 b1274 (br 147 b1275 b1276)) (br 143 (br 68 b1277 b1278) (br 138 b1279 b1280)))) (br 138 (br 160 b1281 (br 125 b1282 (br 90 b1283 (br 69 (br 152 b1284 b1285) b1286)))) (br 123 (br 152 b1287 (br 148 b1288 b1289)) (br 129 (br 152 (br 76 b1290 b1291) (br 148 (br 146 b1292 (br 134 b1293 b1294)) b1295)) (br 147 (br 99 b1296 (br 94 b1297 (br 89 b1298 b1299))) b1300))))) (br 100 (br 146 (br 144 (br 133 (br 82 b1301 b1302) b1303) (br 129 b1304 b1305)) (br 134 (br 144 b1306 (br 123 b1307 b1308)) (br 152 b1309 (br 122 b1310 (br 86 b1311 b1312))))) (br 96 (br 76 (br 134 b1313 (br 98 b1314 (br 122 b1315 b1316))) (br 125 b1317 (br 69 (br 160 (br 68 b1318 b1319) (br 174 b1320 b1321)) b1322))) (br 88 (br 144 (br 146 (br 76 b1323 b1324) (br 125 b1325 (br 90 b1326 b1327))) (br 148 (br 146 (br 129 b1328 b1329) (br 76 b1330 (br 90 b1331 b1332))) (br 164 (br 141 b1333 b1334) b1335))) (br 76 (br 98 (br 99 b1336 b1337) (br 123 (br 134 b1338 b1339) b1340)) (br 148 b1341 (br 156 b1342 (br 164 b1343 b1344))))))))) (br 122 (br 100 (br 138 (br 160 (br 134 (br 133 b1345 (br 105 b1346 b1347)) (br 164 b1348 (br 139 (br 74 b1349 b1350) (br 129 b1351 b1352)))) (br 136 (br 164 b1353 b1354) (br 148 (br 146 b1355 b1356) (br 152 (br 134 b1357 b1358) b1359)))) (br 129 (br 148 (br 88 b1360 (br 133 b1361 b1362)) (br 152 b1363 (br 134 b1364 b1365))) (br 141 b1366 (br 147 (br 133 (br 152 b1367 b1368) b1369) b1370)))) (br 136 (br 138 (br 84 (br 125 b1371 (br 145 b1372 b1373)) (br 88 (br 125 b1374 b1375) b1376)) (br 141 (br 88 b1377 b1378) (br 147 (br 155 (br 103 b1379 (br 88 b1380 b1381)) (br 145 b1382 b1383)) (br 88 (br 125 b1384 b1385) (br 103 b1386 b1387))))) (br 104 (br 148 (br 88 b1388 (br 76 b1389 (br 70 b1390 b1391))) (br 88 (br 144 b1392 b1393) (br 94 (br 133 b1394 b1395) (br 76 b1396 b1397)))) (br 96 (br 144 (br 88 b1398 (br 94 b1399 b1400)) (br 152 (br 76 b1401 b1402) b1403)) (br 88 (br 144 (br 125 b1404 (br 90 (br 127 b1405 b1406) b1407)) (br 129 (br 90 b1408 b1409) (br 141 b1410 b1411))) (br 148 b1412 (br 94 b1413 b1414))))))) (br 123 (br 90 b1415 (br 105 (br 79 b1416 b1417) (br 95 (br 82 (br 150 b1418 b1419) b1420) b1421))) (br 129 (br 95 (br 82 b1422 b1423) (br 105 b1424 b1425)) (br 141 (br 98 (br 136 b1426 b1427) (br 88 (br 105 b1428 b1429) b1430)) (br 144 (br 133 b1431 (br 88 (br 105 b1432 (br 75 b1433 b1434)) (br 143 b1435 b1436))) (br 88 b1437 (br 82 b1438 b1439))))))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro r h108 hp hmid first second h3 h15
  apply OMA.W315FirstRed.closed_to 121 (by decide) [102] [106] (by decide) OMA.W315FirstRed.rb OMA.W315FirstRed.bb OMA.W315FirstRed.branchClosed r h108 hp hmid _ _ h3 h15
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    assumption
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    assumption
