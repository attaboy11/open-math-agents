import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1

/-!
# Green 14, the first red cell at 121

Michael Siebert developed the bit-mask propagation checker. The arbitrary-first-red
bridge is from minimumnz's PR 150123. The outer four-way partition is from
minimumnz's PR 149742. The compact search certificates for 121 and the verified
priority for progressions with three free cells are from this contribution.

An alleged counterexample extends by coloring the endpoint 217 blue. Every leaf
of the exhaustive split contains incompatible forced colors on this 218-cell board.
-/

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

end OMA.W315FirstRed


/-! Standalone min3 suffix inclusion check. -/
namespace OMA.W315FirstRed
def clashedLanes (N g active : Nat) (s : Nat × Nat) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.beq (Nat.land (diffuse 9 clashes) active) active

theorem clashedLanes_false {N g active j : Nat} (hN : N ≤ 218)
    (hj : j < 2^g) {c : Nat → Bool} {s : Nat × Nat} (hs : StateOk N g j c s)
    (ha : Bit active (512*j)) (hc : clashedLanes N g active s = true) : False := by
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have heq : Nat.land (diffuse 9 clashes) active = active := Nat.beq_eq.mp hc
  rw [←heq] at ha
  obtain ⟨i,hi,h⟩ := (diffuse_bit 9 clashes (512*j)).mp (bit_and.mp ha).1
  have h512 : i<512 := by simpa using hi
  obtain ⟨hrb,hm⟩ := bit_and.mp h
  obtain ⟨hr,hb⟩ := bit_and.mp hrb
  have hiN : i<N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj h512).mp hm)
  have htrue := hs.1 i hiN hr
  have hfalse := hs.2.1 i hiN hb
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse


private def carry3 (a b c : Nat) : Nat × Nat :=
  let x := Nat.xor a b
  (Nat.xor x c, Nat.lor (Nat.land a b) (Nat.land x c))

private def span15 (M d r : Nat) : Nat :=
  let r2 := Nat.lor r (shL1 M d r)
  let r4 := Nat.lor r2 (shL1 M (2*d) r2)
  let r8 := Nat.lor r4 (shL1 M (4*d) r4)
  let r7 := Nat.lor r4 (shL1 M (3*d) r4)
  Nat.lor r8 (shL1 M (8*d) r7)

/-- At each possible start, sum the 15 unknown indicators in four bitplanes,
retaining progressions entirely contained in unknown-or-blue positions. -/
def twoThreeAt (M u b d : Nat) : Nat × Nat :=
  let allowed := Nat.lor u b
  let ok2 := Nat.land allowed (shR1 M d allowed)
  let ok4 := Nat.land ok2 (shR1 M (2*d) ok2)
  let ok8 := Nat.land ok4 (shR1 M (4*d) ok4)
  let ok7 := Nat.land ok4 (shR1 M (3*d) ok4)
  let ok15 := Nat.land ok8 (shR1 M (8*d) ok7)
  let u0 := u
  let u1 := shR1 M (1*d) u
  let u2 := shR1 M (2*d) u
  let u3 := shR1 M (3*d) u
  let u4 := shR1 M (4*d) u
  let u5 := shR1 M (5*d) u
  let u6 := shR1 M (6*d) u
  let u7 := shR1 M (7*d) u
  let u8 := shR1 M (8*d) u
  let u9 := shR1 M (9*d) u
  let u10 := shR1 M (10*d) u
  let u11 := shR1 M (11*d) u
  let u12 := shR1 M (12*d) u
  let u13 := shR1 M (13*d) u
  let u14 := shR1 M (14*d) u
  let s0 := carry3 u0 u1 u2
  let s1 := carry3 u3 u4 u5
  let s2 := carry3 u6 u7 u8
  let s3 := carry3 u9 u10 u11
  let s4 := carry3 u12 u13 u14
  let s5 := carry3 s0.1 s1.1 s2.1
  let s6 := carry3 s3.1 s4.1 s5.1
  let s7 := carry3 s0.2 s1.2 s2.2
  let s8 := carry3 s3.2 s4.2 s5.2
  let s9 := carry3 s6.2 s7.1 s8.1
  let s10 := carry3 s7.2 s8.2 s9.2
  let mid := Nat.land ok15 (Nat.land s9.1 (Nat.xor M (Nat.lor s10.1 s10.2)))
  let p2 := Nat.land mid (Nat.xor M s6.1)
  let p3 := Nat.land mid s6.1
  (Nat.land u (span15 M d p2), Nat.land u (span15 M d p3))

private def gatherTwoThree (M u b : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, acc => acc
  | d+1, acc =>
    let p := twoThreeAt M u b (d+1)
    gatherTwoThree M u b d (Nat.lor acc.1 p.1, Nat.lor acc.2 p.2)

private def preferLane (g M a b : Nat) : Nat :=
  let starts := Nat.land (diffuse 8 a) (tiles g 1)
  let occupied := Nat.sub (Nat.shiftLeft starts 218) starts
  Nat.lor a (Nat.land b (Nat.xor M occupied))

def pickMin3 (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let p := gatherTwoThree M u s.2 15 (0,0)
  firstPerLane g M (Nat.land (preferLane g M p.1 (preferLane g M p.2 u)) M)

private theorem pickMin3_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMin3 g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  have hM : M < 2^(512*2^g) := tiles_bound g (low_lt_512 hN)
  have hsub : ∀ k, Bit (pickMin3 g M s) k → Bit M k :=
    fun k h => (bit_and.mp (firstPerLane_sub (M:=M) h)).2
  refine ⟨fun j x hj hn hx hb => masked_M N g hN j x hj hn hx (hsub _ hb),
    lt_of_le_of_lt (le_of_sub_bits hsub) hM, ?_⟩
  intro j y z hj hy hz h1 h2
  exact firstPerLane_uniq (M:=M) (by omega) (land_lt_of_lt hM) hj hy hz h1 h2

def splitMin3 (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMin3 g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitMin3_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitMin3 g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitMin3]
  set M := tiles g (low N)
  set mask := pickMin3 g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMin3_props hN s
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

/-- Avoid paying for the rest of a propagation budget after all active lanes
clash or a complete step reproduces the same pair of masks. -/
def adaptRound (N g active : Nat) : Nat → (Nat × Nat) → Nat × Nat
  | 0, s => s
  | k+1, s =>
    if clashedLanes N g active s then s else
    let t := step (tiles g (low N)) s
    if Nat.beq t.1 s.1 && Nat.beq t.2 s.2 then s else adaptRound N g active k t

private theorem adaptRound_sound {N g j active : Nat} (hN : N ≤ 218) (hj : j < 2^g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s) :
    StateOk N g j c (adaptRound N g active k s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    rw [adaptRound]
    split
    · exact hs
    · dsimp only
      split
      · exact hs
      · exact ih _ (step_sound hN hj hn hs)




private def noLanes : Block := ⟨0,0,0,0⟩

private def appendLanes (l r : Block) : Block :=
  let off := 512*l.size
  ⟨l.size+r.size,joinBits off l.red r.red,joinBits off l.blue r.blue,0⟩

/-- A balanced stable filter. An empty half is discarded without inspecting
its children. Only the lowest 2^g lane positions belong to this input. -/
def packLive : Nat → Nat → Nat → Nat → Block
  | 0, live, red, blue =>
    if live=0 then noLanes else ⟨1,Nat.land red (low 512),Nat.land blue (low 512),0⟩
  | g+1, live, red, blue =>
    if live=0 then noLanes else
    let off := 512*2^g
    let l := packLive g (Nat.land live (low off)) red blue
    let r := packLive g (Nat.shiftRight live off) (Nat.shiftRight red off) (Nat.shiftRight blue off)
    appendLanes l r

private theorem append_left {N j : Nat} (hN : N≤218) {c : Nat → Bool} {l r : Block} (hj : j<l.size)
    (fr : Fact N c true j l.red) (fb : Fact N c false j l.blue) :
    ∃ k<(appendLanes l r).size, Fact N c true k (appendLanes l r).red ∧ Fact N c false k (appendLanes l r).blue := by
  refine ⟨j, by change j<l.size+r.size; omega, ?_, ?_⟩
  · intro x hx hh
    exact fr x hx ((join_lo (by omega : 512*j+x<512*l.size)).mp hh)
  · intro x hx hh
    exact fb x hx ((join_lo (by omega : 512*j+x<512*l.size)).mp hh)

private theorem append_right {N j : Nat} {c : Nat → Bool} {l r : Block} (hj : j<r.size)
    (fr : Fact N c true j r.red) (fb : Fact N c false j r.blue) :
    ∃ k<(appendLanes l r).size, Fact N c true k (appendLanes l r).red ∧ Fact N c false k (appendLanes l r).blue := by
  refine ⟨l.size+j, by change l.size+j<l.size+r.size; omega, ?_, ?_⟩
  · intro x hx hh
    have h := (join_hi (by omega : 512*l.size≤512*(l.size+j)+x)).mp hh
    rw [show 512*(l.size+j)+x-512*l.size=512*j+x by omega] at h
    exact fr x hx h
  · intro x hx hh
    have h := (join_hi (by omega : 512*l.size≤512*(l.size+j)+x)).mp hh
    rw [show 512*(l.size+j)+x-512*l.size=512*j+x by omega] at h
    exact fb x hx h

/-- Every selected input lane has a packed representative with sound facts. -/
theorem packLive_cover {N : Nat} (hN : N≤218) {c : Nat → Bool} (g : Nat) {j live red blue : Nat}
    (hj : j<2^g) (ha : Bit live (512*j)) (fr : Fact N c true j red) (fb : Fact N c false j blue) :
    let p := packLive g live red blue
    ∃ k<p.size, Fact N c true k p.red ∧ Fact N c false k p.blue := by
  dsimp only
  induction g generalizing j live red blue with
  | zero =>
    have h0 : j=0 := by simpa using hj
    have hn : live≠0 := by rintro rfl; simp [Bit] at ha
    subst j
    rw [packLive,if_neg hn]
    exact ⟨0,by change 0<1; decide,fact_and_left fr,fact_and_left fb⟩
  | succ g ih =>
    have hn : live≠0 := by rintro rfl; simp [Bit] at ha
    rw [packLive,if_neg hn]
    by_cases lh : j<2^g
    · have hl : Bit (Nat.land live (low (512*2^g))) (512*j) := bit_and.mpr ⟨ha,bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hr,hb⟩ := ih lh hl fr fb
      exact append_left hN hk hr hb
    · let k := j-2^g
      have heq : j=2^g+k := by dsimp [k]; omega
      have hk : k<2^g := by rw [Nat.pow_succ] at hj; omega
      have ha' : Bit (Nat.shiftRight live (512*2^g)) (512*k) := by
        apply bit_down.mpr
        rwa [show 512*k + 512*2^g = 512*j by omega]
      have shiftFact (v : Bool) (m : Nat) (s : Fact N c v j m) :
          Fact N c v k (Nat.shiftRight m (512*2^g)) := by
        intro x hx hb
        apply s x hx
        have h := bit_down.mp hb
        change Bit m (512*k+x+512*2^g) at h
        change Bit m (512*j+x)
        rwa [show 512*j+x = 512*k+x+512*2^g by omega]
      obtain ⟨i,hi,hr,hb⟩ := ih hk ha' (shiftFact _ _ fr) (shiftFact _ _ fb)
      exact append_right hi hr hb

private def liveLanes (N g active : Nat) (s : Nat × Nat) : Nat :=
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.xor active (Nat.land active (diffuse 9 clashes))

private theorem liveLanes_bit {N g a j : Nat} (hN : N≤218) (hj : j<2^g) {c : Nat → Bool}
    {s : Nat × Nat} (hs : StateOk N g j c s) (ha : Bit a (512*j)) :
    Bit (liveLanes N g a s) (512*j) := by
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have clear : ¬ Bit (diffuse 9 clashes) (512*j) := by
    intro bad
    obtain ⟨x,hx,h⟩ := (diffuse_bit 9 clashes (512*j)).mp bad
    obtain ⟨both,board⟩ := bit_and.mp h
    obtain ⟨hr,hb⟩ := bit_and.mp both
    have hx' : x < 512 := by simpa using hx
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx').mp board)
    exact Bool.noConfusion ((hs.1 x hxN hr).symm.trans (hs.2.1 x hxN hb))
  change (Nat.xor a (Nat.land a (diffuse 9 clashes))).testBit (512*j) = true
  rw [testBit_xor', testBit_land', show a.testBit (512*j)=true from ha,
    show (diffuse 9 clashes).testBit (512*j)=false from Bool.eq_false_iff.mpr clear]
  rfl

private def logCeil (n : Nat) : Nat := if n≤1 then 0 else (n-1).log2+1

def compactSuffix (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => clashedLanes N g active s
  | r::rs, g, active, s =>
    let p := packLive g (liveLanes N g active s) s.1 s.2
    if p.size=0 then true else
    let k := logCeil p.size
    if Nat.ble p.size (Nat.shiftLeft 1 k) then
      let M := tiles k (low N)
      let a := Nat.land (tiles k 1) (low (512*p.size))
      let nextA := Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 512 k))
      let split := splitMin3 k M (Nat.land p.red M,Nat.land p.blue M)
      compactSuffix N rs (k+1) nextA (adaptRound N (k+1) nextA r split)
    else false

private theorem compactAdvance_sound {N g j active : Nat} (hN : N ≤ 218) (hj : j < 2^g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s) :
    StateOk N g j c (adaptRound N g active k s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    rw [adaptRound]
    split
    · exact hs
    · dsimp only
      split
      · exact hs
      · exact ih _ (step_sound hN hj hn hs)

private theorem compactSuffix_false {N : Nat} (hN : N≤218) {c : Nat → Bool} (hn : ¬ Goal N c)
    (rs : List Nat) {g j active : Nat} {s : Nat × Nat} (hj : j<2^g)
    (ha : Bit active (512*j)) (hs : StateOk N g j c s)
    (hc : compactSuffix N rs g active s=true) : False := by
  induction rs generalizing g j active s with
  | nil => exact clashedLanes_false hN hj hs ha hc
  | cons r rs ih =>
    let p := packLive g (liveLanes N g active s) s.1 s.2
    obtain ⟨j', hj', fr,fb⟩ := packLive_cover hN g hj (liveLanes_bit hN hj hs ha) hs.1 hs.2.1
    have hjs : j'<p.size := hj'
    have hnz : p.size≠0 := by omega
    let k := logCeil p.size
    rw [compactSuffix] at hc
    change (if p.size=0 then true else if Nat.ble p.size (Nat.shiftLeft 1 k) then _ else false) = true at hc
    rw [if_neg hnz] at hc
    by_cases bound : Nat.ble p.size (Nat.shiftLeft 1 k)=true
    · rw [if_pos bound] at hc
      have hp : p.size≤2^k := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp bound
      have hjk : j'<2^k := lt_of_lt_of_le hjs hp
      let M := tiles k (low N)
      have hM : M<2^(512*2^k) := tiles_bound k (low_lt_512 hN)
      have hs' : StateOk N k j' c (Nat.land p.red M,Nat.land p.blue M) :=
        ⟨fact_and_left fr,fact_and_left fb,masked_and_M hN,masked_and_M hN,
         land_lt_of_lt hM,land_lt_of_lt hM⟩
      let a := Nat.land (tiles k 1) (low (512*p.size))
      have ha' : Bit a (512*j') := by
        apply bit_and.mpr
        refine ⟨(tile_bit k (m:=1) (j:=j') (x:=0) (Nat.one_lt_two_pow (n:=512) (by decide)) hjk (by decide : 0 < 512)).mpr
          (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
        omega
      obtain ⟨j'', hrel,hj'',hnew⟩ :=
        splitMin3_sound hN hjk hs' hs'.2.2.1 hs'.2.2.2.1 hs'.2.2.2.2.1 hs'.2.2.2.2.2
      apply ih hj'' _ (compactAdvance_sound hN hj'' hn r _ hnew) hc
      rw [tiles_shift_eq]
      exact active_step hrel ha'
    · simp only [bound,if_false,Bool.false_eq_true] at hc

def rejectCompact (N g first : Nat) (rounds : List Nat) (height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height+1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let active := Nat.land (tiles g 1) (low (512*z.size))
    compactSuffix N rounds g active (adaptRound N g active first (Nat.land z.red M, Nat.land z.blue M))
  else false

theorem rejectCompact_sound {N : Nat} (hN : N ≤ 218) {g first h code : Nat} {rounds : List Nat}
    {s : Nat × Nat} (hc : rejectCompact N g first rounds h code s = true) : ClosedState N s := by
  intro c hn fr fb
  unfold rejectCompact at hc
  dsimp only at hc
  let z := collect (h+1) code s
  by_cases bound : Nat.ble z.size (Nat.shiftLeft 1 g) = true
  · change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
    rw [if_pos bound] at hc
    have hz : z.size ≤ 2^g := by
      simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp bound
    obtain ⟨_,j,hj,hfr,hfb⟩ := collect_cover hN (h+1) code s fr fb
    have hjz : j<z.size := hj
    have hjg : j<2^g := lt_of_lt_of_le hjz hz
    let M := tiles g (low N)
    have hM : M<2^(512*2^g) := tiles_bound g (low_lt_512 hN)
    have hs : StateOk N g j c (Nat.land z.red M, Nat.land z.blue M) :=
      ⟨fact_and_left hfr, fact_and_left hfb, masked_and_M hN, masked_and_M hN,
       land_lt_of_lt hM, land_lt_of_lt hM⟩
    apply compactSuffix_false hN hn rounds hjg _ (compactAdvance_sound hN hjg hn first _ hs) hc
    change Bit (Nat.land (tiles g 1) (low (512*z.size))) (512*j)
    apply bit_and.mpr
    refine ⟨(tile_bit g (m:=1) (j:=j) (x:=0) (Nat.one_lt_two_pow (n:=512) (by decide)) hjg (by decide : 0 < 512)).mpr
      (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  · change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
    simp only [bound, if_false, Bool.false_eq_true] at hc

theorem kcompact (g first : Nat) (rounds : List Nat) (h code : Nat) {s : Nat × Nat}
    (hc : rejectCompact 218 g first rounds h code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectCompact_sound (by decide) hc

end OMA.W315FirstRed



namespace OMA.W315FirstRed

def rootR121 : Nat := 1 <<< 121
def rootB121 : Nat := (1 <<< 217) ||| (((1 <<< 13) - 1) <<< 108)

theorem target121_of_closed (h : ClosedState 218 (rootR121, rootB121)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro r h108 hp hmid h3 h15
  apply closed_to 121 (by decide) [] [] (by decide) (r_init := rootR121)
    (b_init := rootB121) _ _ h r h108 hp hmid (by simp) (by simp) h3 h15
  · dsimp only [Bit]
    decide +kernel
  · dsimp only [Bit]
    decide +kernel

end OMA.W315FirstRed



namespace OMA.W315FirstRed

private theorem u (g h c : Nat) {s : Nat × Nat}
    (hpass : rejectCompact 218 g 3 [2,2,2,2,2,5] h c s = true := by decide +kernel) : ClosedState 218 s :=
  rejectCompact_sound (by decide) hpass

set_option maxHeartbeats 0 in
private theorem b0 : ClosedState 218 (0x1102000420000000000000000000000000, 0x2000000000000000000000001fff000000000000000000000000000) :=
(br 105
(u 7 10 0x90ccc5fa9f2b0f792856ecf31908ab9dcc791bfc81921988a5c866a17ebd31e662b663abe57071fe246af8188f5e8b163858abc45562c74fc9c4b8a73993608158a9c3dd4e6fa7858a6cc77f89929c205729b15a975f8869dcc71624c532515222e52e81578910fa891fe1767791ac53f17)
(br 90
(br 147
(br 154
(br 170
(u 5 7 0xf744c3469648e427bc74648a7688ab44bf48383592ed1227022249a9d)
(u 6 8 0x1677ba5e5cc59aad5f89d04978a7b1e26fb06ba7a422bf4953e272312f35d214582d93a895e85c59f673ec59d9e8f6897b2ac67c4d674b))
(u 7 12 0x149293411239ca522f444d26836d0b2908895e9a36522e6396668d54c297a31c63dc448d12bda08c7132b306a3eaf6931512f8c9f65656527e566432fa5c9419a892c843a647f926892c4da1622478d45c0c97b1c33512b3a48b316299899a8c8e420ca991593eac46192e35a257a5ccad2466b48433eb2aaac433cffa5a1da23ed4b19ab31f625e895992f69059d2ea3072924bd335464323296a0cfd031d))
(br 123
(u 6 8 0x1fb2109b68935409291fb2164d543f8974d92b7e89725753132cf9ad04868928e3692e686475297e868b3e6b4b)
(br 99
(u 6 10 0x97c647fd04919334be320999a9fb410bea8c66fe4b097c650e46562488b124496465412868c9fb231ada43f9fa41d173fc8ecbe335303fc8e7efb)
(u 7 11 0xd129c95a069714e42d194b8bb90bb3a1c438815fa5e7ecf1238185e9164669697166af979353f44c92e7f2069b9fb5c6b840c34b357897a9d76ff1a24d84bd6749485038c8b317f031168192f532e45d89981b3e6b070a79984e936d72aa47afe0652c8f2dea5a9c40afd7613a4888158da4b95789b25ea72bc6897a40afd2f17))))
(br 99
(br 140
(u 6 8 0x274474c247497d34da2fd3aa509f368b33ed5a2fd2f4e897aacbf52a245f8a75e85fa0438a5d3a25eb33ec43d0d5a990bf20d3a2acbf15a40a0cda494ad3f497d34f2b1)
(br 125
(u 5 7 0x3fc0fd44b364609f3fc8e273f0795691529f358999a1fc7907f91aad6327)
(u 6 9 0x24c9a98a3fa644d4e25445f3fa2444e6a44cfe910488d497a7e779a9fa21733216aca6b3faaafc9f94349ce26289d2648913193a44fe1e4195222e8d749cf3213352e2c67fa7f3507f9fbf57f23)))
(br 87
(u 7 11 0x6f4d4869dc37a7c3b893d7448667314f84d9fa793352f2309740890a5d3206d1f9028358c644788f434ee09b988cd47c5c4dc3502bf29a3e9fa1855a2b452bf43898a6d0e22642c8773ea74c64da062e2435d0c2ad1363f87f3ba744c92e1fc7bb153a6d8187d3f4ad598ae89b569024b9e47e9416284c9dcb99a9b61ac9)
(u 7 9 0x7e8352aa779aafc25c568a562a2e2e24e7f8187f3f5a2c917a7d8a55f89b2acfb136bf5c83b97af748cfb58b344bd9e4bc7f839078c84bcbc3447993bfdf613a2752f0714e4850eff117a2a427ebdd922950d0d647a1a42c9b8ba04588931368120e874eb444d82aa76327ea7d7ebb)))))

set_option maxHeartbeats 0 in
private theorem b1 : ClosedState 218 (0x1002000420010000000000000000000000, 0x2000000000000000000000101fff000000000000000000000000000) :=
(br 105
(br 134
(u 7 12 0x27c99afc8a821d4abf92c4654a6163cbc2954e48ca55f852dad234f84ad19a9a952357c5c48cbba88a548e5218e53ab4bf99c3c5f8c99892f8a8a721d0f2625cafd4af72464c491aeea217f317b8871fcb514ac78abfc919419595121ef74a66e14e3f9312050ef729715163a6ca65e18f0f14953cbc4d90ebf03b40abe6707)
(br 131
(u 6 9 0xfb1f7192ce5e4fa7dc94969452572db6a3240e4ac52564ce2e18e238fa71466435515a4ccd64547326779267553e9f74915363a564ce424ce2f31)
(br 140
(u 5 7 0x1319bafd0f22aff12fad92f858a5998a58ab1c9898a29aa58596948c96cc66717)
(u 6 9 0x4c6ba49e92c724e1fdeea98bf3de5622aff0fe5fbde06127a4972a506d4a8bf3e8f756cc6420ef4f4ac5287948ab49186d52a5452a468aa627d0ff3b9f65652f93a258f25))))
(br 90
(br 104
(u 6 10 0xf77fa1c116559f53a49d26c70874e8fb49840dee4b5a536bf0928d6863595386a9c154819f87d9f64649d253ed1211d63c2c2046b63ccc20506f752a3c4782a9027d4e895a3d4a22d4ecf)
(u 7 11 0x1b58e5e90485a4f4917a11ecd54867aa696136bd0fb63aa6ca89047a0447aa63a0a547aa447b1e5a23d7a22d030a547aa485a668ab1ce223a36c0c939f6c70e64d9516baf5131909b08f54847aa4537308ca3d526b2a22568f54899a3e328132814aa947916052aa4ca8f26c7f7314a22e0e6b15e29d1607b1947a04e30d))
(br 100
(u 7 10 0x4acc45f91ed110f53a0613196b1447b4412a732454e0e67b106a547c35eea90baa0eff4382bbdd1e0be3da04952463da0ed15faec3d5192062e35c929f4c58187109a7ebd41c44d1b65a7eb155211ea922c3dd162a45373047bdcee2a48b1f87ea2c48aa4535d0ee36836b147154cc41ec6d99a061aaf)
(br 95
(br 99
(br 140
(u 5 7 0x274552624bd4b0b0818d6d27d8712b50d30ccc3891315)
(u 6 9 0xf527efb2764bcf7928ac97492a04930fb3ec8ea27f246435ee0f30d94bf44ada27a95f43d3714b2f929392ec3d91236a4c43ad20f6aa96a96630b))
(br 93
(u 6 9 0xe23ecdd071ee83a547aa3243d2a46503171237a89bc2c9b92a3303099bf53e1ec8941d260fa551e5365b43e9364f3fd3ad12a24d8951e4a8a66858c87d255fb0d)
(u 5 7 0x20ed149426da331098c34ee41c46617172670d408859b47e83098e16a541d2aaf)))
(br 85
(br 145
(u 6 9 0xff0743d3e6bb344a8ad8a6ba8295b0a22fca53398abc54a320e3273f4a99491949e661f4af62856a440be9956b344fdf63b931939f4fec7)
(br 73
(u 5 10 0x495eea90869b5eecd0438935123325334219664f9786d24eb324b073f93f2cd072261ec7)
(u 6 9 0x575eea911e4fb3445e62af22a152912560e44b1c07936d742258ead9f8f725a8cb1e2a039c9d5a4ccd6c72be0e06d7bb346baa48aa0eaf1198a84e9fc3f9b44897e0e59b1c9759)))
(br 65
(u 7 10 0x4950f06bc660643deea908f27e1ecd2428b822ee6773d507869253d5031ef2b8287fd5c91a5ed713386c1c20667178cabc7a891b164a2472920e91c54aca47337d8184fb12e66a9126495fe91b161e4c457c8c54d6c4bd1f15083a06fa41d15ac97791cce32c7)
(br 60
(u 7 11 0xf72cc7aa32cf18e9313749d9e6b8a8cbd3749d8f2324a33d158cbfc0fed76681fea2ff20e9bb3d7603fc8d775127f0b10d9194b29125ac88f27e473363bec5491341eaa0a996cfca0c5c3899f217a92108954cfe4a1769f274a96887f1ea68bf457b14bc8773d507389a2a98682f4ada8aec52c5c41d764cd8e5cc8157c36330f)
(u 6 8 0x8f1278384f90f517f8859533767aec21d66538999b43daa53e14a732444fe168a95999aa51e27d5921627f5999a04ff292aec8cfec7))))))))

set_option maxHeartbeats 0 in
private theorem b2 : ClosedState 218 (0x1002000520000000000000000000000000, 0x2000000000000000000000101fff000010000000000000000000000) :=
(br 123
(br 90
(u 7 10 0x2ce5b4a7aac9ca292d59cd626ea5cd4fa177451f27fa1c4c9a96d20b793e94528b6d09d96e7579479054b6864b4812b497aacac358871514a55a4713659aa8972064b92c4d8d4b910e3f92f4bc9e864b4bd24e9d47c943a89ac949bc86a226d030a5a1cbc24552a59fe530d)
(u 7 9 0x1cc85a94ad1072f464a554e25d5abb040a6e4a878bb0fead6484ba0e42cb4cd6628113641d26bb0719a9361dd5b40e16a55fa742946f6188f20c49422e5f0d61a5e1e33c2e95a2b41fd364bb0cdb2582829c9739ab42454e0eb0d4bb0d92a9))
(br 93
(br 95
(u 6 7 0x2624a53e952324cdfa17536b9025a1c93112814bad44d4fa33d0725d264753341d0e233511373311267c2d029d)
(br 75
(u 6 9 0x21d6a4eb1c52d0e1fe421c47f97c1c4bcd64ed273ca0b0f043a6b073f93610f0793ca4464979c45a95a7f639274642d67e2553e7f838bfcec48c9e1f3310e87919978259367921e6e10f3759e4ecf)
(u 7 10 0x63cbc54cdc2455a11367a4d52122b92a4954f82a59f3731cdefb19e7f93324eff31ccf7d8274f6c733cad85f998ac9f6a29f879e42751e126a910e9d6387b20483a1d4e034a1cfe9312741d26a920e43a759eb5083a44950f683a754ec9)))
(br 99
(u 7 10 0xab14a90a0ab52d230afc9389749ce24852f3f9529d135398ab48927528b525a82aa52649c51087aae425fd545290e48cb49a91393ad53b290895588924ca75a891568499cc55a4552156911567d16a55a1d3a2428990eb521e0ee4393c6f97aac488da09f5d4e5034eafd4b0b)
(u 7 11 0xa742c43c975c8fb25d86cf09767c0c8384bda4fb5f88792c8bda483d4d275390710ebf25e5fa4c1530799812e1b7f87a4ea794829606bf85829e668b0a5275662ce7322d4f0f20f030d6aa839d9ca5a43554987f11941d2bb2a2d66595510b623965a5c952b47c9c458bf21e7e2a519978bf119bba1e6e11f2510f2b93a5d9eb5))))

set_option maxHeartbeats 0 in
private theorem b3 : ClosedState 218 (0x1002000420000001000000000000000000, 0x2000000000000000000000101fff100010000000000000000000000) :=
(br 123
(br 134
(br 100
(u 6 8 0x1d52aab18a41d4ebb2d49a9fa0ca8b033989dd8aaf12db09530da7798883d8d2f4a97930a95a0f4125a94d84e208238d0452d84caa9)
(u 7 12 0x1299087538aa42420eb594d4e2a9a083a865a8aa66eab15e2bcf2558af04f9fa2e3baa52f0f0af3fafc4984baf5565390f3fc908e26f12ba0a5a32a3d5212e654b48392e795696917e790b88a55b2d2d229d8a59415b534e6e2b0cb4c26552b4c4283fd4cb9549371f4712e4721373e8e24b2e4ea31c4994a5ca2c90a6e294e2a99496106a5cd2ca19539ad062ab5))
(br 146
(br 150
(u 5 9 0x2765869b6b0d3a6bfc53559478a6ab28f50ee298a2411371a18976b93b53662ad052c0da6c5)
(u 6 9 0xb51525a58e0e47f26d7e252ad2242b6a24752d6b370652d55233d699a8bd2874d90c3c1f69a2d3038e8792d57a2d4a69e55ad3))
(u 6 8 0x25aad2e4c5135559933125a535155c8b5112bfa48a0b258a31ca912a42d8ebf13ac998c4c474b59936d5c9151f469d9cd7a4864db43e5934d4b6620a54d63ad309faa50396b258b07)))
(br 98
(u 6 9 0x52cbd13639e408732a7d76282950dea0c4d8efb14e3c8c714a9f43891ae298c943da4652c34b0a8299a53074ab4c21a9553886a9d7607b0d1b51325a29e1a955488b52d1321d5ec9)
(br 134
(br 93
(br 168
(u 5 5 0x45c27c1c83a968704f838350fe4f87c849b93e408eebf)
(u 6 10 0x1ad3113e4aa5cb08fd34ef23d5072feca6129612f61979d41de6e4fc566869acdd8e52d5b27e954be2e31cb0db4a6b4cfd4d61e4d44be829fdb60f292da20f4b13f4becf414c66a17f2f45e8715))
(br 138
(u 5 5 0xc714b5787163a9c41d6a41d5e44c9fafca1cbd8e7f)
(u 6 9 0x123b0994f53f4a88648cad330a94698b56385fb1ca5a265fc5c26f519089b34d7f070975ed5231e8631ea5564c969cbc2fc956989725f0754c3d4f29)))
(br 152
(u 7 11 0xfe27c85a553a12abf0fac953890a5d9eaf17a4555a2f417e9d4490b3edf4a21355fc56821394557f0b96b1c7e92d52a52484b49932f25abf85b4c2b52e5f83e81aa247d7d8bf7adf4a212a97a5cd315a4e852274a2bfa0890b4c971f227f0b63a2ebf9684a9749d1f592bb)
(br 146
(br 144
(u 5 7 0xbb21f0b19e0bb3ed34735112d545766792d49ca1c3e16611073fa166786326d769d)
(u 7 13 0x41e5e5faeccf2ca43c679f32fbcc2c54aca0b515b2d978c75faee662ed3733cc743e168923a2d25acdd5b2924e1f6ad96c545797616a6322a7f63a74af9331f715939296988918e819ac8ac4c955484dd7f03226878bf9b9492fb4d97b1e176105e9e69640cc716a649745497a326062d58e6b0af8198e42cbb5e9e65e0815d9a7032f46452f3f93785b1d7f51))
(br 122
(u 7 11 0x17e50e1f2115e34d4a7e891d0493a2f4b22ebf12f215d856902af141388fec74eccca2a5a4e8654b5124e497a272db092fa8c2c898979090f57b3c27ccf04bd9cf95fc5cb39f7075d92329425453732b49757841ca55597e9d01eda52d9a94aad6385c5611e89356cb55329)
(u 6 9 0xab2d4948c78ac4c2fc94a2b1363bec12ea7afdf64a55119e1f57741838b53ec85a2b1319e5dc1ec2b9054ad59e0fb07152fb5d87dc2d2a2d411d1caeea22fe2b07031e82b58ac4d5b49)))))))

set_option maxHeartbeats 0 in
private theorem b4 : ClosedState 218 (0x1002000420000000010000000000000000, 0x2000000000000000000000101fff100010001000000000000000000) :=
(br 123
(u 7 11 0x82896d862654490935476a35583ab425d6a8991d5260eb91922f2536a32149e0e274c1895bcafe2731044da52d5f9318283da96895a844afcb57c85ac2c9b5c95116aad135879318294b5aa25532510f4c5215495f152d3308c94c45a953410ee67895be4cf25697a0e34ea2bc4b9213caa44d8febf0ad5491d07a4ecf3214ad72d3135388cf2b5525c9f21291d4952b3aad6a30d)
(br 133
(br 152
(u 6 10 0x1050777d9ea6b97ecd07da32978799e21ef945d7ebb14e22f51232895fb4c2a4879d45c95261bc866aa453c5ea22fca93253aaf0d30fa44a5c44971415354eafd3208966a5d52c7)
(br 144
(u 5 8 0x64c4c2755182a4e29b2f18e2bcef4387c9499951495354b4545534d9793b25aa6d0e1f19)
(u 7 10 0xa91178c84baa6f26124a7a8b38c919549929d18e5d99a17f194956a1324bad5721751319f05335528903ba6b277a882cbc63cdd0f9288bafc40e6f0522f2f8cd44598fb6b97e698bf3ec1859e87c95195d8cd19e6bcbd5217f1325af524e87c94818a6cbe2f195783ed5a17f3743d2f92897e3d598ca6425df6898d397aa58f61)))
(br 153
(br 78
(u 5 10 0x7a84b49f214142fafe327115e2b56a7f15a4ab244152e25d1220c6b9e55a15e831ae7da5deaa9)
(u 7 10 0xb92644c8723a912b516a908b92b4f2464fb82aa4a898e4b4af12736ab5a62bc7ead5f210d3aad59223c465793082e8ad27d547aa3ea3210378855a479fb0554a9c91a3a938449fc9b2a64a0af328af56857b4c974dc5c30aa2bf868c743c87cdd272469889badc5e324b53121b412622e497a42a9268a930de4668a93e55a24721172bf86d446996a4b8cd4b4b95fa260ebb))
(br 103
(u 6 9 0x1030f2af083c653246572bb16a25e423583ac64308eab92b4f24951982aa410ebf25d3216d0f3f5722e55e0730d3e44861ab95a82b56a2e8ad3ccbc4b8878956b211038cc155351)
(br 140
(u 5 8 0xad829054be3a2bc732190f31d1725f07bda64978ad90a0aa910d5fa5e3f642b9)
(u 6 9 0x48c5cc9c554c93e84866b554c55a4c4908030f1667d8fa5b12eb55cc1c4d8fe54831936c93e881c14a94485f96d0f2d573250b527f21838fd2d62e2b63fc843fafe1f0d))))))

set_option maxHeartbeats 0 in
private theorem b5 : ClosedState 218 (0x1002000420000000000100000000000000, 0x2000000000000000000000101fff100010001010000000000000000) :=
(br 84
(br 123
(u 7 12 0xab3244cd93310ad5a8c5087d066b315599313090d555a5c88ed449a993416293507756b26630715e5552d27e1f24b12e5daca6b415592f25e8f3fda64a425d848ad045caa667d456a1852913b90a3a1575594d4416b3b9089fdac9fd66520ef3f96d853112630d593fec24d60f418795927f6520e52ca4399634bd860ba36e144d57d0425856ccea62527f2530f3bcc5930d)
(br 102
(u 5 8 0x9649bd43d55e126f5638fb6bc2c18efbb097231c4be5aa892f3fe827f8692d4166315)
(br 144
(br 103
(u 5 6 0xaf0df0510d4589a94ad41332343e1a18457a763297)
(u 6 9 0xd32d41274b9346153855a0af51534195654d274bc653b3311714d9d94da1c3e330b04f95e87c1eaa5c882ab4fd4b5ea06b0f29c838b987a4e1b29))
(br 168
(u 5 9 0x9d26aad2334d18a5dc347a864c5e322c28c9ea9d2b4f23ed192ecbc2754940e3305)
(br 152
(u 5 7 0x32499a534b1a64658e193294a90d6c5572ecbc4550b55885abd93130ff958732bd8f05)
(br 160
(u 7 11 0x63cad2a0d76d20e5f0d0732bd2a2db0d97c1c48d2f3ca0a13a7ec6425e5f0db2b3ca4a32868af20e3161b6723283d652a4641765d3a919b28ad62c365e82ccc4f94b44d054994b415133794b15b13918a5a2625e5f0d64ca483a322bc49b5e1a08555cf2126352ec365e828bb0e6c72be2715)
(u 7 10 0xfd5368a45e5b3305d1fead459f3151ea43e1b291553265210f86ca69642ca991930a4f3325b29aca5425b076292d7a92d8c92d33c96ccc5657d96c542772dac90f64ca61a22a4ed348cc744569a316921877b94c3762474fb25af54644565aa494b94c36af2f0fb25ac985856ad62a31c86a0eb513b86c3e5313)))))))
(br 92
(br 123
(u 5 8 0xc921a2830d36c0c49890a56771b6d664be41ea8a6b926435fe435928b)
(u 6 8 0x2fc97115448b322d9eb5132498d785b3427c992469767abc20ef9434ee26497598cf2bc3ca5e66a42974584852e5f984551e53ebb))
(br 100
(u 6 9 0x40d4a3b92aab14e4bd2ead12a21a79185514c54abb0a7368629b55102790ec536cc54a116610a78a98a6d56abc2ce3208b8ad061ab5)
(br 76
(br 90
(u 6 8 0x11341c94935a882687a9d90d54899f7610cf4551642c8e88756b3d661155dab490a6a9d63c6419ac733cf7a88bb33e5250ca19599ad047bd462b0d)
(br 78
(u 6 10 0x63aac63afc464f25f9312668aae319639ee6d0aab14f5466821769f2167b8dac798cd412e898269691ecd60f551554b47a82cc55a2bcbb7a93331c4baee3321)
(br 102
(u 5 7 0x5fa54c721b511ea25482b1e630b292988a8aae1af72c231e620ff56bec0f45163aae1b15)
(u 7 11 0x9745aec8284d9688ac64a4a6290cb55a1042acfe4b93c7da1e1ac718a8c852914f94849a8e93118f4318f6112a90e4c2555e63d5d5a1943d464af2ee1a610bb628c51365a19eaf12a25ea61fc94c849ebb1763e58ac756856b14af18e31d2e0d4a893e1ebb869e43dd1556898c2c56bdc21b4120b615690598c558e33c7b99f6510d7b99f5121a29ccf8cc555e6d))))
(u 4 7 0xbf5d9fa66a94c503cbed8e3ed9aad)))))

set_option maxHeartbeats 0 in
private theorem b6 : ClosedState 218 (0x1002000420000000000000000000000000, 0x2000000000000000000000101fff100010001010100000000000000) :=
(br 48
(br 152
(br 84
(u 7 10 0x419d48ca64948cd26887c1482f50833aae46981fcda8f5587fc14f741b144189d0d366a647a44c4cc863231d2b1332182ab43352d415f22d6919fe2d0e64519a5da0852ce419a5d379fe52dc45f4ba52d54a2890de18aab91863aac6ba0c398d26f498cd4652d528d33ddfe95)
(br 76
(u 6 8 0x21621aad3fb34858feaf0f98290b1fd2e5faec4487f4a9052168ac655a2ad8ac70579346d968956697a4b5194155ad3)
(u 5 8 0x1233f9a6bd156c52948590b12ac55782952a4fafc238fd2aa5d762acaf12a23c9745a95a6b9)))
(br 144
(br 84
(br 140
(u 4 7 0x29c9d91a0f3321e43e9b0b0f22b52ecf)
(u 6 10 0x1660f552e43690b29af74a98d5442cc423d8574d56c9487883ccd4e34cc95d88f2f2a8a5c43ec34d1564bcfca8c1dee2b456a5d9f0d1a634d05998fd4b4d341652f5))
(u 6 12 0x10d4649d1a657ab456a1a7a9253d50d2c90d1a6f52164e87b25d2742cd39490da8ab6c2274adc2ccf21a6355156aee329919e10d4bb4dee0ad92c2c7abf42655a17e8725d4ad315156c6576b9))
(br 168
(u 7 10 0x574da7cb241b4bd568f910592af58a8c96118ec52965fc661a990793dcbf8686d3e50d5785ecbc49afc116a586bdda63f4d366ae441eaa41cfb5c8fb0f78ec1d8a1e5052aab910536ab4644f2336aa82a264a21e2765e79335057a93343ccd21e43c5e4ae6ef78690d0d65362e31e572f067c9cff81c1632a9)
(br 84
(u 7 11 0x732b61a8da592243de0eb923a1962a27efb44d5a3ec4a8c97bc1d8b611863995e2576b48d724a483ccd5b550f7564ca564b21ee652085d44ccd29a9b8c32bd92f736913161328932c972f7172cd3a8594cac89043354d454cb610e65796499a1eb93c9372cd330b349ca453537b59fef74ac3497965678951932f4166620b034362b19)
(u 6 12 0xbb4fb145793ac91ea3d411556d845986d0cfe3d5a610ebb1568295ac762895115579770d8ca648c821d2aaf628f712ead2bda6b9)))))
(br 144
(br 32
(u 7 11 0x4c48caed2a9d0bb4a81cd941cd452942ae45d8cd8590d7b8cd4349a2b42f4ca4950d3e8e4435ee435764da8866bd41fe870d94931262ad3d53a990cf3c85cc2c5c93f1ec9786bdc49d4e46616435ee12f192e59e4db2856bdc5ab3c5d99e5c9ea392167b9764da88f51764999f0d948999ef25267190c99892733e4aad105948ab24e9799bd53aa9)
(u 7 13 0x2ed0a324f2b90669b55a1ee5d9f4722330b3dc790dab91f49a991614c8850fa991fa869e573290a53290d13b313e8ab34c4eaed2a29d0b3dc8686785725b08cd9886d8c9343ed442870db0ca418f313ea75321ee26d9442ca426829ea6595514a4eef70d64bb3e1a650599994e5dbd43dc8590d7b936ca2aca9a4e7b4e96114f0d94a555251))
(br 152
(br 40
(br 84
(u 7 10 0x33464bdc13a418299af52e43f8851fcba3262611ed314a2766aab07747b25ee1fc36a3c36a0e0ac521e1a58e0fe9d2eca794852b1c4b98e53c3e161af23324629be66165a0cd4ff12f368fe87b25ee9505d9693a44d055e9131ff053ddfa20cd325d9a89)
(u 7 12 0x3145ad2342af45992a4eb2431c2099282aecfa2f441d5d3eabc2cd5d3e97a86aed0a42c4a8fa26bdc7bd443ec54da04558e7d5589a9f55e7f22449d3e52aed9a17a31ccd9aa241fc5f88266cd58e7d18ec54ea644483eaecaa09562abcda2ec4fa259ab9))
(u 7 11 0x3345e8a442d5b2d4144eb241cd8e1f5760faaf12d4661a5eaed0a1f43d0ad4487b2d1f30566841519639146396463af53a9908513a9529a89b8837ab44a964698894b9742a17434d8a6d1e885a2acd0ad1befa7fbde5a18e4a8bb2f44e321fec722a44d2487be47acae0a13a1fcba9507b4e9a45791318a8f7b9b592a9))
(u 7 12 0x669124eccd297aa3226c29d765a9fe1a2ec852758a991a65d8af368f72ed9a26d6ab90891d5ee33d1514d97a2682a24958c8b52eccf06fb59fef75c91326ef71158999a534a8a53377b9943aae45d9350f6ff7ba561a4bcf72be4f896a67632cc7bcdcdf6b2e6556ba35cd4979ee4660aff0af26eba35c8d8aa9))))

set_option maxHeartbeats 0 in
private theorem b7 : ClosedState 218 (0x1006000480000000000000000000000000, 0x2000000000000000000000001fff020000000000000000000000000) :=
(br 105
(br 92
(u 6 9 0x23cbf18a47c1c3160e49d362354ef908f3ed2e41d5e40447a3293a045fa4536bd12b668c12474197c341aca7ad95d23d0d83845c8c94c366e554b29ac9389b4ba3c9bc365721)
(br 83
(u 5 9 0x2955a20ac762a449912125b2b4f8459ad2114a912258e485277c81dcbc852261ac1)
(u 6 11 0x95a8ca52bc16b23d7b279584cabe0e19abd0915ea8ca59ba6c2457a12f375182448197c0c9b9229f52afc6686d20e7717e3caf41c89b919029f4c82b65f4064690a4a23e4ebd12b90a0a51b1d22ad)))
(br 95
(u 7 12 0x13f27cb32442357a4eb444cc26e473f4b84fcbc4fcdd3f518436f61a2a59f8ad96d3e8313e932724ba8e1e18b2346606c11515698226d722e4ad06146a8d32cd0f9434ee12f3f10f9d82acd667072a248e4226498a466b374f90751c83919a3a656611a4dd36b9136b1092e0c9e236da1e48d48a75a2bb)
(br 125
(u 7 11 0x14f0515753ac6668b10658a270f0fd464ba828a721a9b58a5c24640ccc4cd2ebd4d843a664ad3f4ba6d725684ec3d66cd1198299a14753a0cb3898790ba408a3a9d16970970ad25e765d206b23f4c5a3a0d62c70777c97a226916389f5c830d05310f2b15993322699d1c4ce1a48d7b37123b392344e8e2f66f3f4d82451a4e9632922658c8da2bb)
(br 130
(u 7 12 0x3e55e6390f25ec7ada9c12ebd40d6224f312071960826d7ab108398a9292a455ed70b95e9f210b5393697242836084e54f0b63811d315e8474c5a29b5dcdc93a923167e4bd2949df20fabb68897b14bb0df0b63c4c10b21ecf3f233475d98e51c93204791726f93acc5c90b49d6214ea313751a0c8ca4e49d334da5d8210ac109fa6e4640ac49890b26dae22d8a91166b95789389351d8a91031a3ac58f2b)
(br 135
(u 7 10 0x18ac133456b1c21697609211214bd450b638a3090ced8e970acced8e42d5e83ada9c628af0b990aeccd468a5cd507071a253831d8a830c7358f6345768dad8bb0f6345768d27e4ed8e83a3c4c0c2c7336b63344654e5ca4b67068aee8f1311320a4266d6d1a1fa486335b15e9d9762ee8eadc4cf2b3)
(br 140
(u 7 11 0x12f9a84f1e68e39147599bd5e26c246a39be4eb35da641672f368f248576b90b3a594b14628cb145ccd036080c36f4e6ae2ce972f11a6096347578c114730a06b163a0c1dcc79781deaeaf31ca0c9c5c8a72669b608a763d1e562bc42d2b52e5e256a72c68ec16b8538bd6b9334db04162bd4daec588b153b1e6e97)
(u 7 12 0x4bc4beb6d721a85a4f3709f866d1e675f4da6a85853d1e4f2b14e5984dae59a2972b1728b19a488992472a9b578770d70723c89ab634921a2a6c4d60e146909a490c0c7f93acd7624e23c4fd823457647127609773103bac61a689335ebf537370bd0b15eabc409a22c57ac14db5c0cdb6cfd3615f2f9acad2f23)))))))

set_option maxHeartbeats 0 in
private theorem b8 : ClosedState 218 (0x1006000400800000000000000000000000, 0x2000000000000000000000001fff0a0000000000000000000000000) :=
(br 93
(br 139
(br 145
(u 6 11 0x29f0f0fd14e55a349b6887f4fd2a4dcef472c64c57d249411790cec735b399b0128623d9a179b4c6c4ad2d63b3ca44d9a226d2b33)
(br 154
(u 6 10 0xb32949508d4f8614aae43251a4e8972aa9b8cece1928d276a287b446693e59d0f59a64428874e89d0cece2bd4f878612759ac10874f8d12549f12a33b387b26ec727c4b83a77a8857d0ca8d3e1e91)
(u 7 12 0x85cb412ec69fcc440583374cc1229794a5a08dc193c6512a9198832a645b51a48be442922c137dac256664cc13d6b4ad9d7d248256630b4ce1e4a5f21ecb91373ba46a2a5066c0551988959982792f631e4cd54652c925a9ba620de8d135517c84bac444e166283e9452126e6b46a458e598850c155a449d18a5c8734ea35a2434b32323b2630b4fd2b47)))
(br 131
(u 7 12 0x26b331674744c4dc2c52a7f0c23cb1c544c2544cd59c769fccc2568ea6aa29186ca451ebea89a64044eb446893b6388d4fa466b251514995110d4992d52d0e52405512deb5b1f339a87f234a184fb3a7e9513646ace8f2125224286921b393c59e426321b034a84eb144ea35a228662d1d664844cc9e9143d3f23)
(br 155
(u 7 10 0x1265894a61246c918ab3903948b123691a8c34a195db387d23e061634704f5b6472986a54539220ee9321d82234934352e18c879dd3f3d8ab0772f92e9327e7b09b4b8f68d91b44489330913f94fafc6d0b3d9391630d4b95f2c413abe9152b1c9aa1e53462cfcf6174934b88dc05336083dac499b04a6a529aa454a0dc489fa90c046291e484832929e56cbe4dcce469f)
(u 7 10 0xa7c6d1327691898a5af914ed1276c785853d8e4d6cf1b15f2526a5d67721a8810f679aa7c5392ed127e868d19ab1e6615c27d9c46a173f0a759c9e9fb4449896544689324d43acc4689d688fd1c5620d249dad5148b1c435825889d688bdd0e4231c58956d11730d0ae49be6d648525a89de8f0f))))
(br 133
(br 99
(u 7 11 0x1033345750327697978cd25e7e113aea0666cbd3fbd91c4b8c14a8d14684bc3d22206d1304519563da443624463650b12952613af93049a8f992986ba1f32f14b378199a1627b1aea1a4c275824886b9ed639114e51d952e5d13a2559225ac52541935d4b4daa509eb694e9d688518c2952758224b0f11351cfc24c7b529565dd1351cdd2339)
(br 139
(u 6 9 0x244d104f81830d2cfe40d462cc1f52a40975654bb044d487a67313fb34b9a2627f31ad8910c6ca44c8ca9232297cfe635b296b2d0cba21e56e97350832b6a3878cd8dcc69eaf)
(u 7 11 0x20699a36af0f9236772cd5f4706d988774fd2e688af34df207f5155e51d2ca5a331b5992525c82d9e072f167a587c93c778d91b9fa06344b48cd51be503c88699dc51cfc92c0e9e1a67712951cfd039ccdc9684ab066a0b2cc53249523355e89aa5ac16893719b31179309394ecb5f30f)))
(br 98
(br 96
(br 163
(u 5 6 0x10f2bcf90a53fb445789d87acc184935287314b394895d4e53ac7)
(u 6 10 0x5a49125efd2aa8ca74244a51358b945919f6ba7e9394c4639f34118e51cd53a48d0f2bb1796d6c274a5688912758e10d42bec39a8c429853f33))
(u 7 9 0x988b32f6029917a9122e24646d11f22f497a1e9f40d22d312624d4a469621dc8ba361ee46bd48abc5594e3c8a3309394e92d274615287d103499e5621ec46ebb311270711b81a7251c4b6f35baea9522c7))
(br 128
(u 7 12 0x4fe468dcdc60636a5cbc09135876ce2e491a891b2fc5c207351559aa334d3693526b194e8a5a8cada96971555162f1b7eb0451e3640d474fe4648d51125a586f91cd60e0ee9faf503236b397839a469d04dc0d4bbeaa27f8babc1ad7245c4dc0d92cd1039b91997a2e0973fc5cf61fd193f55626efd25f198db1c4c63648435af50391881c8e0ed3)
(br 148
(br 88
(u 4 6 0x1fa9515a3e93a3ec6113a71a19fac7)
(u 6 10 0xaf13248b4c185925bd3948b1c1667ccbd075785c9859a3e44c87727d2337207076984ed1b46b244694a9163a4c4c66a7e87ca06af206c74895511b6d4b5a29d))
(br 153
(u 7 10 0x5793d3914a4a9227324268895608d112a34d1940b06f24d0bd578c92458f511822730d1d87d15e6098f0d3d8d309f86b041ceb6465359db1cd60a6de61e232c197c35f6611356695e0615e883a6e06af272c748903137170fd465472106a256d20b31951cd582055946aa5665ac117d46a6ac768a747d8c23ed02184b6bed2a26c5c8c2950b94daf55e3ec40ea27f2063267b4bc658eb1)
(u 6 9 0x3f48ba043b9671dd3f86a2e95232b304dc35023f50d137174a89b5eabc25cba39925237513f8388aa978c86125e7325dfac7)))))))

set_option maxHeartbeats 0 in
private theorem b9 : ClosedState 218 (0x1006000c00000000000000000000000000, 0x2000000000000000000000001fff0a0800000000000000000000000) :=
(br 87
(br 100
(u 6 10 0x244518369f2a399a9c7c8f924c3a9765e1f2ad8289b26456e627513192a4e9366c2c091add2cf28289151b142053519b1719b0346c0451e1a638cd435020eb0d33552b1)
(br 130
(u 5 7 0xfec7136bd091a468ec509162ca44e63695863c968e3e65e2732b49495cc64f0b)
(u 6 10 0x9d2c499a16c113654a66809334057a274b1668cd146c546c8c0bd91ac451962c14184eac44064216d62c14bc642555258891ac57a27448d3aa90e2a08a991ac59a0a991ac58aab)))
(br 99
(br 85
(u 6 10 0x669053369e6f20eac8b5c9cde2a4899aa7c51c962e8b164856cef631f283c9d264d45d0927ca4d121753e12ca683998d1c68cd453962c92784eb448598aa924e9114193a24df2f)
(u 7 11 0x4ac95ccd2925f0b21625f1b4192f4ac58846d265f0b4bc648c8fe9492746d8a23c51c9393d7c2c5272f85c1416625f3949aa43fab61680847d9ca315f85c144ae520d68d85cbd4e25f1b0e254cacafa5e47c2d62c908f2a61615b0528d8a564a324ea3c154e12f593245251f4728c466668da0d62fb))
(br 96
(u 7 11 0x1fd670b21625e8592fa3c6d030be378fe1468b4fcce328325e10d51ccd6229ca362a1604f9fe672313ea38aca7e671b41826e66a9127398fea737bec3f84d9fc45cfea7998b10feb307fa7a5ea7858a740c52d239face02c925e0fe9b9f81bd364faa44d8a3254834fac4af91922e5ea79984be964be37190b397a7e4fc8e0257c93cbe1697)
(br 102
(u 6 9 0x12680aac55a1680af44983fb261627e8d12ac980acc3f903418a37d82ccfe9b28d920e71b28d562668f0b69994650d2790cbc93a7c2a5464cc7f4dcfd2eb1)
(u 5 7 0xc5192b3186538c9948c332616262896284bc8d190b13fb2606a9)))))

set_option maxHeartbeats 0 in
private theorem b10 : ClosedState 218 (0x1006000408000000000000000000000000, 0x2000000000000000000000001fff8a0800000000000000000000000) :=
(br 83
(br 100
(u 7 12 0x13387aa423d5248830c2c30ccd2946dd4af88f464c19389bc2c3e51b3387d9c11e6d5486d1f5230510b579014a69e87c4c24eab46e9e344a5ad8ad8087ec341c51a6d236234d6a99489706d47aa435a943ea5a912b67ca628d85cbc1fd0b268859d455ca5220d24d266754a552134859d5012de5b50b49e5e2a69f2936a54574c220f6f2175d398fd42d2e08e3ece6a7a04959383ac3552b1)
(br 135
(u 7 13 0x29454a4c82a5e589355650548577511277d92f4eeb61bc60974a9ce412a2bba8da899bc2cac840df5591352b87ca62a92448cb04df67518558d75b9785669ef982854a0c86a5d63330a9d3e0a5748cd9cadcbd05858a90711a4235591346a457641448983136284c4e6ab0e621a96995528305fada5d6347)
(br 151
(br 85
(u 5 6 0x12a690ba890932aac44e85d4488b52b0498a1a91)
(u 6 9 0x15b09cb04a941899a16c1216a914ab14bc643792e2a51a4dc6f25c25e1681c78859befa0e6972363faf683a3c1414aad20e4b54ac548885e0485a3c96ca5522b73342d82d3))
(br 147
(br 125
(u 5 7 0x1bc7cd1c58839d1e0a44d05b7a3cc78a5b7a7c2ce6f519622043dd1e0b5f)
(u 6 8 0x51cbecdc95d7c1038f51e0a8d0a3cac5ddbd1e17685cdc28cd647caebe97040d9d4690a0ad30a3c4c820ff21af8a3c4c244c1a3c169e4d53eab))
(br 155
(u 6 10 0x1630a541e565d9137d9170bb55c4c92becff6f03f30e66b183d9743d88c3d9565f1f690a0ac33f851a4282b0cdf5f0fa469a644d5618b1b82d3c14a09a9830cdf0534cc24cd29469334a5f69f)
(u 4 5 0x12144ca3a6a242979692144e3317))))))
(br 89
(br 135
(u 6 8 0x41aa420a0e12aba9068ebb058927a0c4e8e51ca516293adb1407b9897eb650c329434ff061b4f7314a8d12be4b0b)
(br 151
(u 6 8 0x4048087f58aac628adaae522ac9785cb42a293a4e5224d47628648636511d3985c1454883628549bcab25e164e444a5e0319)
(u 7 10 0x113649f7291416494f9689aa576f12b58d3e33171434b90744d564ed477d85da5c9d8312268efb1921bd2e0df477ddbd1e3255e2ec226c52c5f655d1c44d56255137dca69f2710b40449d63412172d648a4aec95a4f2912637b148992f0b8282a68eb1151a4a0ebb14a44cdec5256262955264e040a24cb2d89c2df73f)))
(br 98
(u 7 13 0x4f55cbc939bc97a7eaf0c197a7e15221d572f41427c6f15243ad95999a8c49ac66e8310b979059590f13154b4c3da627cc166e8f1a61013b9e4809ad56126ab58c1c9f86f26ea5087183279b8bb304bf6727f595184eb0449cdf3f8295951ca558bec41835cbc478d14691b41d1e1e3e4c182852a2c9fa8c4feb69f7d89696254c1c275a2f91372b72d68a24858a9ad88313a5fa3b055713)
(br 86
(u 7 11 0x55a4482aa420d020f255c9d220de7b13e8354ccc9892b1133747891898b79fc890fe47c9c44d1e4a5133fcfc4e9130f7dc2c1126f5489713590c1c17d571320a22626fb48aeca083c9ada634c44e8647c65124c47d1a685a3c7f12f238e623e9e6b64c0441e1e294a39edf628c23cf652a2d921ec890ff075587f465064643fd1c4a64e85838d0d0b466b21c47d9fe8e5d0c23ca94ae92a86b252eb1)
(br 125
(u 5 7 0x30d4a5490f55c2c5493a49d0b51c4ba0f294aaec49e6242c87d1e5a174a532652b1)
(u 6 11 0xbf0722677162830b199858c1e5220d132530755cb4255564b447c2c83aed5212d4992e899dc831528f58b244783eac65689c144be0e41c47a27475893341d135d9254de170f))))))

set_option maxHeartbeats 0 in
private theorem b11 : ClosedState 218 (0x1006000400000000000000000000000000, 0x2000000000000000000000001fff8a8800000000000000000000000) :=
(br 93
(br 131
(br 135
(br 163
(u 6 10 0x4c5f286c8c11ea99f891226d19ac94162a9accb42356650c7f15e8d4b8792a4d32345491ab316b9292ad111ab9478d32354f21)
(u 5 8 0x14128b234b5f24b61a504aca96d19accc58821e9735928b915da5cd64351))
(br 144
(u 6 9 0x15f2e65eabe8f0d69f24ea1abc56e6a4a547a193550c80a532791a5c548fe3493a2be8f24e9f68aac54547478a38d463e869993d5ed3)
(br 63
(u 6 11 0x4ccc3ada23cc53444a52789a9e6e4a53351e5aab24ad313fac93f92a4efb096d64cd52e4a52c25566cd938cd26b4b8bb241824d603594a94b236262cd9a26d6323)
(u 7 11 0x948be9522e1e5665445e9a301af8c99fa3c1e56634d2aaf1f62c693dfd5f91a7c44d1e44d5e2bc9256457d2d132dd1448e8e3ee5226d6214e3babc91935326a215325a3a3e9622e4faacc989a4426c5f9f8870bd4db34b115659da695579232478f2ce63c3f45a068bdbc2ad168186e52d234f4fd1e2b2ab2b24c49158bed3f33))))
(br 135
(br 83
(u 7 12 0x13129498b2489c8c7d89aab29528e9e45cd19bc2c49efaac93156446cd4c9519258293756e43511a2ac8fb564aca82c795b57d9d2a4ecade3d4682ccc7c9a22b77d3ee9626afb18268d646985791c714b8756486146d9d2a4de0a43493be42367292b44268673589848d1b13263370ee54a3269d6e4347)
(u 7 10 0x1231ec1277ca3c77a3c4c858871e6a20651850ec9121208a221cc28d0a9909e68eb320a899430c544bec5cacea245c49cdc4d64e4d4a543bee669f1724cda212ab9057a3a66d1a184d53eb90b1a3b45f650c24c8257d442352a42d2708d25e2c825783311a4d4cd1d6697))
(br 139
(u 7 11 0x2944d966154b79ae27230de972862deadc8e26ab09704fe974791c4d1e30491a5d134d94b1525cc8c48ece97226c959abc25a6a2cc893794a59c49e9ea32b72114f57e9653d5fb194728f7d2b6df139183f95f5b16f3f8c347cdd2e09fadc84a79350ff4fa594f28f5f938459fc23b7c4d562b6a788fb3a8c4392a256c616687bed2c59abe4789157c4d92a7)
(u 6 7 0x20b211674f17a81a42304971822f52e4b4d87f3f451e0a91c85674319248e02282f9486523f455c868f13))))
(br 105
(u 7 10 0x3e4628c54dd0c808f96294f2b09b92f7da7d8a127a68c196be446c95b395b97c34609374c5274b5f30b0c14be1a237674152f7cb154f0f1215c8b92b47f09b5c895a552156a3c5c97a11e49ae52aaf8082ad732f10e26e5eaf6290d52ca5a547c860c8e1a1930d948324daf925a8690d43aa58b2f1524357260c854f07)
(u 6 10 0xa51573514642c988649572f86ccd82a70a73046294ea98c8b3404898ba1c61ac509795a9d92af12e81862b255f0714e13154abd8a14360accaf1f69ba9e170f)))

set_option maxHeartbeats 0 in
private theorem b12 : ClosedState 218 (0x1002000c00008000000000000000000000, 0x2000000000000000000000005fff020000000000000000000000000) :=
(br 100
(br 128
(br 134
(u 4 5 0xfd11ac52b65589917e8da5cd4609669b)
(u 6 9 0x3f4cd27e7d1464d8c14541b69e5adcd17172463f4919f64252e6a1fcb28ae939facc5887d3f5324eb1c12d468589f93591d6c38966368ef4b3d87d234cd45892b353703))
(br 134
(br 88
(u 5 6 0x11f474cc3bb144186149aa4a98abccd47408ee9b)
(u 6 10 0xfd5b48dab641e9614666cd5192de2b46e5cd7d27151131172f2e8614a44888cabf5740c5546a725222e5e1534b8996d282fd0c253cd656f7045aa461a088d0e2a99883d9dc8b2c2989b522c5))
(br 146
(u 6 9 0x3e91ab3085c84fa4d4e2c713af90e2a90f95848a963713898b2d26642e4e454915848aa17510f6b1a7862d8494a2a62d4454ac67f03)
(br 140
(u 6 7 0x812a5634712d48c96b054f33105bb92d6097d5b52d98c2c54889b1c89aa6561734f105b5d1e0715)
(u 7 12 0xf7242bc8e32b08238c4c3894e2432989d84599f242ec28387ed94668a77ed547b94e102cd49838c0d636d95ae42a60e2b65cc0c838daa9071a8a82f995b14534da102932c59a29c934682649a27493898a9539043f92624cda0ea8b24d5271053936a23a8a94ea2a456e6226f7456ae815684293af913a568b196aa58b31)))))
(br 85
(br 98
(u 6 7 0x610da8d21430261a0a54276822544111e4b52a51988839f34138aa441d2a455075485ea3c933c90b1c50a1150b12a499c4dab1)
(u 7 11 0x6397e99216b9172a90c74c95212b91a34a95c9591524c573478589912346ae6027504ab34c74c84ab344ab1d522a42352a10c9754cac38913242650e32b82a328b5ca4c31cfa0c738c9501488cd255529d0fa0935e85f4a8e6162f41b57a7d07d5ea553620c63c6495549251234fae454b344e9321cc774a86d49b1ce2b1))
(br 95
(br 73
(u 7 10 0x2273f2cc51e7e8995791891ace967b2064bc8192c8a925818d6d22451a9b2be119b7b1e5e48430b1e8e40e9f0b0b13291928c8d3e885a649156891628992c45191ac14a892a168c919ca984378928d44b4c925464c369122315828d3881e4c646af4468c185a543891a16d0b31a05732b)
(br 88
(u 5 8 0x46c8b92581c2c0c71cd1d234c9227b1258188112a35b48bd254969b)
(u 6 8 0x8185a0c46a167b0812358218e7b48880a6c85a027b4c9fc9898192837a0c2564a80a6d2207785acd329d0951c50b4684da341c50b6386f5e9ed22c5)))
(br 140
(br 88
(u 6 8 0xcf12667a8f2307d3d83eaf536b50819c4f6194714da5c25e8b96e96079bdad7334d8538ff478d851ea6bd45c10333a792da3c0e1683)
(u 7 11 0x6f59c2cbd1231bd664b838acd6acf22614e56af52e44c7941aa462841af451e16b326a8b2428092b8a91341616815388d11a4b9ec4fa0c1024f828f28b679052165d28c1c421b8838a2e8219483409e526b9086b3ce208b31cd61629c194754b906cf0a7ac84db28cf42cea5d908991268307240893208ba8d89845502b5102a69668d5188aa04bd4860ac1))
(br 130
(br 149
(br 98
(u 5 6 0x49a44256ba3e495b6b0448d22589e42558226c2f4927b0b68589538a2d226f)
(u 6 9 0x588cf38c9442d325884bc2d7a3f46f1ee8d60a5442d294c8bd48ab47ba2a454f722a22c458b68f27388afb3c3e5224555f49cb69346825d26f77e8931022c68e17b5749a5c9388bab9be16b9))
(u 7 11 0x19eb988b42ec2b931440922ad033c9793dad162b45c9228b11a3898a7ba594718b3f8d862a4448d7a48e06b14d89cc9ca5cbc2b5f3471667cd3e172524e8987bc8d361f3270f993a6ed62e4651dcad037df4b9d1e4e18af9919ec93a2e96242f71f251e434b18e2e663af66f7c97390c9e1731))
(br 90
(br 128
(u 5 7 0x22d1b17a9b1472374f2987f3294713a3fcd60f4b23651d4f0fe6541cf613258af53723)
(u 6 8 0x2c44d92231d62711ee4e8b36783db1d22ad0b3678a7489294558226d630d1168583aa2a815383366a710de40a3422735389074ad1b4b48d9eb9))
(u 7 13 0x9bada964d49294f47958cd38c342457a66ab460a5495a4e236599265b172669ece20b39592c5b548b109558b044e94e4049558af420562434ad549015eb3d361c4a32cd1b2023b95a21a6114c771ee6792659c1cada581f49560a8c25552488629c494a55825953f3dd575ca4e565b18a304c5518455725e98b4b8999a4adee7b1324890d12a66a4cc560a6d1b23)))))))

set_option maxHeartbeats 0 in
private theorem b13 : ClosedState 218 (0x1202000c00000000000000000000000000, 0x2000000000000000000000005fff020008000000000000000000000) :=
(br 95
(br 133
(u 5 7 0x49d0c1bd6749cac8cc5c8c8b4a6c9395859ad64b4f25295a3216a972ce4b37)
(br 77
(u 6 10 0x12c59b342d24958b042c64a1ee1a325588d6d21a2f726b0125901091c95a29d09266a251ab5039ab6574cc809ac919fef7468c50af014c91540415e6aafbdd02a3)
(u 7 12 0x525014943de4b4316a7f31460c64117afc0525998091afa8def2518a24ab59ac06460afb1cc3259b8cd1195a96649901465472308d3161a544cd808c1546323de4b3326a8c98a3fcde966b0fe9a8a33058a55d4f4de331b04ec54cf5983891acd16658b045983bb1562c74994130467c6424d37274762a2f725818e527bcdcd68d112244d17b9371269560b15472b)))
(br 90
(br 128
(u 6 9 0x47b0c67acc619669d14b67a5ca58ca1ac7b22e9e26b4b838b6a3b4b8ca7ca791246e4e11b22e91d2e9f6d2971d8ca8c3fabe24f598c85e9d48b336824349fab7359b925336469b)
(br 103
(br 140
(u 5 9 0x6b49caba4ea7c6d2b29e91a571542d3316620d462674b46c3888b5ccad2f47)
(u 6 8 0x48d27091a4851d6c2a5474968891a7c414f62351d45a5d732b04ac8f4148d525066b0d10b49e0a57d35918afaa50b4d69725))
(u 7 10 0x4944ada23063224451b464b3305ccacaf8cd9ac3460c6512282a9244ff151254d848a6e9e1d4894789ba9f253fc2c5c9a21454b536d12e6562564ad1611c7b4ddb499d7c44cd61a0eaa9205212e249ec29109748d36d192bdc2167b478834f844aa5195191904d20d4651ea70d1157f8d16492991c9536b1)))
(br 100
(br 81
(u 5 8 0x404c13dcbf3f23292822d530d4967e2c4569b47b22ab3a79fc628c5869154ce4a45632ff)
(u 6 8 0x7b3fc9304aa2cff12e7f54b0c3056218b2753c62962ff0b14b9fd529b20253cff638950ad3fa6d9a42c4368eff162859258a9fd52b3))
(br 130
(u 6 8 0x28c16c8d5cb344558ac708d5c86f62b042c4b951841ac59a14f58ce42ce173763c9451d2b42d6242c67d1d8319)
(br 140
(u 6 9 0x4cc84a310b4bac46196643859b3d4621d2128c4991e4f9feb1418ff4cca391b7fc550b23695a4e2e68ecf4baa445467d9c80d2d462669f33d062669f3fc2c4a3a3b3d2ec1)
(br 75
(u 6 10 0x589ec4da4e484f99ab049594b4acb61729f33cd64daa45e8a35c982f7063ab4d19582c4ea45aa4305360d64d9d48b54d7c60cd61a10bacaa45ebde4b2d)
(u 5 6 0xb32544f936f7152405662cc9f5cb3431d5a152cf4056627c248cfb3c344fc0582a3)))))))

set_option maxHeartbeats 0 in
private theorem b14 : ClosedState 218 (0x40001002000c00000000000000000000000000, 0x2000000000000000000000205fff020008000000000000000000000) :=
(br 123
(br 104
(u 6 9 0xb10b125692af52e0cf4dac57e9d02464a9bb5892a6c7bad8ad24eb118a7e8f99aafe56a324a45aa42142c50b7d248be48434934b10b69d9284ba249392e5b14e26a52449a444a1516b5)
(br 88
(u 6 8 0x31c63a92ad07563b145f92b4f8649d4cd5492b17f0b63cc41b58e2f455b1d5a0ab3bb1ce22a455b1d2b2504ba6c31ce2bdabeab548ab3258b0d)
(br 84
(u 6 10 0x41c9715627f0d649dc931073258a184c90ab3b9c61b410c98688a98b25b881c4c9869d48b17a5592f25b0a44928cf2b6afa5e1a56c844b8c5558710773aa543a916c509338ab59331)
(br 72
(u 5 8 0x950bf4ac945eb14558f95fab421afd26d7e62a8c4997a1ce72256335ae2ac7046c561ab5)
(u 6 8 0x56cc43b9263150da0856d2451e17250977ec364231418546bf17e55b1e629902d4e3414861a29c62aac31c8238ab662c9)))))
(br 99
(br 133
(br 95
(u 4 6 0xad14792ac4b30eeab046c968e4ce6e93)
(u 6 10 0x28f274dc4a8935995a49c4b8b17dd1c58cdd1f6f0ba22d924983dc144868eac9741dd2e2db24934788b1162acb649e7c51e426b37d7c5855a689492b4d1928c10cd2511537a2e332f))
(br 98
(u 6 8 0x919ec82a2c24f474560a1155192458c957f2b1064d49fc8cff5189130516fb0e2989311c5521dc6924da21132324c24cdb251d562ab)
(u 7 11 0x24a7124a3ec23e7f2b388ff2724b190ee66895c34ea4ae4aa923225c4aceaa9538a9335624849d156b15e8972a49d0979299ab149ccc3eec256d133eda21d4ab3ecfd4d61b2902cd52658682c4ee2c5272507711341bed530d3887124493a32b1569135843343eef741548336b7413066b0d16245c64a0975a3cc51315)))
(br 96
(br 81
(br 73
(u 4 6 0x3b89f448c54aafc2a47544a5c4492a8d)
(u 6 10 0x234ca44c34c519ed12b667a8e0c54fd6d4708362912cfa586295d470734d9064351344b3e7e34441b149521aada6e7d93795a26665b0fe246c5ad8b112341b168e77))
(u 7 10 0x9b27c6496aa710b598cd4d8988d69f30c4fa4c249f266a6e667f10d3162a6788d32468ad64e1f6a91154dad42d4c9ab926a799a2c38a1a117192530d448cf6892a4ac95464d1939314352908986c544190d4488368b3e7e29c711625389b29ce30d0bd8c8a90b635a7c8b86a24d10b12d8a75ea566697))
(br 90
(u 7 9 0x2a4858a95896c09732af5631912224248aa4d2ad1624a451c56961fccf0226da9754ac67e1234b224a7242cf0b6d0552b199c345188b2c469948970972da745192eb199859c9e1625c4294b4ad5b2da8c448a925cb62250a14f4734a2d9ed1)
(u 7 9 0x1d4f90753e6667f19e7c889254ea97098c2e4e9f867b0cbd316668b04ba9d865fa522fd9e28f310d15583ab25533f62a8c42e6228cbd4c842d2aab2cc8aa16ad64885a5451ab44c512bd0c925cfe51acd5225cb30e212e6554c3410a655e899a5d5225e1a89097598974fab562cd)))))

set_option maxHeartbeats 0 in
private theorem b15 : ClosedState 218 (0x1002000c00400000000000000000000000, 0x2000000000000000040000205fff020008000000000000000000000) :=
(br 90
(br 128
(br 154
(u 6 7 0x2044689b3eb04248f72c84d9fc6b3ea4426dee1b49a2fc899acca9918e0fb4993845c9cc789846a5d7e13b4b48c93cddee89)
(u 7 12 0x32d04174ad9be5e4e54193d94293599792f13f44c9e8249e736d1322a36d4691726e13744df6831b12f28f37bec85fa06fa0c6d2148d370d10d1f5225888ba7f4114793859d96474944c543fd2344923a083ea5d6b07dc6844894b1b6c8e921126d4344df1e651627d26e90951484fa86dd499a5e2c64f6dacc740fb59588594c85f5224cd844cd4426e5e8d95393d671e0fab110ba5a449fa66cb25))
(br 104
(u 6 11 0x136971358c94b9295b20c4dc96ca09a83ab8448754ba6d6212eb153ccc60a3693c2c22d3e20a8b5391b0d68b26e9fa66834bb3c4292e29d1648c4952e93cdd36f7)
(u 7 9 0x63c7bd947b9d42dc5410491d2536b10993059e2cb25117a3d356222aa7136b13e87e8a78992b82b048d8ab638278c7534ad2eb144c642462a2a2cf3dc29b474ce32b13284dc5491136b13e844d823ed2315182cf26e4ae82f7232548fb4dac5130d)))
(br 99
(br 140
(u 6 8 0x44d566d2744053e4154e9911220c9753b04558f22acd689a42a909d4784bd1cf212f1b4195649526b1)
(u 7 12 0x12a56a44288ca3cac4186fa3f4ca3c91a891521597c89293174549bd13410b13d8b1245561627b1629313944aae6ebf11a2fd061fc6293e58afc8d3d858b148a9228d112a955c8c8590b4a84c68f0b56830cc43cac45693e9162c142c6662b446a262a858548c341244b162858935be9449a8b1b499423693bf51258d0602fb))
(br 96
(u 7 9 0x46cfe2029b7ba7c689339889b1375f22b358685126a65236029713f4487bd153168c1429c406da9b0df27398415129f29d1619a890cd12536b11faa71124aa7d2efb0979ad1622682a364e14f41a7c1d506a7066234ea7f06f7d9134151a53d2f41a2e3626b3314144bf4405fa6b202858ba404d7214143182d8fe89b5ac52f19)
(u 7 13 0x992445fb444d91a13646a25562ad7f01028a6c8d91a0b2518aa08a0a632f117137d8989022e642cf8c89712b5ca4a2e4899b87eb1443522b9a0aadeea9010658a6df65f889c9e0a8998882ac4959289919e09b99b3df655aa45487d9944bd0536b1868730b155bdc55a2c205262a59e4c4814486342d62975c824d1aab1360654da5df655ac44d826e7f4d468b35f826d2eb17da2602cd))))

set_option maxHeartbeats 0 in
private theorem b16 : ClosedState 218 (0x1002000c00000000000000000000000000, 0x2000000000000000040000205fff020408000000000000000000000) :=
(br 73
(br 171
(br 99
(u 6 9 0x27d1b2b037b154e58c1426f2b358fe2a4dec925624917190a0a6ef9358f7334628ee3364f4f0c20e297908974cc5b35cbcdeab1071aeb60c551962493365618a8cafa456a24918af933556bf)
(br 102
(br 149
(u 5 7 0xa30a35ca5c3f48d9f97c598975cb3c82a7c2387e4f8b613eb94b946bf)
(u 6 8 0x4d48abe45554956890d547bd2573131525989aca52a4144a5933556854a8c8aa5c4860a8b5ccc4326430107dcfd2e7b87f12e55992a9518455f73f27c7da2e670d))
(u 7 11 0x64be45c98a8b05f5f82a32b5fa3546156b90fe37b2552f707ca9e0a6491a49cfe26305324bf7b86291517e32bf18a448fa0c2494a8fb12b2b2fa354656c5985b08e6b4fd2c436ce3ba7efb42c68a1a43726136fa14ed13a846ae5f24cc46a8cbf2b4b828e328d133486328290e2ea5c3bb2516c1)))
(br 164
(br 99
(u 6 9 0x4ac2c48d95897a36171916625d630508d5ee161199286db492c42c9242e4a775884558b2b51afc5488c9b5621b4493e5121dc60ebe5065f27378488f515162733357eab)
(u 7 10 0xb92fc2ad8a1e572fd0c5459eea915a4493259844a5c12f3328d0315123999faf75c8fb152ab1529758b342a4908f6aa2e50da08972a4b328d1a25c4b87b550fd49d2f41152225468d7d9551ee19a1bc390628c534116648c4fc552b51a357e1163aa5c4ad2f27141469417e88b86cce32c1))
(br 99
(u 7 10 0x95a4ea7866cd65e6f19a2664a3e4cda0afc4d4fd86895d3d3f24a2cd9abfaa880c9cada17252164949aa8caebec90c5958959882ce1662963470ab62cfe4b0507fa5f7b2264a8b12a64b3f958cd494668374865ea79bc6291abf55c8c29e5617d6353b2b928b32ad1719)
(br 102
(u 6 9 0x51cfd3325464963251624b8c92fdee2fcb317e64b0454ac67e0c954b041f66554ac6670d21a2c643011fa2572f1173f12b4bc9e42256f713e971568b998a919216c9d46b9)
(u 7 10 0xc50be7cafc344be459f2b90cf629f2314b945aa41567d3f5721fb2b5f8254d192afd3a246b932552f712b7b9191a2fb998973ee4e20b5d4fc8cc84414c97b88d518d14bcacea41c7ecac95a470d7c84cd213590e9727e8c88d95c145494e51bec53b2516c1)))))
(br 66
(br 171
(br 134
(u 6 8 0x26ebf0ab628c57baa45c962cd1338c8a77d8cd5fb041ed361d48aa2d5228289243017e858ccc4be9b158c9371fe4668f3328f2b14723a88f7072cf2245c88b60c5491c066ab5)
(br 104
(u 6 9 0x649d48b10590895a8e46f726a31535469192344e91b35416da17f35416ba14e6d2748da6b041634520244cd4a29019aa36da147aac8449e03357e9134669ab5)
(u 7 12 0x892c42545aaa656224bf3ec679ef070f24696a82cae921f2fb1ee25ca967caeaab902c656a328264aa5ee60b14aea9a5754d548c54e95d2434d6087daa5fa2ccb92559b3116a2fc5a97e9f22e4217e64b045f992cd19a7e9558ead56701036912a92cd6a25c46d665f1667525621e6a90a2d8319)))
(u 7 11 0x33c5585f5fb148284fb155627d0d246d15fbdc19ec57d85c83f4ea5162aadeea909b3e4754b82c61b1b1668d24243666978c8a9226a712eb17d8b11665f5fb041572758b343e9120aaa06428b19eb3102a95c88db3c91a6b1514e679633325ef786826a8986a2c48e3640a7c1fa4d4c891cfd1b49d12b38089a91b6d04b1bc9a468b13ed347b93520559809213ed1367bf5a2b5))
(br 123
(u 5 7 0xc531ccd12e44aa452e2628f5550656bf062a8e57050ad2ad8e0ac731829751863aad5323)
(u 7 12 0xba7fb1467867bed8aa90a5c052e52c97c6c2a6368d14767859d2e028aa5e32226cf2c42d9014ba8df616259c6c8098aa35fb048287f20ab18a87d97f1b678bf80b341cc97388fe31f0d54821aa9156ada0a328911944837568fab18a8bf2cc24efb8cac44c962ab808ad2a45fa8c288d64bc6bad82ecfc8ddac258df51a3aad8a20b5f16259956bf49c8d8b38ccbe16c7))))

set_option maxHeartbeats 0 in
private theorem b17 : ClosedState 218 (0x1002000400808000000000000000000000, 0x2000000000000000000000005fff820000000000000000000000000) :=
(br 128
(br 89
(br 76
(u 5 6 0x2048d11a234b33902bcac97230f242d9530a4c9c8ff909fabb)
(u 6 10 0x9311943a545347228838de44112469aa85d9052b91824c5e968d10d528479fc93568908ff070bb91c5c2eca63786920d6d30cbd1ac9))
(br 134
(u 7 11 0x2bf3b52c63cbca5c5c2f99a9dcfc253337b855e2b410c78dc8c43d2e5e46c439934b8bd3c8d9764ec9da378b1d8629a73b2ec97c6ca622e7b18b3b1338b92397c6d0767276263137b8a5d1cf7236a59fe2e237230fda6d054b9791b11b2ee46a58c9a0cbc3fc5e7f7309fb26be51d3f918d3122244ca3c992c5242205928da583d92e8708d36b26832b)
(br 98
(u 6 9 0x123171ee192ab26e0e0bea8cd62e6d1fa0f479505222331d60a543f5620713dc8d4148b1c22a9191d28da48d50522bd)
(br 152
(br 94
(u 5 7 0x5a4196fab491b4b0b913265bead22649146c8c45e9b41)
(u 6 9 0x8f1649a91ba6dcc1fcca5686a2cd5c334fd328993051a4d406fabc8deefd9587fd7411a5faecd54d8ba546695a2bb35132fd34d0b3682ac2a35165576053ac7))
(u 7 13 0x475822f51d4cc64d31239593a5dbf45e945536068d0bb46ece669078189563967176669031724626b4f2675b335678b8952060f031823f532c72cd5466a7609ac1ef6631dc4ecb63dd9d3f5e8f707e43a5f078192342d8e0fe4edf5673362e04b81a769d12a41d7a63a4e568f)))))
(br 134
(br 88
(br 92
(u 4 7 0x9998c1e5224a926d31473b92afd0da9b)
(u 6 11 0x651227d2828ca540f740d0cc534cca18214cdb474a86518a7ba8e95bf92c546621944c66695698414c58a2feac9f40ed59a3a563261132488d332821d063da458a17655d1d2a77))
(br 98
(u 6 9 0x610931472ca1d2a254254c2870d230acd1ac1069968ca3c87925a7bc788a914951dcb61dd0e1769d9dd9291)
(br 93
(u 7 8 0x121185322647d60acc2357223582235227708cb046092239b2841c77330fe46d1cc218430a645b49230b0443a46529509ba389b9994351c99a8f79308792d27f08da1a44b0ad22e48db3cce2a2d29912e25d07b8a068cae6a281)
(br 123
(u 6 9 0x8d1072b1eca6a429b12b518306832b7e83052b692e53612260c8495b251a930952da76304c99583dcecab1932b4698444d7b558ab22e7ba582ba8f4f1235150c89d7e767f)
(u 7 10 0x26c3e45f97a2f1b08383cec83a2f4b12d192a3d054b9793b878b92ac698c946cac5ccee0e23418f679dbfc2ceda4385b4b8c12458f2f0ab4acbe928a4a3440ae677078aa4c52e56182c70c6813d9511024d4d8bc8f73b26c8394b97cae521926113691063a59679d9178d8c995a062aa7)))))
(br 140
(br 88
(u 6 8 0x8b88183c0c11c8f3884eafe611dcfac70f242885628773eaf443d17859692e44ad1796986662e24b6aa2ef1b210bf172dea5cae8e95)
(br 96
(u 5 7 0x2541852a2ce8ebb12d4a9432691730c2c1f56614d9d9f58f151354b51a3f4accb52ac5)
(u 6 10 0xda7110b308a72ece262a34408a7314c2ad11741e0663a7426aa2308ab4e883aca950ad3093aa8acd7612b59cbc4c6ca4eaa317858a796a811027d2062758e718aa648a8bd5388125576b9)))
(br 131
(br 98
(u 5 8 0x24af9093294e2b30b6a1d2a176559c44aacd1ac112d4a97ab10c34a98e5e49d16d7a91)
(br 92
(u 5 6 0x5ea9c48d36b11034082dca52a4d4d35ea4c45c91c0d0226c94b4d2abb)
(u 7 12 0xbd2fe610c794a2a8d1a64d8d330891468a8a0494be46981fa63293de6ac70995dacce32504b58848962d34d64a04c985764e96347122a68c24e8d358ccc66969258b4cd4d33089ab051b2998a544d6a22627f12daad0c4e8409fc71b486146cd5921ecbb1c45da34308c63f83d9767f0b2599c6d246cd494a2ad324a09681a483f97ca79885dacce3514c81fc8d8ad242ecfe2eda646cc522ad)))
(br 98
(u 6 8 0x4c498acc5e86163ac422e634688d5981f5568d638a2a342f8c79dd74b4946fd2172d4ab0445d7a24d8e91)
(u 7 13 0x3347d9895b0b11b10b7caf29890b59cfe8e456ae454b79319fa5b0b63cbc21d2a3e4ee598fd58859d1e530f14b5d94b948aacfd4b85c5c5880b271a1d85555688f50c91d247cd557252ca382bdbd47bca3c7cd5463d0e4a0c29493af910b2acfac713224d624d458d5541c288d2c47ca750228f2b19b174da5662f7))))))

set_option maxHeartbeats 0 in
private theorem b18 : ClosedState 218 (0x1202000400800000000000000000000000, 0x2000000000000000000000005fff820008000000000000000000000) :=
(br 128
(br 155
(br 134
(u 5 10 0xab2d49b09191afea591a4dd4491a52c50b12269a6084f9849591b4c4fe4a616565455758e4735)
(u 7 13 0x5da95072cefa8d119acaba294b323307bea74a08a559c8f314b3beab483a462054a192ada5ca548ece34eaa59c85a44a8897bcacebd09b91b4d1e17b0b5984ea6ca5061256469162c94216a528ece34cc13249124642c52c651367554d619abd34c85a451e26c5d8fe4dc650b59d345697a2453a2437d091df51a4e9aeaa544b1aaabcc9448ced1e13a4db0491628892d56735))
(br 131
(br 157
(u 5 8 0xaac949b1155dd4460976c5246a585aa3b57aacd48e88ed2c23b6b2d91d35d9d6a59d7719)
(u 6 10 0x4d53316626b234cd2f35d2c6099a4cd8eab2662665fbbac64cd0ebb2b697855d1b35918b916faaa36669b14131462b4e3a18f514966b2b))
(br 139
(u 6 8 0x4bcb326ac526b5514d918a2cce324e533aad9c5065e0c75118a5f9ad3c948295866b2ecba9557ba6e662ec5dd444d8c73597e6b5b)
(u 7 13 0x66ace7721c86a5c9288ed3c2aa9b8ed6e6649492b1492b4c52d55928d32ec6b26e3b4f24a204958ed6e7626cb18629ae765dd9c59d464d4246775f34c62acea3358afced7618b570c546d7d375b9193b135a7d2c3261b412ce59d1e11d496ee7308a4ea6d8b2395bdc13723a494b92848d275731e5618b5711b62b1e9e18e9325d410c762c8ecf2f))))
(br 134
(br 123
(br 157
(u 5 9 0x25779484c911a4fd07c8a5490d24a594f50e5aaac944d8a7a56cf455a6b929a57e0f37)
(u 6 8 0x1372916b558b5a592d5dcfc3595662d7b4dccc9a94ba6a422c6bb52c9b94cdc2eed326e9b948d32429ba6e82504c9244554be66b066b2b))
(br 155
(u 6 11 0x276a530b1c9aa764642efabb498f232472130aeca0a9b331a6628c5aac43aee2ba954dcac648d341d7730cec5dc969d90f4b498546ee4ddcd4314364ab3630c64de6cbc959324838b4ed7729)
(br 131
(br 93
(u 5 7 0x13f25e254b994aa3432524662aa8cec5454dc59555dd0e232531ae762e53733)
(u 6 9 0x33c9f97b2ad4b97a5633c4d56a20d8e939dc542878b5ed3650c50ecea8d06562872d505559dca455a766686b26d6a276930beab11a5ca6d8333))
(br 151
(u 6 8 0x13531458b4c26ecea1ccc6292b59da631c5d97759d2697a1ca4608c11269112e63dfc24d821124958db5062442097144ac64a304b3d057315)
(u 5 8 0x13531459e769589db1ccf2eea226cbb0d6ab8c7a7949496cf3b8a8c74ac4dd0e66ff)))))
(br 140
(br 155
(u 6 9 0x14317d5068aa6a35775116d2f646a0a4a9684dc8e0b331599284ed135996951276b1a28c19a8ac94ab13069b0b)
(u 7 11 0x15b63c8d3b18e1459589d0c149df676c7adb140d73bb3a56a88b3a1cbbaae97adb3c53e729a863d6ca0d9e46035dbeb62ec6ba7b1ca1935add5c31e4692d9e771512d4d616182a2d9c31cd64d9775b99c5c2c4c12ec55d6a5d98b5b5442e2b192a6b159d8ab276234d64dad42777d9a93b96b044389d0928d4d9679daee6707))
(br 131
(br 98
(u 6 9 0xa52fa2fcb4a891b3529626f519a8d32561cd56c7122bba2c8c30561ad8399c45fb6c54ad8e2155bf92d694ac742c5a60abbbac7451273b6384fa457725)
(u 7 11 0x162f708ed45154c889455222c6d35888119e998909847194a64c9aaab45d830ad27fa18a1c848ba47452872d46b444d891a357611f2369929127615262a2469b11ea1b4e3a23d4311ea1d266ab907b9acbbb38f7aa8bb5dc6389bd8d768da887bb0d3b9a93712fb1d2cbb4ada634c94a2ab508f1f6f248eceaabdc2cce2589224cd5140aed3725))
(u 7 11 0x11b2912f1d4b44da16b5049b15fe3150b9bb1c42e42145b6a6c4d8aba6f4551b1646f705bb392e42d4b9b897ace87143979fe9711e5998b375d8a198a91256529233718aff6389dd7c91a6d0b16a136b5216afa949d35d5424cdaa895526e9dd9e168f046ad41ad4a9d499765644ebfd3743056506a54e848af42465aa52168d51b15ef25)))))

set_option maxHeartbeats 0 in
private theorem b19 : ClosedState 218 (0x1002000400c00000000000000000000000, 0x2000000000000000000000205fff820008000000000000000000000) :=
(br 105
(br 128
(u 7 10 0x4ac908950d75b9184516d2195bdc29b314d646292fb9997b27c339ee28cef679dbfc4d66623e57071124e49ae049a41c9ac8ca6846d7d691bcc6d6257237ec5c06140a8c51936855c851ae4c310a9b4c86b24a8f26b311412e8ef0d4493911a5a88525e82fd12e1ea3d2337)
(u 7 10 0x2d45c89598522ad0f695895a5d36b110744a1609192ab4b96784fa458a20f2b12649495ae4954bd2562fb2629090222a9333d720797fa643ea7c51ce63ec773ea4c9b136254e63f4a4a2e959b5729758c644f84db3c51936f75c84fccc4adf28392ef748839a7c29707999ee8aa4c9b07b26dee5dd4399a5d630d))
(br 99
(u 6 8 0x2622c6a69ce028919a24c1554e62a8cfa9904f0fb36c5449984fa202fd112c51f71939ac4398ad406a222aaba18ad46913406160968f20c1dd629313f308e69c90b8aa8d8a91)
(br 102
(u 6 10 0x26225c1448d4bacc0c646cbc7f4bad602892622264a2d4a386a64468f7558404e6f719e25e3744a5d3610585a4d46b9)
(br 90
(u 7 10 0xfb8aa44b109b838977da2426c8da1e7d58c64103154c822536164ff15488398fb4da247d58c341069d25d220a3a593c8525cfa14f3312ea3b3ce642c45ce6274b14bccc14f2b4952ef74db44454b232831a5d12204b109d58d2e893984ee6a852c41ac7f2ca6446897a5df6894d839224436367b9652301)
(u 7 11 0x13162a02c310142a6c4693a1746f4288505d429a53619f0f45ce6d10855388ca64b4a328580ae46783bd1d1721b3762859cb34123602910916287314ec31629b6886b23cc58088f0e6c50c59686d2a349316472b04d4c2d1bc91e2829115d399354b50a48d2d9cb458b13193534cf428cf3e672154959852e5062b0d2fa329254683fdf46513248a364618a9b2e44558a5592a91a0c0546f7)))))

set_option maxHeartbeats 0 in
private theorem b20 : ClosedState 218 (0x1002000400800002000000000000000000, 0x2000000000000000000000205fff820408000000000000000000000) :=
(br 99
(br 157
(br 134
(u 6 9 0x2c51922ac50b1a18b1699514de3229452962d34672a610732454e2be7f464c5528d30e6c546562771158c8c1698bb1227362a8c185920da30a95a21cc519f430a9582484c915d94cdd228d)
(u 7 10 0x13591a528d11d39b150b0f73fce61c4369854a4c4859774331523250e62d2c5259434d4c20e75d071256464d55f92aed1546c1c308712357628e9fcc47bb466a4dcb7aeef717b61e633f8589d27f2d05da746db494646d758b13036acc8eac49d43853b04b1398c12c42c8d230b444553aa684d969c54a4ad254d444d253b94646df43bc745da168ad34fb19))
(br 164
(u 7 11 0xb55da1c4ba2a5da94cd06d628e22ecca910e2699258c896a949185897a6f1d4358a164246026514a7125458a6e1ce5ec5b492c1e46d4c891538990e689558f9494cd52889a1a491222a8212164b36c9562770953999a3454a315220c124c647c99b133ea8c2cf153e5823e452c95a22a2394549bb15228d)
(br 150
(u 6 9 0x31462b45190c1466570d3e4316268c96b2ee1b0f3342ed15b48ee0961b4eeb11c54a668c918ad106d3bac4e64c468d0d0d3152325)
(br 178
(u 7 11 0x29c490da4e891a447346c943fd223984eda4962a3253084916b98c3c4ce9a9fc951b07216b590b929056888d9770f62c4c539214ac92162ff13aa6cbe4a51d3587c6424b5d368497e99b0104b0fd528d6d246d2b3b89924444cb68951890d1c97a7f1b2529299b2b2692b0e7074fc55c3ed62243bac43347d2590e99246a30d)
(u 6 11 0x1cc62c1c95c643693b011a2329192ad130d12b688c50e6fd8092125f2b8c91b29e53cbba9e73c99554e6faa8cae1a492463151b8988aaad1b86be41326186a02cd)))))
(br 123
(br 134
(br 157
(u 6 9 0x182a314628ea2a19fc25ee23f9711fc95518246e2532557627c9bcd490d7d828d16a5554160a6c2564a59c379097387a665e5212de5b4de56d3)
(br 149
(u 5 6 0x26cd3484505fac928253e6a3f68f2d1a63f4c7b4e523f49ba3866b244dcde6b57)
(u 6 10 0x2a321b5963a5c1c4de6217d2590c4c92ccc999134a5254ccb60cda1ca5924fd3390d944dc349826b2265ba58775583996b5ecbec125289b35375721e53e66505358994b5ae6f2d)))
(br 104
(br 149
(u 5 7 0x3f48d021a350a3f52eb511a2161617dfaa326a5154b556ca42caacd6762df452565a9d)
(u 6 8 0x2aa29335b3a6f2307104fb393e8d91c1c48cee4f89dc8ef248c4fcee8617cf908da684ea365b3b98c4c5d88d5a83cd5448d2c4d9318589fa6c91a1cb426dfe50d3148ced3b25))
(br 128
(u 5 7 0x1765f49498cec2aefd98cac4dd3634e76304919a8abace6b2833123e569f)
(u 6 9 0x13a9b09b9faec26d3a69cac4da563066a9f0b94b446cd6469093534e4af913a608771319dcfd763043089bc2e72a31facd9584ed77431fb2b4d53e26aad1fab92ab252725d99a4ecc5f313))))
(br 75
(br 134
(br 157
(u 6 10 0x3049b89baecb5a88bba19fc244a63f87fa88824dd43041a5d455f5a92b1724150c35d7d828d19e999812962a4cd155a851eceb94dd771909f9792913e3bc066ed3)
(u 7 12 0x24b0726f291a24dd3f3314b4fcee5993395d1ca594b2ee8e25e9fddc59d1df634c2ce4a5caee0e464d3b384a5834b3ec5caee8614b34e5f773fe576505f9787ec6e6e27e99976a5cbeee04f5dc1ec62c6bb1774fd2dff490ff16c3990e7f9ae9626f8b8d826d2431ae4a725f017d8d325e4dd2f2fe2c3f4d397dde5757))
(u 7 10 0xbb5cc6435c042ed722e632176b97d8ff0d67dcee033512f41cff7da322ae6b2cefb80cac18c9f9492527e4f8c6b97dbe456a4a071438fabb83856a1c525767d8c80da895aa1ccd80acc29452a74136762fa34949f5821338c98c9f9667f1f69586580bf433d2934a356a0ca872e47e91a91292524be9d9f576d1))
(br 93
(br 131
(u 7 12 0xd1086a424f4a84f68d9ca5a6687a7c5bd0fa3a861f487a5acc9a98a316c64847dc953628f254c6273f166b789104dd0ece4f9cca1a6e999e49e3f8a8abeb6a6e7f4913343d3e2332510f0f5987ca4a9b9fcb44a9f26889989f6731846d2d3343d3e2324f292869fc3fd2d0f5988ad4415d1ac50d14884895d1a5ccd67f3b)
(br 155
(u 6 9 0x254d11a2434d196cfc60a7c2f99a5a48da490d1ecff9dacc07f31a7f0d4a93f688ff4ec2599f4959a1c28f0d878b348448b446897527c367610d278ff1b42c48e1b5110d48c069277)
(u 7 12 0x525634ee7f2f057a7c3c0ff0d3ed8f1dc3facca19f73f978f944cb6c361e09b9fcbc86c3c4be7f4908cdbd3f979ff3bb3a1c3ed0d1f63161e9525ed19f82fc3c239fd6612b0f10f27d9c1370d4a9494b5a221a9587cfc1f67fb788d93dfeb32b91b27f132432f21a968899fa46c36ea62c3cef47)))
(br 105
(br 134
(u 6 8 0x4ecabc3c8792bab887ac6ce87129ab93b87a9c2928125295b38b7d955795c1c6789593f579985a460be6575712a4f92b3bcee522963f89f3b2564f86115acd3bd5e0337)
(u 5 7 0x26f012cf0710e9b84f3262fd5e0f2b1f680a424de569f0a78da1e29e5e14b674ae0ef9))
(u 7 12 0x4344fd372b831c350e52c9aa160ec1077ab877a384fa9d6a13e29da2ff13e9d89fd1ca7a492b3e49f2563b8d2b6c36af2f6090d1624f9f2b5879cc0733bcbc67d1c59cde362cc58c361e18c435f246da33f26e87acd6a12986c3d9a7f25658d1321b0f9f8609fab91497ea44cd9b842d02f934495bf42787c9f4c652c8c98b5795b054e21f47296a4cdc7e82af2f86c56324dd8ac126a7e8f985b34eea3))))))

set_option maxHeartbeats 0 in
private theorem b21 : ClosedState 218 (0x1002000400800000040000000000000000, 0x2000000000000000000000205fff820408002000000000000000000) :=
(br 157
(br 134
(u 7 11 0x4048d82da0cb3879191ecb326d2ec10c626aa8b3ca74693627e812ccfeb514a409fe29e1e0cf4fca46794f019bb4c4d47b26d821a28d5a84f9ec9b0b72b698d331440a6c26aa5315a2691a27f25546f71024f96614f0f3b8810b6439dc4cece9f2ce7213e911464f9ecff18a4fa9da2bb)
(br 104
(br 93
(u 5 7 0xa723244d079aa341ee264e8c55551b5d0c989a32232ff4e9191944d46d344d61e2cd3189a332d)
(u 6 8 0x7f0f64d966970cf2c69a2f24d5565ab529a06b26a356a19e46a94c303746a6d3a48c9a9359898b1311a4d65a2473542cc5aecad46f7))
(u 6 9 0x96cc49ac05191464dda64d507405ef2b1a623b017b860977199083de2731182c50c560c64468c1a69073de3b019aa7c6683166b0f2028ca5d823149aa9307182a4a43192429f8ff9ac0576b3)))
(br 164
(br 93
(br 104
(u 5 7 0x2684d934bf2d1054d6da2c69a7d22629d0e1453efd08116d5158a33b3aa28d)
(br 134
(u 7 11 0x264b12cc3054a379fe9f2eea79dca6a422faee4de9e7f9174da04b399a16d3e598598fd7316d020b67344cef8726a978b3204b91dc89a9eb3a8e2e2cc7723281a3ce425e66a38438fa992c5660a299266c12c437a453e2c41c8de913b851dec8aa03690b25cad4699fe3ecb943ccd036d)
(u 6 10 0x1134644699b01202828d21f480d9ccd8ba549b9014670e2cf2f3de720fa0ed9c5f336da4050590880ce48c967336036d8ba7c66898a1d070922fc4c3e91b194c87d5888d33602b3)))
(br 123
(u 6 9 0x8085f3362695051a2495316262ce5919a8f2bac580a7c26d6a096b14bf132fa2faa32b51b4445c2e5037b1465cdad365589b9de970d)
(u 7 13 0x2d4cd09b0cece29cbe0b3be97cfe14e3f4b92366e2cd9e672a27f5a8cf66c6c26c2253633b389b2f99a2cc4db456a970cf405a24fd3313e1a5a24fc68ccc676713e599a3510fe4b8d199837b167e5f7e99aa30be669194052b4f885c64519024fc062e204c533c59d83154047dac61ad3)))
(br 171
(br 134
(br 81
(u 4 5 0xa74045cb4ccd0954d9564de56f7)
(u 6 9 0x2644dae44093e11aa527d06405661eed14dad49587f8d96621f4b4ac3fc6cf63350f55899a5c398ff1b11a5cbdd36c1162808b14a8ee14a9114ec12b2bf8ee67ac53ed3))
(br 104
(u 6 9 0x12b418a54d92344c9692d9c935aecad46f70a7999ee136973dc4b9ee33b3899a5c23536f746cbe1ecb387b0429aa53587e91aa73d852b3d661fc8d519013dd36b5)
(u 7 10 0x1192a2668b23366234ca335c048c8a31647ecc6022671911b1eece66c062e34c699ee3df265f0a7608fd699476733656951ee628c589915182c58c846c699eece590a34a88e59ccd2ccc469946c580a7c45582628c58c83f59a9728e02b3)))
(br 104
(br 135
(u 4 5 0x8c9ec5abed0b0c913a8139840d3d0ebb)
(u 6 8 0x22f470fd519135dcfc60864a1d77332f2194c598a1af7062a8dee146f7be924174c12d6664bd375bc4fccc89b273f5d97b4ac62a6286df445d13b892aade4dee5f))
(br 134
(u 6 9 0x1034109512a6120577310c294c849989234c9cadabb2f8bb87a44a38d32dabb2f890a66bb6692917994d3c21cfe4698b4787b041cda634cbe0fd3ba24c5be8bb0bb4abee1eb1)
(u 5 7 0xc2192f7899f6950becac60cd53e182bb59b1460a560776097695908d317d7d29eadc3e2f19))))))

set_option maxHeartbeats 0 in
private theorem b22 : ClosedState 218 (0x1002000400800000000000000000000000, 0x2000000000000000000000205fff820408002040000000000000000) :=
(br 59
(br 157
(br 93
(u 7 12 0x11a57cc54ea4457c90d9dee345219b92197c04298f611af7a18a694a7f149a68575255f3ea366a29e0f6a3afbdc4beeeafcfe1713063cde920f737216a3c3e6a14f2f28ebac3d3790c6413e43ae4b13e8519ec8721e9f4489f2c52a4645461ed30ad669fd024641e4fe8cd2444b154a0b9bac3c793051a15c7ba86a8a34d3315230d)
(br 123
(u 6 9 0x315069d0d3908d1918c534c9595c0416e861314ea0c574c28aa8e1628629aa52b662830c23f87331a8e6b1319a26a836089f162ff0962dcada6256358ff350612d8f6d315d308e68ab15470d)
(u 7 9 0x4653f0e63fc6c6791928f0d419670f0fe1ff158c8529847362a8c33d0b89a1a42e02cd0a733d3e7c84a66ea713e53b3e1ad31a61a6b126e97a9e520d653c652f0ff3f8a83eeba7328e56ca787a5f3927e4be1a8cc558a0894094aa3058cfdf68c9ee16c7)))
(br 164
(br 93
(u 7 11 0x9713e51a044bac4162794792ead09a334ba1e412632c13e89729c1755644cf6a31729f2aa246689f204f228c9f2c582951126883392efd5c833aac39a7d828d02351980a2443502b918eb12a9010b11c89f83454f221a5f334f960a942472f45c8ba7e4766f6315a27d1b4f80868cbdf648ca584521e9ea1c5d2f0629245fa385f808b8c5d23a8cde1a21646a042c5012fcde2691)
(u 7 13 0x1133444cc042449e39b1440696233010e69fa96c55186293c53a2e5594673080df5fe970971cc24d3c80c4efa7c9fe36c1202cd1fe21b019b852e2b0d23654491924cda5c062ed30e61ec4b4b8732b6a3ce58a4ac62c6d3f066d3e37371199c92e66cbe0211952c6c628ff3f8a92f1138a92f3f85b1c297171ff231ff2b808a5c5e1a08d55b04cd22a39a8e26f7))
(u 7 12 0x21ec542ca582fb15463147da5e1ec110f89a1acd07a43ce61c4fd4641ceba1ae72c5a382ab4787bee523121bcfe2a043d1df68cc3c7da273f85b1c4c9175887cc3df686b4c494d11fa45c68d7e17318994b062a9546668d348cae1af714f1cebe6292f28ebb947a7c3df62c72145e3221c9112a9b8954df1641060a54e643da1439225707bd3e1ec58690f3164110e668b14895c68a4a66d7e26bb)))
(br 150
(br 45
(br 104
(br 93
(u 5 7 0x3dd1709f4ec1c4e8f6254ca8727e8b91722e9be0c9e2d440a76da9b12a4953a41d179992e91)
(u 6 9 0x2724ba961e18b171373751b0414b391cd4633d2eb50e6316524e616c7033d064ad36a54e84da5d6a2544aaba611cc7ea5d46f7))
(br 134
(u 7 10 0x2ed2ac907eca64233443aecc21ee5dc55029905d994c552832b153218494a8ebb4ab040ca9f252955d8a30a5999fe9f62a443de624c426c7f7b82ab3576814c85da549f4886d13ecf0cd3289a2ec5419a81328ba51d2abb60a244be2a7b8fd1769ba39153dc95d1efe232bb12ad330899a5cc71825d98f477d852a7c69a059eb1)
(br 140
(u 6 11 0xc729245c1b5128a8c74edc50245e622ed650e29d90a641029d389491022e8db354482968ec522ebb4ab04184ad0c2959084bcdcff95830c3e2eb1)
(u 7 10 0x15f34c57c8ad0cd398a2428f315da54243693f9559a89169ab42ed3e598c163b1431c5294342d0331448aacd4096bb28d8f0b5682aca363c2c52686aa8a6b1ea532662f74a83066a9f2cc60962c762c4c7c8b16386543d1318e69a17254481c53258b1d5a162c762863c2c60b1443d8eb112543df263aed2afb))))
(br 104
(br 93
(u 5 9 0x53a2451a349512e4a94e8705a8e6da0792d64b835b49e53a6c468ca4a9074966645d2e91)
(u 6 9 0x25c2c4cf136f74bad448829cf6315570f14f3b398b14bb1c45e96308cf3dd5d52ce60d733256cf0fd95bdd2ea3))
(u 7 11 0x4348698c3dd124c5f621f198b826a89538d358ccc58912f786a04489070559861aa37b99a2249912b36ac40e6a595a45a641c838c60f6f7287079fc8483a27175da543f88cc2d2e3054621f4709fc2e6e8bc4c43cb51fe8f071214c92158c6576b313b226620e6f74a485c4c5750f58ac298bed5a4d5212433b8c9293dc4edf6b186851ce4732ec5d843a44b139ced8ac7)))
(br 99
(br 140
(u 5 7 0x4b91d5da642351d5db447d90d534c24bcfb9c85d51d2e1ed76b1)
(u 6 11 0x21662d749a85dd144cca73d8bb46cd6463163b071314a451bde6a09123c96bb28e1628a5a48d9ad758b130aeab65285894d751d62bec948d35886128c544d3258d68d7b8c89e44e4c239a358b0d))
(br 89
(u 5 7 0xa32169721667ad485a02cd08cd1e0e20f993290115aa6c65fe26e6711e4c92b0721cf6bb)
(u 7 11 0xc1266b1182cf4043099e4693925d46f721a43567278c52b47ba8cb59f8f7958ad09d41def2512b7bc350218af73ec7b9255dc1c6098a294b528def0d31be44049a98b0d518892759a2e627dec908f786d9c55eb29b923435ef2b698278c70713180a33215da544b8a5256ba1364d52ea514a46a8d8214e730c69f8cf8e925256a720e1a975a8a6a3a4f11a8e98d76d1)))))

set_option maxHeartbeats 0 in
private theorem b23 : ClosedState 218 (0x1802000600000000000000000000000000, 0x2000000000000000000000005fff820800000000000000000000000) :=
(br 98
(br 87
(u 6 8 0x324648ab388c91c696791f20f74b54a1c1850e07538d0499a8f315485b14a711768748a544da56b98a5c36622072d2f68eb1)
(u 7 12 0x2ac4d7024d6aa94a9c5758e575f23049118eb1868868f9a5a1c53a5429e1ab1aba4c4785892f4aa9e2e13653ac43dd2207aa758a2c47842ac4c10d29153a561a156953dc4561ab16391731c8791e63a545398eb112b4d4d231ceef7252a088b9aa2e2b2cf95a1d532d1560d62faad8e678f74bca89c50114a9147c0c2c5360917b9629b6788b2ad8e2a5314041e55a54a451ebd))
(br 92
(br 87
(br 93
(u 5 7 0x4bc66be4c68771712f48c0c97922878950768199c3414ece45d0318c6a079a1c0d3352c9f21)
(u 6 8 0xcd28f2117a4852a0f32f8a890a56529324248536a70cd26286c85361f53143656cf17a238a6af6623e92909b40cce1ab1))
(br 94
(u 5 8 0x1011654dbdc8092f23dee0fcff58a5c11ea94983a8ee22c6f6b134595ee66a3d36cf)
(u 7 11 0x3fc4854f5da3cb694b9ba56cf19e41917436da11e21edabb0b9a1e5e26d9acf21af713386ac692850fa4852a1f5f224497c8445cce1a10633c6b210a7458f7b69070dab813c3545c8456a3aa93e44cece50cfb45c36929310d9782fd0c485ef0d4b82990ebb21a93678bb19f4b0da5ab344d99ea7bdc2adee678b5245772f1762ee5e24cbb67c851f03)))
(br 86
(br 88
(u 6 10 0x91a9e7f3fccf18e4ac238d72145c9489e4a4d30d3bcb4930c73f99f03048a6d9e1228b6381f88ba1bfd2ebd)
(br 128
(u 6 9 0x7bb1c9319a6392aaf121488cfb38679ac48de4a0d9cfa53c7f24266abe862469bbdc2d6bf212247ba429147c0c9192a235ee4488d50522bd)
(u 7 13 0x119454524610d67181d444ad047b99b312324948c97d566938d3a8678a4a057703a8857e2c4115e7194c844b50324e2a2bd4e4b5037bb245d99a52498881184754a6432d19f0339896a9d86253211c4538bd67a053629c33536cf0a3a969993e42bb57aa413335c8496bdef206190b3c30aec0ee8e8e6922ee06f7a88cf2e25a85364b7196bdd1240d310d296c365291)))
(u 6 9 0x10d21a87254b1a4a145a96293087d652a4356213345c365f2d29e6790a484c749892a3a58a555f01))))

set_option maxHeartbeats 0 in
private theorem b24 : ClosedState 218 (0x1802000400200000000000000000000000, 0x2000000000000000000000005fffa20800000000000000000000000) :=
(br 125
(br 94
(u 5 8 0x4da33470cf979624aab499a5ea73144668e11b3347808d8f3eccd3e4659ed1)
(br 150
(u 7 10 0x12914ba4838c35259fc545ed529aa334709752d2a0ef0d97a9c434f92973f439353e4d24c49fa44b64a42c61a7cd1ceead0914389fa593513f0d97b1409f32a56b233c9fa592f6184a549aca544b93f2f488b693ca590fac93343cb59799451e5eaca450ed1)
(u 6 10 0x25d3f3386ae45c8b19292ab32464ce3293b44b686927d4e16c6361cb4a8a5adb46959927688a93e45a92f99c3493a3ad128a5aacd262c4afa5ea724e8eb44ef49)))
(br 135
(br 98
(br 100
(u 5 7 0xae9a24693b4ecd4a59261c49157c341de1a9fa2616b3bc3453b45ef2d)
(u 6 9 0x2da2a682b2abcbd12a7ba272d0c124565578915e95d4fc97c344c627359d93514a871829512268bdc9f94f3de6b1396a3496893638a0cec48cb448af51e282a92455e79))
(br 104
(u 7 11 0x14f3526b5d25229e330d18d9a935aea3a690f2435925144a6267bcd51a7708f2a4ad29cd229d0a23c4796c4794e85156469dce613e5b262a191e6913b49d2e77488a394764dec51e1b1949caca9eaacd44d5ee1a477a3d0d0f2d23251d1a49c7f23522233452f2256ca44cd4fabd)
(u 7 11 0xa09e4468f3731319a93526a77638a6a35557c85891a504f27786cec23e7e6387bcc5f211258d0e1a234a94a40ec6bb588b1de87472868cd6e432d12e4688f24319434f2bd27644c93a6b3b9484d697250f2af14f3ba8825e6acd1359d9f49686926e4f9da1c21d923c9252cb130c1b6a551aafa3acc434e21e5520b3648f2712a43a921a887706d6d94a36e63e4225514a6633529a246a2ad8a9aec3676b9)))
(br 90
(br 104
(br 150
(u 5 7 0x10d1174324e8f0ad90a2673103224d6539295989316d1e87)
(u 6 10 0x2354d29a86853a351d2b4d33b08f46823d72a90f747a34239fe762a43e9fc1a5661cd1e8da4a4c9b88f9188f5c84dd1b4349d193e847cdd0f031224647f13e4ba34fabd))
(u 7 10 0x4090338832c846690a819c61a2a2412043490a819c63210e990d68980acc409220fe47a044a642699688b2cd26404a094180cbc48a02f704da3c809fd325490148c8606ad047a05a1a4ada4350111a810a6c851b651412092211f4b40d252607197a5c91b3c3370e46537278f7336da9f0f68c96d9189093d6da0a3e06b9))
(br 100
(u 7 11 0x10d9d84ce1a8111af95784365e970eeaf81ae41fc296af86a44ee0c293ccc9287786a455221b3b40c3f89d435232d4ab1408f468489de1aa929a4bc7f3ba9c29a913ba767625e060ee5389f2f13a5397c7f09d29ce64389d48a3e5ad113b4b51e2355e11aa51f4cd6388f40c2568f2d2a21f4b9a38b9aca8d80abe4214a610ae31926771233e99b270974dd239792d90857ded21a5a34feb3)
(br 85
(u 7 11 0xee4c42ac6440d3f639c4be091939548d4781a58e3bcb41ac5f63c0c23d22bd3fab413e5b68a909de9217c1a897d0519b6a3e062a4a68e38711b6d24a1dee72306ab6c655eb907f5e88f8189f23e4624c47c0c154fabd8c8a1a2c5f09147d1c0b6339a919b486190f2f46cce5ad103bb04a95783eb457a3dc9bcbe06255414c498aa443b0427ce643b465ac5)
(br 75
(br 140
(br 92
(u 4 5 0x950afa5d145694786ccc49a062b68a3450b21)
(u 6 9 0x10e31cbd4c8868fc97d0d62ad25e2427129c21ce2b1a89211fe57b043fac68e2c6a1e2cb1cec57d2e02b3086a389561827e027713b473e83fe8e80acd0ed1))
(u 7 12 0x2f4809473e53250d62254406823c91abd2be578a7979dd22ad071234fa0d69f48b443b847cd6b62e6afa188d15e488b6814dae424f6125e7780a8e15f6f3fd2fa8acca18c78a87f4d490d0e8e0f798a4299286b1090cc50d2f92792a455a11e9d24e87129568954fa45a32d))
(br 145
(u 7 10 0x25e54566c713626d5a24da2116571dc7f59b3c244d65c85b244489ada24846896c7f59a7c202990e6615689b1f4cd598a4a06375c87d0b6b91ee4b6427368a3c2453e2a43589e919785d1acf7428f79d8489dc689a65a1f49b5ea9c3b97349572122776288b0ee4b1ee7b12fb798d4e227451827f2865be8e202bda5c8566af)
(br 144
(u 5 7 0x5950d28e471721992723d7c28e8fb79354b53e86cdc57a922f6ca3465b4b)
(u 6 10 0x4aba933a296c5053b51e924b62e5be6b1318e9b8a92e461ef6b32a2d12dcbc868d19a9491a3350d1a690e59decfe45c0665b126ce08e7f459019dcd68a5ac22e1a8bd1c2e4d13c92a43cd6674b)))))))))

set_option maxHeartbeats 0 in
private theorem b25 : ClosedState 218 (0x1802000400000000000000000000000000, 0x2000000000000000000000005fffa20a00000000000000000000000) :=
(br 99
(br 98
(br 85
(u 6 8 0x2cb27162bd28a8c8a7d1460cd66f030a99692f81a9443ce2aba062c4c79148996cac9ee24e26979c65a73162af)
(u 5 9 0x13b13b93a2c22e5e89893a2e1e2062265b59cac2bdee7b057986ba93a2e468d2b21e562fb))
(br 89
(u 7 11 0x264d121f27277190f2909035899b5112f5399e4d467c8cd20c354c3449d4ad1968cf8184cb3ca75796b4ac6496a4bd1b3b12aaf2d62365649e767d49ca415b2d4662610298cb4c966855cb449ceefb0fa52c6563150919c6560e32f1fd5701)
(br 86
(br 85
(u 6 9 0x1fd153dc39a2a7b935466662d858c54f73bcb45887f48af429e713793e484be57d2f29e830e21e4a580927b59ac6697cff03)
(br 69
(u 4 6 0xf71ee7703cac4fa49d1548af41fd22af)
(u 7 11 0x3dcfb56cbd40cd69f13b649f6a70d67da3c30e66398b68197a12e690c98a9ee4659e5b26a12f33163158c92e7632535192a9057bde4664a3656119589a466cb4bd7da0c3dd6a4b50364867b34649334bac419f355a854a3d920e68f2bd1af79d90159c9994e325198093767c84a88cf90a02cd0c99a8cd324fe15ec954839a3ca8abd1af70973f8978cac6b614e4bac4679dc1a5632d2f5f67b)))
(u 7 11 0xb50e32b0feab0acc345661b2d1dcbd58bec54a027b84bac48e8f78688b46a9c679ee779d92f2c44ed4f2914ecf152f719e7b96c575272a6527b9de5a0b13dad49707f80aae0612ea51924bac42326bad8c995846c8d1911e4895f39b2676a9035b3d5224289b3c35ca4f746ad43e929378833faad26d1))))
(br 103
(br 90
(br 89
(u 6 11 0x10166cec2d8d74b2ca20425ad12ad9449d4501a5a2c466963ecfe4ed210f243d2d170f04d519a5a4e714c84c9c416e968d5cabc909239789dc649088780cd69703)
(u 7 11 0x58c3c57c0422d4e2a4624aa40a7c1e51a8b4988d1f27d2330d57822d3e7d121a0c3416d3e8f81ae44f85f5780b7358195e9f41847c0caf6189f0e61018196c73468fe8102da1c73408929ad22a949ab4257210d647d2d162f4854f89392705b35d2dee0d6568dc4781a341adee23e06a91164654b819fd26d1))
(u 7 11 0x166a90a9314b949936c105cc0d66cd14b5980d4f2b931516226bd435214dabc59a422e58244c26e4721116538898f25b59d2d5e0b30f30d5cabd071919a2b445b14498f64656145ae55e172c1166cd0b33d829ae4b345abd1a09f29da2c13342455a4648d5cabd070f16222d9a1acb13361efb))
(u 7 11 0x9f09d1038cc053e2752e3ec90a5e972670f53b048095acd11e4b881ab53a0ad2e51f0380ad44e9191069d5693b4ad4e2ac911562ae5e89b258aaf1520a986ae4c509729cde1bd354fcdc62cb5562432d2e56a0f65592f3f2772f07b568ab62abd9206bb5a2c2bd8aab08d9897226a9d0a734aa5a22a4af62cee1ef7)))

set_option maxHeartbeats 0 in
private theorem b26 : ClosedState 218 (0x1022000400000000000000000000000000, 0x2000000000000000000000805fff820800000000000000000000000) :=
(br 99
(br 94
(u 7 12 0x134632ec22626195464ab0c44889c642fb18a392a58a269a43e167309951962464321138cb0493ac69a2366e33d0f859f44151354846912c320a730e699308a940a02224449052552ebb226cf488464da3c9f41fe9769a169121627da60c6959b4558c9cd62ad080a6493a2ab13e82c363a0985011234592a44ac4e622c1be2a15b3b8a26f91a8c08d8f37a7d22c5)
(br 59
(br 164
(u 7 11 0x13f4aaac67a94a906da6a3a22e5ab1147145768a90111344c2cbb0be3fac67e49c9dc544c963017f8368f23291aa967acc2455213f55d652a8292712737d3c414df3f096b068eff518cf12daca0b3f14751bfd62c50de1be6e44d376796328f1b14658c9dfea7)
(br 157
(u 7 11 0x2a433eae7f89512f5b3dac424f47588ff21a92cfe2a85899086334b6a967acc4aa6292a32948ff2b6494ff3f8a93f095ba937acc3e1612eb107154a16cd10b9fc4d9ead07958905152b15993f43c4968eff51b144dd136788ac9dfe2ba86ac44a6aa86a335944e1ea7)
(u 7 10 0x4a48a82f92b6da3c9c14f7b95894d8e6ecf1278a8a90c595c9e8eff163316b60de4394b37948bbcde16314aaaba2baa98695d436eab12324654e162955697568d6456b368f0f24a226a9868a926442d154ca0445626912c55a19e44e166d20da2122a321c7512a8b3123fec292c158b3f)))
(br 52
(br 150
(u 7 11 0x42d13311629ac3443d5258c64899314a8891ff2b8687fa1ea927654e1eb18ca9c22acd548719889d3e50220b3115944e1f614884b3fc40a1acd322b8a1a8c915576633b2ba86c3d62ad082d85220ff32912a36084b3fc5194f3b43c52a2d62c520a25285c9d1649c62cfccf9d8c50955dd6433cc594c4c4386552ac61ed1)
(br 83
(u 5 7 0x12b44c5bd1e67cdc4651f271624a519aca270f17559d462b30d58a0aff)
(u 6 9 0xa6cc4a8c342c61b190835886097d462b30d59b1428d123f8b36299e534fd0a98ca530d47562d10589eca31ac4659e834b8971463da1c2d9fd6626e89c2c89a7e9bb3c4fd0689c551ead)))
(br 104
(u 5 7 0x1372b6cf13521ca59b96d93ca423e4e26f598786194a43d6445c4e7f0b)
(u 6 8 0x33c54b344550258a9429582112a50be8758b14448a922666a64e226ea3b3c1129998c2c11f7f939139fc55022a6a511e8721e9f9cd62ad)))))
(br 103
(br 75
(u 7 11 0x1371c61ac105ec35826b1f2082895ec1408945cec851de1a26d7ab109f2d6762c65a24499a8e2c66e24c7326e5ed35eab4408b526df2204f927c524d653866d253b23aa5264bc257478294758892d1d3597b4c9884494c8f40895b4d620a78711ba3a7f711032f4db357ab9054c15821634909b2d09b26a02bd5d820c8235c142f4e6b126e3490a27e4749a1d6ad1)
(br 93
(u 7 9 0x43e5ebd5241a32fa484fd52ad3465a27f49b3a1c499a22a47f598d11a234527491a32d439492b444eeaafa92d13bd1c4495a4d51d689311a31d26243e3a77c785ea1aad0be45856a1e1ed19688929f0d4041664749ae45453e21c77548792268d4db469337)
(br 105
(br 83
(u 5 7 0x9dac425a879588dc15f34716aa590d58cdc436764ac95c350a1532b23692be443c35272f)
(u 6 8 0x17a4fac4338b13b89b8a44d093869c50ea90bd15e6e1630d2f4eead0b9a1d3626d7a152256a9a399c256cd25f0d54a1d26b9))
(br 135
(u 6 9 0x1c526c5126b907743acc98a1aa717227da244c32a2d4ec115a6888999c42a1d662328b0b1868919a9cd4eb512612d9b9fc5499d66cd)
(u 7 12 0x96cdd829b0879ba4c0a949ae49b43882962414cac12562f5478cad54e0b982962c108759ad45246d59b367e8b18a6689b29d8214e30537470a71829b45cdc054cad6a8b538a94d843ad4cd59d5d0a4fc5c9674716aa70cd3045c9664394eb5a387f9bd242e516608b321c39a9d6a19d9b574984d9dc6096aa70a75a99a670ee16677a38779b8b553a2d7b1b)))))
(br 127
(br 93
(u 7 12 0x2cc54cd44ce8f0d14d93b442a44392f0d5c897688975145a57b939fd663145463aa912e6294f0d05bb48972e72751a8ab31453e8a2cbd0546b450b490a4cfe4e14f0d08e14993ac4ae26a8c9a49b4b94e2a487ac50eb3a385694f0d99cb4628b3266a8b464e167370896884715d67274788cb04b108e5466e8916254d3f48ab426ea29aa3231f375264ed14b818cb351a648a8a4c1512a90de32b054ebd)
(u 5 7 0x4b99a29cb53357b011315e94993c5427c45aa654d5a975e85e926972028aab443b161ad3))
(br 93
(u 6 7 0x2cc4cda225f3762843acc99887a3b452e15af953cb49b892d464e2247d2b44a8fa61b452e4c4c10c62e74737b0c449cd4ebd)
(u 5 8 0x334862f696b385a5c60a9c294c13e58a13b9493b99c3498ac22e5123bbe54ed3)))))

set_option maxHeartbeats 0 in
private theorem b27 : ClosedState 218 (0x1002000500000000000000000000000000, 0x2000000000000000000000825fff820800000000000000000000000) :=
(br 99
(br 129
(u 7 10 0x7b92f2546412725435224395f53c18b193dced0b12e1ec9191aed1f3706f978977f9196785aa9410b3dd7e6f5b030eff478c94782b3c9d8cf12c7ba7c8d1f2b20241443cbcff9289388724e7da3c14979ff239592753c48c83a3b3c24c9d6798a25d62ff8c889434416de8f53ca892585cbe6eb3)
(br 73
(br 155
(u 6 10 0x9d89e4f99e157131572737a9c0de9e89a768327627ccf226939bd4e44cb1598c928eb547a9493877898b54652b44e922568f0f695acc839d9f413b54cad1e2ad060dac916254bf4ab9856687)
(br 137
(u 6 9 0x49c7e845a774d3e8a4d354b2f05351a911667d9793120cb39fc145be5e9f92127e92aba772310b9c8e642e4a42cf74592f4fe772d)
(u 7 11 0x12554b244951a93ad425c9197862a1b23276528e7197f824f2f36a9496a4473a18368c2a50e264a449195673a7a9c1b48d8c8979acb1529232470111620e77193e89686d8ccbd2743acc2c54a1c5013e8ab25d0e1529119e7d2cea7a1d061d46496a2a50e4b4e72507b9ce460dac924ab52d9073b479194142356a3088d1c4daa520a4bd92910977f9cd4f2b)))
(br 59
(br 150
(u 6 9 0x22e5f472869bc2c0bb43acca7878a709b434dc21e1e9dd6e5f0d10f4bd4e244a514743ace9e0a7a3cbcf7a19472a6aec2e6f2510d2ce1e1770f7b8b31573f85846aed9f13)
(br 157
(u 6 9 0x2c48d3240f75b59a6e25cc92354f0f053bdd1a29cb38295f20d93250f61ee6e2b66519f571ec6299eff5988325c52a354f1920a6489129e1f13)
(u 5 7 0x44c045591346c8c42e270511b7f943938a1c4ca70b1288d6b39788dc055142e6f19)))
(br 150
(u 7 10 0x13725f3b11e59839d6d4f0f0cf5984baac1ce1f5b15256d374bced4f0d19e1ee73478a3a172745cac9b9060e6ad9acab0e643aee1e49cbb45c4c33e563dc872943d94b372167bcad1e252a559855a9487b2e471a12b8da156a562dfc52acc39a0c868f742e625986f0de87156a56297e265b)
(u 7 9 0x26e8f19e62acc4859250c3dd6e1e11b2191a9c26e7b4787fd245492f5b0a93dcdd66254b520c3f458c368e9714a7fa354f1912e46458c1458b251e314f733d0620c7b28c64ade9392e8b02f7f9cd4f2b17643cd65988d538a7574732a50713)))))
(br 103
(br 155
(br 93
(u 6 9 0x2d44ed0f469dc173234651a4fc58a2c774b88524c3eaf56a8f0f20f319262999359d8474c6932346826cb48684d98af52e9b0f22ea412769695d494685710a49a1d6ab3)
(br 90
(u 6 10 0x9303fa14faa305191eaa10e8b28e1aa71464ac95a2d0a5e87f12b2da8d268f1ee1647d278939c843513c48fc53d1d054291921cff1eea5ced2e8311b3f87921d1611c7d04b42a1d46b3)
(u 7 10 0x9344cdf05234971661372d5884692e9b5ea8c4ba1e23c4ba6d5212e17b2b82a3c4b52e1625ecae0a9b12d215628351bdc958415164e52751a6d1a20a8b3dc0b6a52f53e53c3c102611a65a1857aa341882946a710d9da0c3e92d86a6d2ec1)))
(br 137
(u 7 11 0x1265189db0536f70b39debe1acb31de92bb0afa92bba38bd4b64e41c645198259c10ba49decf3f27f2717aa4d1d770514e52d1b2ee8e1f458ece6b08786cb41f52618bb3a4cd74b7b84717c49d9c968b69192d52696b393ad43da362cc4f9dd7624ebb9683bd1c96ac223662f729e770f)
(br 149
(u 7 11 0x25c21e0ab309b0bd4da5e46136b1136bd2a60af711a4b52e21a35a5d4e12f2314e51c14a3c6506c105b2f52e25d160be7d093dcd4b2da1d460a943a8c46952f74989308cc0d0ea301a50f473fe32974194711981a1c28c8e28c51e328ba5c9d6614b93a2ca5a8c9d9fe93a5d4eb5)
(br 89
(u 6 9 0x2a40ee8da3aeca390f4394eb512724f235a852e4e43ad64a27651a1e81ad45a8571dc8746aee3367051893c0d0eb5928bb17a293274992781ad6334f)
(u 5 8 0x46492c141068d91993a2ca35a86b23c28e1f0d063182774b86351c66b6a7)))))
(br 93
(br 127
(u 7 12 0x9f428ad34cec44825d6c3f91a534baf4545339284bd6e33030bd2028f17c5aa2446b049d8bca3d314357a1930d81a5e6e9b08d3191622c9f5250a1239288d8cd6c4b8d23dd37375ea9c4960a48426e978197b2514e8ba9e316ce057526768190cc59bc66a217b2518aa48ae11a69538c511b494382ba935b4bc668e25c1be3249c9f29e47674de02b3)
(br 123
(br 137
(u 5 6 0x32496c3c5a9923269e1dd2d2f61ea71363b8bd3584eefa8d87896d6c4dd156a9f)
(u 6 10 0xb913b91c04234a4ad49706c9493a464c4573161a31657122c592cdc04e4492f0508925e4b23a19052d4206c595c23d7e4a86a5e6e9b0a4d0e464b4469dc5aaf64a11b0f3161aa7))
(u 7 10 0x202b5464771192337d378b34dc59c73199a889d94a2d2646bd1f32d2323f410eb348e328d428973e65a232972ac44d6a730895a92e9b5ea9c9b8ee4dcb344e5a2cd135e8b9a5a9dcdc464828eacd2e25c4f9668d21a4b887469dc6915b438871462d50f0d44d0a54d1944cd32d26225e8689844aacb539af54f0f)))
(u 6 9 0x4ba9d0f10f53a06a92022ad4e0974297aa7879fec120a20b2512d2764b4353892aa48683f8eea982a6c13abd9293b86a9e6e4b4468a941cec53b2626f7))))

set_option maxHeartbeats 0 in
private theorem b28 : ClosedState 218 (0x1102000400000000000000000000000000, 0x2000000000000000000000825fff920800000000000000000000000) :=
(br 89
(br 99
(br 87
(u 5 7 0xad67c65234cad449d2612723528c39bd731fb234c95ac9)
(u 6 10 0x9705197aac2d4c9a089fd5495c86461f632334938fe97aac33d12b525f19a48b532422c93c865e56dff19aba4c4799e324ab48c2570b6190b43cde5f03))
(u 7 10 0x52d1914b95b242953e3255f1704ac655eff11a484486ce978c9213f59211a11b6f8c96a9f0978c89fa072364abe2e2469faee972471713b16c939be3211f2729e47670bd8ca7e16abd4ee4f377faec0af275d99a1e41e4ee995780af6793a6ebb01b68e9946abe322162bd1b2b2071908d42ca5c9e5624621e96af568bd28e59e4eaf8ca645393229c8ed2c23cdd4a49c8b24e43aed265e92781a256acf))
(br 83
(br 99
(u 7 10 0x3ea46970992c4da4dd82ab19ed325ea18aec6e9e2ba7d434fd9589734c25d2797aac5292249cfab5a4849e9f1b25f0b12f8994b2baba4c1fa89558609f460ad66e089559cc5a9f64612ec3132449cc2248aac56a7d8caf4232127459c646b15a8b142d2b6990b127a7c6c4c5431f6e6294fdabcad92af)
(u 7 11 0x2f45cd0d64abc116c14ad2e304af8c89f13e932bc3e88c9f56244af56acf08d254811128b8b84b957173b90d21a34bfe7614390c8c9721ac95783d8a32325c4666e55b044a8fd2d6267f9ee895eaec26e9f292565219dc359e123afa6f2112642c343791e214934fcadee1825dd3cb18be2ee92850b150d2b409234aabe2ed3))
(br 86
(br 99
(u 6 11 0x119089a492f81aac276e62be06c919e57b4c4657a5792f8184baf4156bbd7cbe4383dd3523a7c0e6e831a65252b5789734d7a4648c8f769cac85890b4eb73781a3c5597a3255f13)
(br 103
(u 6 9 0x21a5eb4c579768c96b1309b4ba321ee1036d20d1f035a8516067711f2713623c9bb4871a5bdda72b02c6929db4cee24d3e12ebb132308a33688d48b4d7b37)
(br 105
(u 6 9 0x1032869b4ac5ea0618b2b57c5c17a8fa189b296263219d936972761b57a8f9bbfc4f89f9595f207370f74f07958a7c7fa5d36175b48bd91d0c2076f91cac1dc699d97a81cdd1ef7)
(u 5 7 0x9bbdc0c53bcac86c4d92af12e8c89ba6dfe05ecdd4347c8deebb))))
(br 92
(u 7 11 0xff3dc7b9039b9173dc7bd3c81cdd3624e247658babe26bb1159587729e9b8b82069b2fd3c959478184daf44dc0ede40e9e8f7b82f66e8f1174388bbde864ecbd9ba6dfed3232435a615ebd464b58987bb042dabc22d36972063155f190a5de481d9d0d4184f88d4bc0d1eb51362d647af68e17a9b7bb4e5621a9b24c1dd3e136d386cec0fd669ee25e429b69af66ecf)
(u 7 11 0x192af18218257a6c8f9195664aec4da5626c4dabe2e0bd21b75588bdaca6dfe23c1dd3f2b0f6488a79fc3ba7d622569ba7d829b7bb4c16d5e1373540d0d608af3063212758af42644dac57b370bd5195e1dc9b58cada6cf1032bd8258858cdc58cada60af588992c4ef2b0af24d624cc4d56c7)))))

set_option maxHeartbeats 0 in
private theorem b29 : ClosedState 218 (0x1002000400000000000000000000000000, 0x2000000000000000000000925fff920800000000000000000000000) :=
(br 98
(br 137
(br 99
(u 7 11 0x21e62a92822b6629115b51e82588329225eac456a9eaaa3341879e446c53a78915685f523bdcbc24eb665e8f3f9591b0a99892da78911cd12504adcc55b3b87854cc46107d49b048a8bda3ac632831314c8af53c29e472b1375e95ead488b34b459a4c24d664ad1941abd828d14a348159313088939ac57a282710b32261eb10fe1feae96b052612ab12622465f1b56221c7160a0d5eab)
(br 103
(u 5 8 0x2bcc1464519822573f29c8dd1c3e51a37c9d5f0506ba5835a345993e839da370f)
(u 6 9 0x131518c943d52f7037985060c283988ad464710a238cc5922b52b48abc3f9fa325222f455a7c55992af8b9271674727c2ceb6116af2f68ea78789b4c4c111b0f05ea3d122be6260aaca7b25eebb)))
(br 140
(br 96
(u 6 7 0x15e8d0af46acca709b4f8adc351753b4c435365383bb4c8d20e56cf09a4a8fd10f3741849a1c2551aaf598474fa932bd4ec7)
(br 88
(u 6 8 0xaf20c2953e0a341b3e563fc36abc86a56cf4d887c3491c5d4ed316687845926a7698a70933eacd562543492a44aa44de466787d599e4228c221d669b9b506c7)
(u 7 10 0x5d98ebd0bd1b55eb901db38cf3aa7642869b3d7a2cc41a755ea90ada2a779d829d3a59aa459b255e1b4518a34cc348690d3b8a34160641486a1d5ea9a898434c86aec4eb1d3211e4dcdc7ea5a95192a75485eb4c5eaec5eb1cc917657ae44adfa1a664cee1a106a32cb055e94b96aa4a221b3b2972d0af86ae431d0645d4b9689d4b50d57aa4c331)))
(br 105
(br 155
(u 6 10 0x10ea37b99e21d8e21ca54fa0c4ecc22e68211630aa6623dca8ab6ff48a3c2a33b1832d9595a4ec48e929dd4487d6cf73ba9c30dfe4744fcadee4c4c12c59e9b)
(u 7 12 0xc71525d93ef709f2be2e3fc8bd8c877b8ff15f1722e0bec6103b48ee7f33c8a43bde9e9b0af8b8325ef612b61e3dc9d89799477b08c956c3eb62eab392d7bc3c919574295e96c5c605619692604b8d976715786526d0b2fa7a9c28d0e276a09c487638af14155d5e96a9e2e27c4d6076916298cb433e5a5ed05ef2b))
(u 7 10 0xa313729dfebb0c159d463049197b1c2ecb917691538c10875dd2c60cbd662ec5d8b163accf226ecf16b458af8d8b13dd2f9db1d070f1525787bcdc4297aa75d8930b1578b13bcac24d0eb30e6a763aac3dd521847b9c495a455e13659abc9d8f757a9d76c9))))
(br 134
(br 89
(br 103
(u 7 10 0x226af28cb913b898ad90aa451d2b4de4226ea997858b1d0719089b2a8e19b3b13ba891abb9b831cb622546fd07715f5154877225fa4e49baec9baa6327915e10e995d92154a36b70f26a8999a082a92e6422069910a81aa4e23f54714eb89593368219b41a3a251508787a9e9593b51cf99bd4502b5)
(br 93
(u 7 9 0x1033fdbc81d3c91cfc64a2a26e4ba1e8f2f13e3ba5a2a29f5e8649fcfd57c5c379519184867697c6523ad9191218cc0ca3d466eff0afb693753dfa3066a234ba904232974997a990614392e2a4186b7193c865065439851aafa38baa3a12e53a15333b2f452d213cabea30f)
(u 7 11 0xcd8bc54574cd3b8618c8a8a3261232773f8cd2940c26d388614aa1d522bc324ee1de5a2872f81ac460e46324a1cb65e4ac1fac93e9dc3b8c246a266e0ef3b061335fa1c443a25535b87a4e520651c66a2b4979c686c92ac388ffbd832b066a16138cbe872d2a2334e2608a958c8c20ca797c662ac7)))
(br 103
(u 7 10 0xff43c69ac41dd2e18da72f04995ed397919057a9e5e4cdeed34dd3c26b415a877152bd14e5688d3bcee1f1320609760cfc4590703918107032ca97a3c843c8978dcbe322076725ca726b5713baaa82f769cac46ea27b9191070f252486a23fdeed39d8b534c69a421de1e5acec538d34dd5d0a1d48954443d0648441c3cb527cec4854e34d064dd5d2633420d2e2a4854db4d7b37)
(br 93
(u 6 9 0x147b9a770f1a664a1ef71fe7b8ff262f79d88ca46ff81cdc2ce9753d5e14781cddfe4dc40e6ed37ba6c28f0f579433f5ef1317587a9222c771ee25dff494289797469a1e873dd5ea7)
(u 7 12 0x3254660a9c539374dbdc129aba1455e56af5389d93b94a9e1e26c4dc55fe25c2d25f4de5e24c7725f03a788bbfc7fcdd2e9b09ba193b9ba3c09b40df4a542897d3d26a70bead69b2f9574ed4e0be9b13697126a7978bd40c5069f3b47cadeed3))))
(br 103
(u 7 10 0x10f1355d8bb8c82a67ebb82d24aa905166b5a4a142be8d20e1e27c90accba941afaa56a2ed191770507520922b5b28bb0b35dc645dc145d8a97bad692930e67b90f66af45aa1e2530f08d549f247aa820d6af9106bd3e82ecee48d368d2321ee1e839889fa1f670bd8cd1c43e5e247658cc9d66af)
(u 6 11 0x21e5393ef7085538325f243e433b0775596b497b894c8c8c8eeab324b995664bdc598ab232c9909fa15b213f423df37308f55d945a4150f271f26353f1f259e049088d7cdce8e49d3594c3d5ebb))))

set_option maxHeartbeats 0 in
private theorem b30 : ClosedState 218 (0x12000c08000000000000000000000000, 0x2000000000000000000001001fff000000000000000000000000000) :=
(br 138
(br 140
(u 7 12 0x6f5bc559f69d8506b34b12f3bbf8fbc7a7c5be8299abc4f4d614efb8292511ea751d7c35a0a25cfb24282d7cfe4b4188ba44a7492a662a5f76f0d6829475f47842d3b253ed7e2274b1212da61226a9a5c953357d1c9288799905938a7296bf91d3c25e76566f64eeae2bd2d2f6a5a764a2269d9f42bc82304fb59a095711629e777b0bca2c7d49d2e9e1964396135d3c4794a11c61c0d66672f)
(br 125
(u 6 9 0x81282914942a4fe4f54e15341282a8a45130d07fa1a6a112bd93c04a09024ed8254b142a4e240865cf52548ab44fc8208b9ec9e0a53c99cfd0e23d4627462a8d7ea1)
(u 7 10 0x31497a46a730ca492f157279e9494f58b41122227415f8c117e9196951282a915138a4416e763db064660446b046693548d05930d14f919231fe86504506b2b6a9f239a84ea858a16b82a2c2833d53e0a224711fd934b08938aae4f0109d5f92354856aac85afd2217e712b5920bfa587da08b6cfcf7919842b55645a169112d9eb02488bf3ea754325)))
(br 123
(br 145
(u 5 6 0x344b73b0c58295757e0e7b08d314a98389fcd626ab)
(u 6 10 0x4c421691112a95597f0d12d8385fd1450a0a5fce41c4ad489a22743a9039ea45432d85c9413d53a861613b82c2e4a40e024d50b4fc55ccd4383c84559921fa93146344b73b2970b28292aad7f13))
(br 144
(u 7 11 0xf514145dea2b61ad570799a749991345e7aa727a4f55a8989ea449d17ea19893d24c752a4a5a0a4f65a910c928462122a12e85fa86729d92892d1d1724c2ac974289754a9c92917188a12ea76330b0a110a45d824d9e82464a2862e216673d1054c87f27caf50d74fa1569166842a6482a442fd22a15e89f48c1f4a1a59fc2325fd2d3e919c53b01)
(br 126
(u 6 9 0x13b93c65172de22cab97c4c868a751ca7a4e3329117868bf27b05050cf60b271059e8bfa3cc6264a452e2e1a34b81cdc51e972f08b50957278cb1458e2e0d182c9e6220b274bc49e0a9bcc6270b)
(br 129
(u 6 9 0xbf13d334bf83c8c62a03170c1808c12029d3d92d2033725b33358bf92599a74a89521ed82c59d9971922e80852da32d4cc689873717f178c92704797e9196cde4b0b)
(u 4 6 0x49ca47a857ab497a26630b0911c55701))))))

set_option maxHeartbeats 0 in
private theorem b31 : ClosedState 218 (0x16000408000000000000000000000000, 0x2000000000000000000001001fff800000000000000000000000000) :=
(br 144
(u 7 11 0xf2ad1395989f4e54e9d04293a6b2cc7d53b04227295d93a4160240450e2ebb5f82b57e2361ebb6588291a712a243e6a69de48f13a7d0714e95b3153a4420e9bc154e29e520a3a362f1941453aa30f5daa4093d960f334e8c318621ec335d2d3b02f61e839b94b83a2d9e157374f448ab41760e8992734d22bd3229ca7602464d324e8b1224e86b42aac26b3d87cec99c6d4ea1)
(br 135
(br 98
(u 6 9 0x5f53a84a09418ca624d4d1119c695a81a892726b139ca744be6225f31a28a14c67204f439193cd2c53cbd05a8aa446e1a273279a98d4343ed3632c1)
(br 83
(u 7 11 0xd342e72a107d2366226685c6c6995f279c88932282a5f5108d6494b3d96a4493ad23448930893cc5220a393cd531466a21026892417543695444f64e4c5769196893a6a6306350b4c449a2175428d9ca7493831a8d059993912f1985853e7285cb42860b279eb04416a225eb3a8c4b66305858b3a8c2745ae635196c1666a9)
(u 7 11 0x1f68356c98a5b37156d112d9ba8424f13468e2548cb9992d25a8d4d5279e8d117c5692d5f9c496b2ea2bb1763352d5685d632c11f72d508318d146a7566cf036cb5f619ab6bec4b5f63eefebf3888bacc28e5afbad8bf1a25f9b42b51f339b8cd46498a2e335f668cb5970b)))
(br 141
(br 95
(u 6 10 0x42ccd2168090121ac552b044995112d0fb46cc6a3175da025749db453f45c9dcde16911a2929f6272a725ad1979312a285cb62e34d0b135a8a8a29cd19cb166e9d)
(u 7 9 0x40460952c511980860a2cd162c4c948988389bd22ad5d83fd3d3f15260a7d8afb19aa587f2bc6291394d3e4e226d153e5eb324e5789bd3e261019ca8f4f09f1866faf8c5a7cde0a13154d744e90554d45451019b8c982ce457a6ea7cb65ea7))
(u 7 10 0x48a84a90a7489074dd430b26606323d3aa125e9185c9414f0b97c6441cfb85892c1d424649787382a6e0609be0b5f7dc2d4e1377dc2d13226b366c9c274a9a2a5a4dc32d439689d17147cb66f251059bc9e1628a2fd8230e5b378c8bf0c92a49da2c95292965fc64151a7afd7608e2e996bf85cb62f03))))

set_option maxHeartbeats 0 in
private theorem b32 : ClosedState 218 (0x12000408000000000000000000000000, 0x2000000000000000000001005fff800000000000000000000000000) :=
(br 137
(br 98
(br 82
(u 5 7 0x1452a45163687b044f4c88c3390c33150bf42bc93608496e26111945b054315)
(u 7 12 0x8104c952b37d9568532c52e2a17e99156d17e8505333b87a4c43d82194acd04f743e721a486a736d283317e95928e3eeda496b2551a62aa112643c49a76721568517e87a4d82304282a29e49d49acca70689833d49aadfa18480a648108d49b062a7d0aba089d1394e9527ecc4418b6659174140855a142ac933ea35823049e97f3911653bf422caa34c5542af))
(br 138
(br 80
(u 7 9 0x2472f43c9187bc8e6a29c4e922ad938a0c9c46d4f2f8cc04578af878a7d050f7b89ad050f083239fb2c6188cca61e09b7529f1b0fec110f2ba764e0ff23494858ff279fbec4f66a13b358c89295465a9465a442ae96a09f5ee2467f216a30fa7ba16145213faac52922265493ea4e7e5d462cfa570aa32d3b528c13ea641f4a71fe3285abe5ebf)
(u 7 12 0x558ab828ab91c9c2be5f1921efb17a22d5e1dc48af5f6ad0879c682609494edf629252d5f2780acca0a020cd91cfcf742ca0a4280cd5194c9215483de96ab0af56ad49fbed22cb27a8692919657cd63223c9ac3424d7665d0dee21a435faa1c8d214967e46446676932f450532cb0b3182306ae7d8cabe5ebf))
(br 126
(u 6 12 0x43d392eccf42c142a79ea1614150cc5eecb19651d764bd214c6161133143432d4a0f4611ccfaa17bafc4294209f89f6d2626555e6f0b3dc4eaed0e2d493a0a49d319bc2c2857e5abdcfad1)
(br 144
(br 95
(u 5 10 0x24596f72ec3e8a71a4af252cb56a0228248bdca750cd480c642f4b5336aa13fb2c1c5ec5e970b)
(u 6 10 0x1570cf42d43651ee858915e8a5c2d5ead0afab9374654e04893aa193a333d01fecb4b4895f3556c0411b0f9e92921e508a755cf5019aa162be32cb))
(br 123
(br 154
(u 6 9 0x202ad0c1296b5a48b529ca2a72919db445585a87d48a4c9ca86ca19b4b19b454e6921946696a1f5836d182a709325976919dafc16a91a5a1e92a62cb)
(u 5 7 0x125b6b2c4e491d165227b390bf46d1662122bf92d0c12555848c9526bfa59394c66f0b))
(br 135
(u 6 8 0x9ac3531464669192453924e8cb054f3d08cd950d59854cc5197d9355948cceda2cf0b332e1a284adb68b2a84af938c111b3109146996d11821c893275223054ea19a829542b4b041f58268d163329)
(u 5 10 0x828c92767b0115ead1f65f829cbb2ce8efb3459e0a2d5ca2d25a3279489c8b313aa7a2c9e031b)))))))
(br 102
(br 128
(u 6 7 0x81c8ca7a5f1519632d222b593210b56588ac0d5a206ad38d0c2fe36192b32fe430b1052d45295ac91922d68a8aa256727)
(u 7 9 0x13ab322e5999731096cf522246f729327a8825e176324f3d908c345c879dc64906af2167bb2e62ad0bf1278aacc2172d5990b65cc512454cb1512a2812467a2170f16ccb98cb55afb1ee0e32d7d81c54a8928298853e831538aa5660514ccc4265063dd0b9b984454fe915f838ced3109dc54e2a90b54ee2a0adb1aac3295ab57ba45970d))
(br 97
(br 104
(u 6 9 0x29e161f68a912765089eacd0781a7443e523ee369385d5430f40e32c120e28d058d87d947594148c9f73d87885c1def2d14229e32fd)
(br 89
(u 6 9 0x50c3d9e2862a8741414ea1878286b2cf2b3154390f82c341e61e828cf42e430712733d4249d5e27457e6f590ab9ec9e0701)
(u 7 12 0x21667cb427e021528767c6c4f61667c3c43eb216a54a1e9e4950193c545797a42d1b50915093dcd3b4b5430f24e24f15478baa7b3b214bd23218e7aa187a8c3246f93c15f6a726e2754e0f32d4144d65292bdc5d9522ec9d2a66224b7350c509ae4f21838a12f421eb29ecb433e5b1b21e4b69e939279dc55f6ad)))
(br 87
(br 131
(u 6 10 0x1e4bf1ec5399e3058b0f10d948c591a4af7085afcb38c85fc64fa13a3ec86022a58b45096904bf878411964f13abf90862a752d4844b596a97bcc44848b568791830562853c3c2bb01a5c856727)
(u 7 12 0x20a839dd3c28eb719027c9e3646def0118256c4691541d3d020f62dc3c879473108dcbc21d2653c3e774f868a5a372728b5b80acc9c9fa23683126599074f07641dce764c49dcbca09038b8206df1543e7698d6c98825c550f9dd3e320b262a7427636276433180afc25ea18a87ba445fa7aa1869590bf53c3e3242cc518b19132368fb01a291742c7e87ea849115aa97bc3490c0453c6662cb))
(br 82
(br 157
(br 125
(u 5 7 0x879693a4a519628a3afd4f0f17e4292217ea1c092717ea1b88a32fd8315)
(br 131
(u 6 8 0x17f194944cc3c8d729978c50a7baa5f295f92d4cc96d767b0f0bb4695225b0d26b0f94829e7a9f26a96d7e4616b454b64af7)
(u 7 11 0x2765a1ee8f2fd6b0b08f2fdee2862acb27a7e84e94f0f688143598acbc2666b979333ca430f658b6c0c16da894f9ee3c29cb5496db598acbc6893d0832da7c3d7f1912f10f68bdd4e46c8acbc4c98b0f5989ec3c8acbc5665e0e32d87bdd962375112987a3646ebac121e51d518dce43debe1eed1368f74ccb415f30e0571508a760c557f0d)))
(br 147
(u 6 9 0x97a9c29e32d112f4854e4bd4327b3759c040c162966799e87925a6b9789ea4aaeacc2027f2ecf2ad90c1c5383467a85a486086b8acf5425255922b4b0c18acf65afb)
(u 7 9 0x16653a92852323f61a4860e19468b2519b285fa44fda4a4c2370d4290190817f5730c35faa127a5f8a97b88c9233d909facb12153887acc43a42cb5d90f20f211f6a321e878582ae1a83b2dee1515d9077b8d154483cf48985a4420ebb448f768a757f2d)))
(u 6 8 0x7182d3c8dcdd4f0109d4f642105b6c3da22624b67b0f0bb819432156c1c1469ecb61e1dc5daf55a4cc69c2d011494954715509151430f11e25b3d87a8c50c154efb))))))

set_option maxHeartbeats 0 in
private theorem b33 : ClosedState 218 (0x1a000c00000000000000000000000000, 0x2000000000000000000001001fff008000000000000000000000000) :=
(br 130
(br 81
(u 6 10 0x127065ae94e68a6292c8c11a7e923629eeb63f4c55589fdec40d7f5b0579fdad3630461c5493c8468bf6771f1829391f7e8fd4558b2b)
(br 87
(br 149
(u 5 9 0x1479dc864a515392fcaba7c2ca0a4b2722ac5037dad4ea088aafe9efd)
(u 6 9 0x53d2129e90c9d232525764690c1ca3c34a0cc4277595acb59be82163a7df5231964ddad3218c65d4d4f1f05fa465a49c9d97ba3c2e4325))
(u 7 11 0xb920247d0b3f572ab040a648ba7ab4131a7c2cfd5587306f93aac98a2a90ab58642cab1023ba857e284a192122b3d93c0434883a8523255e91562a7448da23444f9261fd36bd50824cd630cb69f5c827e769590c8689b8f89726c4b9ee577b23e48c97959cd4ec1)))
(br 100
(br 87
(br 69
(u 4 5 0x9ea571508195c345fc3bd7e8313)
(u 6 9 0x4050d0a148a560cb50aa4838f641a044acf65588d659de826f03dd7e3e434419968118e6616ccb18a7b0c53d9dc4898e827d113a989e0834f2a73d31885a5c499be56a7))
(u 7 11 0xfa4b46124d16ab14a256932854ec111656868a4cc35f8969a48592b3d916a15389ea622ac2cfd1428fb15569d22a56831448c36826f22686a2d5644c2b47745a9e6f1fc55c7d8644c3295a95c354ea902db5b619a31f8181dd03af94f1f4ae2a29c18c778fb0c9c9fad18989d8bf96cac4fc5b2767761869538fd68c7e1aa3))
(br 95
(br 133
(u 5 7 0x334272a2a764b4b25652d0394a4b370912655e0714894268c953b2d)
(br 81
(u 6 7 0x6093b3507d4d89b1876d8fc0cb5a7625a9729a9bce6570d06192987150c11fc9ca2a8d9a895b0515628a0cadfb13)
(u 7 10 0x24557412262f24558d3786a640f2992465563ed15285b09f899ec8aa6d42c123e47c55c4c48cac8989b8f8fd959f6822ac86a267b2069b4c92145457d369aa464aaf24a9a89b13d4dc8606145a09a3232832125b258384b07ea4cc3a596ccb89f1debeab898808fb4130c3890250c962a9d)))
(br 145
(u 7 10 0xa316c4558a27b5d609ec05d37a757a15d83cf51560a6c4d84dc7e061ac7b0f6af1255ea6e0e40495a9c5cc962a9716d81816d269f24a4acf6af0d160a8e2624c9b0b63d8c131536af838809f4a7173258aa344548d2a57224b0744c92c557a41c54c4ca0c558aab)
(br 85
(u 7 12 0x2d61725ea2eba61c4c2e59a5453154c344785caa4df0b02a50b30abd9624c4be0e869bd7a27498a4a86aa5872d1724550d5482f5367e98a9d21aa918a668bd3153a06548c35535922a8695f8983885ec9d3654a463f6b37857838c3552bd159938bdaa30d54ae5260a14e9522742b90d37aa4724cb0c4553a54b166b41)
(br 150
(u 6 8 0x48a62a9091254379c596af09156886d0491449a2bd10d54b0c458de41d150c70b57826cd2455232509b9e8691369192a757a29c26e4abd28c174489be4a19f0b98aa586a1)
(u 5 7 0x4d643030c14866a116a9304a37ec4c7e8fd549830b)))))))

set_option maxHeartbeats 0 in
private theorem b34 : ClosedState 218 (0x1a000400800000000000000000000000, 0x2000000000000000000001001fff808000000000000000000000000) :=
(br 137
(br 102
(u 6 10 0x4d422b1f4ae6a811498690db8a442e43cc35324362ec11370113d4aa0250d721378da56fd2c69b86d043243b89957e1d5d619558b82466a7eaac1f5325cabe8331)
(br 126
(br 152
(u 5 8 0x2371f30d74a4a3f39272af2729d2821228d505a2bb)
(u 6 8 0x12b14191a571509123ec1868a5244a4e054232c87c7da335095c352223ea36882a98c770c648f0218cfaa307d9ea75433905ae04fa0c3555c8771769513a1f4635191557a867b21))
(br 138
(br 160
(u 5 7 0x8fa8e9b2b61fd6a4953a0fa5560d0c2867a80a1b350c32beb2a28fac5)
(u 6 7 0x9ade44eb0c629212c31f9ac3c959359483fad56192d2c46ae62bf3d4096a274c111a305429911a4dad6ba50c48b02a15864b23))
(br 90
(u 6 10 0x1ec2427baf87b9aa350b17b16e7665a1620345485362341f6773542cc35d24a4689322f25858931fc33c9da928d4993cb28b4a4e76619ad2c46824e7e6d27d36bb)
(br 96
(u 6 8 0x28729252406434d10b9488d50d0b90cf42754e1433b47da22934518b390a19d8c58fd74fb3512b4a6d24a6ba26c47c5e4ecc6a52441b55d949f6730d)
(u 7 9 0x4c44f10261a5abc98a7a0b33146aec8590b51868a3577392166296d50d0b9e94352c62a874192849543654ec51a8287c7e6a2028f1a292d0c57b142ae5f41c409455f31a2a748584d9d5353993542cc22ba8d42c3986d30cd55e2b45052546a445362eae955929b5761769b13623e715dd0d0b1224ed1f53925a0cd53b21))))))
(br 102
(br 134
(br 72
(u 5 7 0x24c558e427cab1cbf416d3ed304c9dd5a1dd4a559fcb48ab9e9052d5729b)
(u 6 9 0x952b4ab26c2e4fb410a540912c311f94857a549ba7a631710144869e1c7f40ad45450223f6b45d8246e82504a8a042e52642d5ec1a789b0c1949515063e7f9d9055043fcb66299))
(u 6 10 0x38ab48aae487a2f3111f9e823652b9ae9291371f6196b07246277158f82acda57c5cb516a47c57cc62f5f4691f30c44922b515544923171865a94748d558bd44988b52363f5f4d9152aa98c5da701))
(br 97
(u 7 10 0xb511742d3ad101ae6f219d929253454c62e040ce53ac58dc046984fe6b0b94842e772d27745928b9284af274809734513b3190c1c2bca3308af7e89b1faaf1179c850e049796b4d2220c9b2375926a529033b5ac341227f9a98a53d317e8913f440d36628917ed641fe2b3b5186292d534f43155631636594fd4dd64ada37312428aced3a135808b918597591533fced6b1f)
(br 92
(u 7 11 0x36abc949255da442ee1afd20247ca394a49ca52b86b04958d11b6522174b29a9bd74a6a171592ad480869c0414f0f0d8a90711b0108d49a8eb5c3582243054548aa420ea9b34ebb252ba61cc18a8a3ca6a30d5acec1231742d1522ed192848ca52527b21838d3242554b2544486ab5f358b547a3603450fa176af46846aec80a4a406ba6d9082be9f0d345fb31)
(br 87
(u 7 12 0x1254a98b071553163623cc595c048591522ac58f8319254986324c4e1fddc92d1e0e2449a98a6106289eee1f91fafa9c469362bf239aa642f53646ad60210b9292596a44c3899b88ff1513253b04304da1fd024d4c6b586cec4c8a2a430728a90c053a7e95113b8690d8ba4b390779289b8ba5c46a1a38885cb55a4aaed2331)
(u 7 14 0x86bf4265769111f4b4d24989750a74ae850c35fa34486b4c29d1a96aed221fa64c7c42da32d4e8c11694b496318451ec3cad29692f1e0f250a5b0da395d18ebe990915d834c053a192aac3582a70da34ca33c8a710796985224053b2509346846cd53d2724a6bb0d608a2a3492a0f2d4eb4420f3508d83cb45a617256896d809150fe4dee32d2be1f86951830cdd1b5186ad676a5))))))

set_option maxHeartbeats 0 in
private theorem b35 : ClosedState 218 (0x1a000400000000000000000000000000, 0x2000000000000000000001001fff808800000000000000000000000) :=
(br 101
(br 87
(br 100
(u 6 10 0x9092198c4c0c2a12e69e4f62625d0f13d31d7e7625a85244a998c7c256c54d62a2be8d4d6430112b898fd4b5150fda0a46762a6630d)
(br 135
(u 6 9 0xa92632d4842866a4f44f66b479089ea2c8d52ca0d1e63131319986fa78a7a0e4ee7b7b31c7caca261dc38a2e763f45751b1345c9dcb6630d)
(u 7 10 0x62cd44a8cd3f438c35526f11a234cf9a90d103010ea4dae49a9faa1a0ad418441e62974a883cc4b55685acec4a8a555cc61a53c86cec8bcc5432d11f46850976b221a8d1ec86921929740b77325d324ba38a3cc43b9164aae4a791f18a30df54798aa42e69e21456aa662a137880c842d4a99dc944ce624eed62cf8740c7facc7d0305)))
(br 90
(br 137
(u 6 10 0xdeb91f40d1a29be9e4863e87a9c23f872ae82242859ba96870ca3f6565589ac068a8f2828a9539a86321e8b9485a67f4b92a427f)
(u 7 12 0x5f04f97a3e87a9c404d1278be9724a8092d86a3c548fd26d0e2c26526c8fa243099f3b5152e1538fc050d3fb0c07d2b6a2810569fec6aca461a435152042832f8aa2602cd12618759121494d2c38a922c6db88c997cec1ad1b454b8aa8d3a097caaa868693ccf086d64c99d87d50e8b2f22a09f0b34e4b4f136415fb1f4380da9b92d14929a24d81eaf64322cd395cec4563e257158087d0ce8d92d3d1eb9))
(br 84
(u 7 13 0x23c12e6192925458a0a4a8fa7ae426a52ca61a928978f813745a849767c9454d4e2a70d2e52f1fac91f14325a7b0c2824bc7d721567f18630e76264c3b1a5e1acd030e827f5599223ca726b294861f130c3ae9fa30cae9fb415590d69951484b92b2c323ecd828a50fec36484b8974dab4448b2a5489be95ac39694f186892b4a8aba9093b96c1caea5a8bc34a08a1aec4e1f31)
(br 102
(u 5 6 0x43424c144b986a504c9fe0a1232d43d2ead037af52211e4b9bc3ba4d72ab)
(u 6 9 0x62a94429223f4852451e25f154c492d152eb91a615f43d22c98980da8723da69b5c8a5c5c92b4c43c90c4d31649a6a7096a64a7496763252d98a5d4abb)))))
(br 97
(br 131
(br 150
(u 5 8 0x19a4e9c450a6c56542868cd1a6aa284c998aa420d0e5794e284ee9108fcd52742d3ad1)
(u 6 10 0x8990f5290fa38508e268c3e6b291332d6ba2d68b252825ae6e4dd058585ad745ad164b27136668a0cccb51530fae8c90a9999230543cb5a8c7c4d9a62f54d12260cf5721535926f2713a54cc55b21))
(br 104
(u 6 9 0x1425646f82a6c2764a3061aa71356087ea861e29d93130d6147590fd519826f828c114ea35082454ebb0fe3f54ea364851aec14e360c99dbf576a706f829312075996a6d2f1f)
(br 128
(u 6 9 0x11f1dcd31825aa6c28e3e4eb1447d9206f4f8cd3bc7e0a24e81ad44363ecd9bab4182a19b847eee284bb592b249ed66f828c10fe2b58a9d649a6a7)
(u 7 10 0xa929e46e6e9b21e1bd0fa7a9c548c9438a93f6b2564812944f5fac99dc7c24f4155898bf4a9878a364850837aa4d64da1c50a7d6b1308bb4d374d8fd236a94554e17a57d0498c3c4c55ec91153f546454fd4e8cf3f498c3d52a189915192fd0a18a8c97eabc50830d043ba862a285faa303ed062a204a19ca7421d92176c91467eaacee143054d873277332831b41aa63ec5))))
(br 93
(br 104
(br 92
(u 5 6 0x53a3446a1e2360ac124e2af0598a1afd08d51446d764a2a27ec7e1ab5)
(u 6 8 0x98898cb64a0e28f91c1c12f0396892cb4fd82c7c4b4b5ab3058f8971fb0598a6c514fd182914f85391f43a361e0de7721d9229c53a1cada8a91a6d6b13))
(br 98
(u 6 9 0xfd98a9c34d4f4d9231a74f53c0429e4692c1c8788d0eec99d8c9037a6d464f5fb059390f27455992a9156fd98c7c9ca2a6093110e57d05564c447d0e57d061e10e57d0447c5c8f93d57a9d9313)
(br 92
(u 7 10 0x4ed0313b40e869b04be2b3ba1a9c0df050dab54d899242a72d51b1f13b53d361b54910fa7a14a7abd4e0aba093d87d3c82835ad61f3b8fc34459320438f9bd4e23cad8d21de8aa79187ec8c24e4f415584795f1722a7ea9d922928509f47a4c9f869a18afd6caba0c7d6b13121ae921a08c1246cd27b214c869aa4c11318fc854e234a91a7219283a8d30509347a3f252528fc356b07)
(u 6 9 0x13f4347e4e9b13b91a941228d919931311a8287164abc4864a43c92c1493a632d4c825d2277538915a838936484912d51b2305aa64914dc1602ad))))
(br 105
(u 7 12 0x9b6096b2712b40e4253e2e12748d374319e142779f9030a8dbe46b4ced1f2b8a95919a7ecc44be869b9514fe573b15623c99b3d362575722b4922b3b53d3e1a4ac1268724a90c9d1eab055c9cc249a5c5250a4993d50a9c9488f9188d2a4b5928bd40e429b83ae48aa0e29ca998829d433b41d4a24e2f65715050a9e9e26c43e2aa79dc342f6ba60c1d72c5)
(u 7 10 0x41926b50245028d1fd6b011368984d54687c4d8210626e216827d518574fb37252928d74b49c4d6ad10c1227394d9272be0a87b1460894c1c49c4e1e2bc8f06f57c1c2a60e9312b57a0c43454c1cde43466c1d1668a6e0a41c85a0c4351e1ae26234a983a4d6ab9)))))

set_option maxHeartbeats 0 in
private theorem b36 : ClosedState 218 (0x12000c00000000000000000000000000, 0x2000000000000000000001009fff008000000000000000000000000) :=
(br 129
(br 87
(br 95
(u 6 10 0x1849909949925264972b12612723a79259f818b25404af5b1027f8b8648a7171f49911a53e7a276a66f8fa6c2724cc7c8ac969e1fc9b05d4e6a6a5939a7a0e2f0b)
(u 7 12 0x4f47ac8467a541fd9628cb332d9ea112632c629973d254a31154f602cd4689d315432324a22d175192d203156688593b2524a99c0642c9125a6a5a3f5459e867a5c4ea0c999279297450917419e642116c914723a46a123ea3a0d471914f8c80e26f1f62b4f9593d5044e86f49a663e4b48fc864b05))
(br 96
(br 95
(u 6 9 0x6784dc7d26454358da7ec669e7d216b1891d767619e9e99095d3c16d2685cde324ad0b1469b8fb442753613e1717)
(u 7 11 0xa137a2c47d3a97090c047ed3cde25c9596c85c844b9194e8d149bf63eb31214cc528fc2754a4f8f8a531452a7419d263f53a62d3c16c674998a2a466a42a54ec7cde9b04992ebd50952cf067a865a22e5b0b68d0d6979188acad1f828c30f34b05b3f4d73d0cf50907210fda7c16329f09bc653e10693c659e2b235d6c25cbe25d7224cc54acac284834ea6e3ea3))
(u 7 10 0x5f8c55cc642fc5fb0eda1869bacc7c8090122e89599722ccad2e60a47c1bc7f4dab480896c5e3eb36491512b26e3e47cdf4116353e3e9910b3f86b51837c0537175fb346597a5c8bd1ea23f2192cb52e1259ca43370d230eb27a8275875992cb542274c511545d3c52d21929fc6199a496431f648a2d349bbf4605432d18630ccfa5a1c929065ca8c61a3e2b31f8a93345d1f859591729767c8632a9)))
(br 126
(br 87
(u 7 11 0x42cc50c58a9178f89ea9e26314a78688bc7d13436aac908ba56c9256bf868ab2fe27410a7508a18b8951c61b2d01be9f2785893c2c49d4f159589fcaca0cbc4f6baa0c9e264a53d0b949a64958b34ae4ea78fc1420a89a9d4f958a78f94f5065e4c5171414994f2f22e53c7ec608b82946a718b1706f82d3c19e4d388c1324fa1f43ec4ca762d064e4bc29c9e3cc84af95641a8e6719)
(br 81
(br 143
(u 5 8 0x26d2bb5a9cc302aec73d829598cb4445d7e96a6e1276b192c309798b460b3f26e9692b4ee3333)
(u 6 10 0x23ccf9dc4c33e273710d4668268cbc1dca162c5c8b90d456564aca3cc4cf2831589cfc4565611eb2a8464d2626276a494f3d2d729149a0c5449b3e332713b869272844bd43494b497cee3333))
(u 7 10 0x27e9355a2c99a5c6495f52cab8c9191218ccccfe454989154a63327262869214be333345852e5b314546493196c3424e8fc852f999274be97194baa464a324641ed4f5f13f4b0d1828a5c16260d74b4ec4166e9b8c9fe4e1924be333319218b15828c9898234d63ca4ca18cc9d1624f0b4550d14197a6614ea10ba35a4e4f192761a305039c16d7199391999c7d2ec1)))
(br 102
(br 147
(u 7 10 0x11514196a5ca094112f615c8714ddea23f4198c1426e3e08156d245ccf62a2b48b95f45acc569ea5cabe16c904acf44acc4f54e894c4d0b1731549aac116ab858b98abec4d946117055e8648c931a8d7208b0fe6f8291564d0517598b913ac95584f43d93715469572329e2e6830526648e2e274b9a0b255f01)
(br 138
(u 6 9 0x256fb095cfdf69711f3ea2e0ee153234ad273f7da8c1fcfa47c8fd441f61b35a0846c049d1015f9fe2eaf0fb5c8ad50e922bf1f3ee7a2ac4db24fb4ec3251657d3e1a26c55d0e0333)
(u 5 8 0x28c82abc216afab90ba5a2c7a93d89d04216bf202c957c5c4050b5590b4059333)))
(br 140
(br 153
(u 5 8 0x2bc9ea9e978518d483b398d2b0a3529724b450af49daca7c9ea8e50e5e1e4871ae9e8b)
(u 6 10 0x20d2f04ee832f0c395c7eaea3051daeae55d4ba087fa7abc4b889d251624cbd1164b8de8a5058f524a4d1405a20a9e0a89decfe29b8709a3ca2741908c30fb413ed4727))
(br 134
(u 6 8 0xa5a5c1279f488bfababc26e5e324fb1934f13e45cee7b331925f9f6049cfe46fbb68fb898911864fdf6a51f41a4ca3ea3676a3)
(u 7 11 0x5f9472b146fb0af488fe51c4c49e761fc4d20d3612731a9e5629cc322e2628d33147277dcf43e87db3c25cd65fa4d1ab90579471f9188b82826e4e7f14593a668b1421fd26a37db141767a4e91a1dcb32fe964bc9ea9e2754e5d55f61c9e0a24f1709b93a9c35937339193f4cc2ae2f3249d9ec9df701))))))

set_option maxHeartbeats 0 in
private theorem b37 : ClosedState 218 (0x12000480000000000000000000000000, 0x2000000000000000000001009fff808000000000000000000000000) :=
(br 102
(br 92
(u 7 11 0x4b95550576990939be823d5079991548450e42f543490c1d170508d8991337a661549f2bd330f04cc1d5e2648aa1a8b4db4c4d63e26ca9093a0c344392f3114123527358d84bccc5168f2b1831f8abec24e610a930c36821f71521b510d386d05022274948893d0493ca4499a646c560258457c1ca2c0642b5)
(br 95
(br 76
(u 5 7 0x2b49082dcd61f070a39b8952b68f1310344e421473587bd443cfe28dfb0d)
(u 6 10 0xe35122612a6186d04a098643df7310fb2d637013045195a1eb413e8a32b5860fead7d96a9108dc7c7da087aa74196024e92aa32164b4fead618b313587ab5f61fc349270d4056a81))
(u 7 10 0x4cabda63060b210a3d053382c9c1f4c382841c7ca0c4e1e0df4130c489214351540ad6022661bd870520290ad60e2ec4dc6c1a47f16d864d5770f7dab47d96a09d7dcc4144617a9f74187843df7312362be57d061f0d549275ac7ad1c3d53a7d22c7a9870f1578d94112a4ecc61efb0aba8e9bd0456e37518688aa0b2780ad502b3)))
(br 105
(br 92
(u 7 11 0x9b0f585a1e8da9c86a5e12f8dc36ba21e81c1e8aa9054c661e4650d8d87aa02a741e4ec12022330f7d90f14b43a0b278385fcec53c6e1ab51013ee0a0b595c042772fa7c3459e7e2346da3bed0e14253ad57f1517e10e5fd44c12333186bf45e93f4dc26e865ae57278085ea446d7a94d262819ea8d0471752254af448cf60f21)
(br 122
(u 6 9 0x8c84d582a785c9c40cbb60a4f0f14210250a9d3a5d8a108795d0750a757e0fb8c8a12b66b27242bee1ea760cb482a0e27ca35f84f4d6c15385e97e56d4f0f17f0308e0c4bdb28bd2ec1d4321)
(br 95
(u 5 9 0x9d236912b22f5461dd4e28c9f202995a9391031856a41d232d484a3c5542c3)
(u 6 11 0x9ea442568157ad424542c30969dc25b0f4aa1416a872565a8a8119969750f594f61ea161bec1525ec664e284428854c942a717a29e1a43df64160ea96182a6322a69ea7115509532b12754c1d5ec5))))
(br 135
(br 137
(u 7 12 0x234790915f8bd68a8c65abc10f61568234fd3387b57d857226a54a848fd061a28281284a6c86324a420e7dbccd447e6afd0419ace45ed15a2b513e5782e4b69f2bd06344b9618508fb412d433bed2649cc50d641b44bf518fb0873b0f6af0c6a353b04344fb1f668d1cee13f8f9357ad9c5c8995f91b2bd661dcf51fb1f68d1d0e574c3182d12d60e2e55327c4393a57ace4ebb)
(br 122
(u 6 9 0x1072428cb2c47d194e8688bf5b32c68922959684b4f23f8bf3891a9990aec21d461426b18a838f849d16a1839f62829925ad125afb5f86331447e5b0b13b4bc6450c9d4ec1)
(br 92
(br 90
(u 5 10 0x9bc64838bf5363345054c7c5448e54c66b20d64dd0f199788d182a8c657e90cec22e0f27)
(u 6 9 0x86bf48391f7eabc5f9314ee1a12f3b4c5278f88d839f6bb09e907bd9743ee9a7ea7a9f1474d67b0d9d845c1e4ec1))
(br 97
(u 6 9 0x102bf4f5594c45989bad57e2a4b565c645f98a14ec12eda20a97eabc233594bad5971f0286b2872fd6a4f453a5582fb196508a1548a95a98209543ab57707)
(u 5 10 0xa71a30727647d8a31497a3e1e4958ccec255fb31658c50ad3150e314cb3c8c14aced274c60eaf)))))
(br 129
(br 122
(u 6 7 0x9092f191964863f0509d25a918fafc2cd4225a90c7e0a23e3cc849d8cabc47e0a15e8312150c7e3247d7ec1)
(u 7 11 0x10723e5a82b4424eb55988c9275aace0e28a93c658a28f1965abc508acc8465aa4c10a965a5e32167010465435943a42cb5a92702cda327b59bc28da21529765d660a039d663e1971f4ba0eb55fb0c549822a4c150821e9ec14192747d2e32cd182848a64309329f3057e24a8f88d809478ca1c6587d1968da28bf9da5c80c9c49e6aa2c1d6ab9))
(br 126
(u 7 11 0x61c6da32d0bb1771b98afc5784c50609b54cc4deaf62828cbb93cf42e5773168c142e56a30d7f0d037aa4c1628a75c8bb27a98a8da226a90ae41473752e6a9cb456a26ea328ebb5fc4c8988dc4e6e27617f5951e9eb923713978c3262af29e5d67698c6c152cb578cb619314ec26ccb4bd6573338f8b52d6a58f2c50f22f4c12ed1a26d2e5ab464f19)
(br 138
(u 7 10 0x26caf0872334789b2cbf18607da468e772b2b38bf3ee8e87898b593ab444e9644c97d057e24f0144e0a0995f86f469b440ad63228a87227472331f7dae41f63212e89a85f644c46a0aaf6289f9263bd1d7e09398d6a21cbfaca7a7d10580a2624c89d1ca7c7c89937278c9477da34999135ac3572c1)
(u 6 11 0x93c1489a1ab91054d85acde47eb3056197214eb506151a8626d105ccdd4244e0ac50952b30561a26fb14e5d886ced2e10e3bd1e26bf)))))))

set_option maxHeartbeats 0 in
private theorem b38 : ClosedState 218 (0x12000440800000000000000000000000, 0x2000000000000000000001009fff888000000000000000000000000) :=
(br 128
(br 141
(u 6 10 0x85936b53ec7d8fb2d6be0a37d9865ad1d362d6171f051b4d864356b37292578559cc5dabebe2633715f55858af29b3108157d15a655444af4aaa5298bd44eabd3717)
(u 7 9 0x10291c5c6991785ca44e6924f541a78d39585d9375f0b559d465e1395d9034dd7c5196a1f76d122519951a4e52f4ecff518fc5434e5657e3e9b89122aa2a056a27ebb176af15e81a7e9b16317731469313fd442beab0b040d568a1968198b4e2f21))
(br 143
(br 144
(u 6 10 0xa0a2f130bb308ea275868b89d3ecc41c47f2c73d6587789ab42d483a26995d91349ae440e8250491071a0a04994e91345c9aa6576f5)
(br 126
(u 4 5 0xb095d30e631317248917265830d)
(u 7 12 0x172fb32caba8c1fe1aaf13556941868912d572172fb45ec60fead0ff0d11ab9abaec96ab214143d3c266a36365848ca49b8bbabcd451cb5eb03113489133d51a25c7aa1b4716a22547374d8a3244a8c36171b139b08439fe825844c99625c4b67f477dcc616132c107d836ae0ce892749e8a9153882369e9960d84468ab1feba11a9111a61c0cc4259764e912254c621c7d997473f92d13b5d38d066b0f)))
(br 133
(br 139
(u 5 7 0x5547da273d22a8da5b0d25af50957d891868cb2ab139092d2b64aa6ef58d8bd32c40bd61f31)
(u 6 11 0x10d1334f2d4fb2624c56b30e5a2624b93d10262c574493331a3cb5f70f252264c38da263f49892d449271b86cdc15e65dacc32d64307))
(u 7 11 0x98c1c34e4248bd443e2614f7e9a70f86a4c3f61a7d83f61a12b477aa649691b4b68efb878aac0c819030f1eb212061a729879454c4f590dac5ca1ab53ee0e48469cb490a1f3125a7d92d7a92d86d4496a263f61a23448a6deb291137e8b94c5130de2354391bd6425449b21ad396cf62ebb09ec3e8e45df612f414a429e7f9a9a72d0c1a791332c4d9a6b9a0cbca484b4ff49b1c5e1b15))))

set_option maxHeartbeats 0 in
private theorem b39 : ClosedState 218 (0x12000400800000000000000000000000, 0x2000000000000000000001009fff8c8000000000000000000000000) :=
(br 93
(br 139
(u 7 11 0x3040ee8d4892f2032536c5411a48abe1a8cbf411b010fda89a7198182acfc1b54a4b936d3658ad92d3f69f1925ead91546e9f0112f48e070757d142455e14a919686d25a9d9087dcb44ea1aaf87cc427aafab91fb1c4c42e5a123a2a74c127b210f26091f48cb6062a21237d5453b314849082d783a79b4adabea285cb61ef5)
(br 131
(u 7 11 0x4cabc1b49d4ccc418d32a1a7ef50634fe6218c4ccfdeb2d0da344b9468a54c4f515e7ad153a1733b44d6a14e68cecf5608b944cf52627adac7ad743193ea72d6422d65396b3b14eaf26a4ee8629cd1a8bd65b0f0b55c85aa4aa52e6761849694390a6496b45eb03)
(br 135
(br 137
(u 6 9 0x119a3947689dc18a813ecd1126b5ab8af0ec15b819acfc464f2b3232689de8e87051cfe27a993e3049d13a4d204eea7)
(u 7 11 0x31453c3453d4f1907732d4e7dcc408a9c495a7a1e32868870ee318c5a289d98c6465a630d53abc3f6624d531a78c12d67615f4f1828acee1a32df61a2fd11523268bf50f4f085ddd2e53cee3eb92368f8a52ee91968c124496a75a24fca3a5c12e6a52a064849a874c88fa642330d4ab0406d26a650e9d1a68591b13f1fa8a454ef5))
(br 143
(u 7 10 0x53ced131559c94796bd4242ab9dc4ca5c1b5a24d532877ac0c29cc0aa357368675a83ba352248491232a512e46d4e46d6ab99d87dcfc3b8871dec6283359fd1c3ed23b1a9c9e8a7a188762d5e27152aa918a88a78daaf2f2a33d8c94716a4e5a35715763cee247574fa9e262e415ea7b18a7c6513aba644d81136333aa3572ab1b5cb4662fd)
(br 137
(u 4 6 0x10e3bd1ca728e53aaf1503bd5d2629d5efd)
(u 6 9 0x8ac642d4a78ac3464c9486862c650d53a4a14f8ac068aaf206909194362a4544f6068ac04fba28c140c8cbf4236028c848abe1b15a7ae490857c65fb31))))))
(br 105
(br 138
(u 6 8 0x51496d3e8e51e77191865cbec06150a9eb2102286b33b5789dc64061a0d66770d5ccbc52881ad4af5c8a3c068b17)
(br 133
(u 7 10 0x25a5c53d648cc3c8ca1b371fa24d3a25523310b520f213f69610eb5819213f52eb91259b829d824954f4ecde3629f394661e2047da847db049287753a465af523251df625625e7f2d8391b16b031314e83bc35232d9b97d0d250a06a505d4b68a98d1e2ec32322d49751c95a9e5e2d49103ed15314bc860e106c32023e98b451224ecc62eaf)
(br 128
(u 6 9 0x16b25a2c1d17062abe8a28a9d988b913a5ab0c609254ebd66f1b05e86d276baf58d8f530e0615f450af3693b310a7919259fbd60e16757d1c28e97574da4ecc62f21)
(u 7 12 0x30454487cc5024c4f55084e61ef560887a2ea548cb43d61e83c84fd1ea10d529b50e4b8fb8788ca64b59b8b94c4f5838fd172b50775cb0443df6839ea4b50f86a454e41c296761c4c1a2a63192329b92183bd53b2907ad4636207451eb3987814f2f4de36f560898c65fac5))))
(br 96
(br 122
(u 7 11 0xff3b3ed2e14f49d0d359cc7c29b19a591f9cb145363208e2ea5c29da27dce65b0b26a8c9194e87f0e627a6c2777b1dd2f195389b4660222e14737ae93c43917a5aba6114f3911740966978589bc646895d53cd42db0fa391f43d4e0ee7f14ea39bce58b1b1361c49b4e919808d108cd5d3a9945d8a12d9bb4496c5e1703)
(br 137
(br 141
(u 5 8 0x264b5232771290ef1597a3ea7073456aea48c5879152db391663bd763f4707f8095d4e63f37)
(u 6 7 0x5754b0e6af0a1aba3e0b655d5cabc7d5f151299da3e316964d4578fa43b167210e3bd5c7dd1c3d9f655a9e2b0f))
(u 7 12 0x28c86a6e23315139b3c363f1b04ba9cf64351f41853dad4f3ed270f0c5859193149ec04d64650749c0c43e3211b1b8090d22b1912662d043f88c9f52699049849c56da7d8c8454fa938688d43602b52c68f8b3c7e3687a9e76af040ad62a24c21d264bd4e738d8af87807343c7e329327b0181853abc4de362335787a4e8a2bc8328c46d0335c0426e3687a9c8fa0612f1f42e1e43d1f8aa4e76b9)))
(br 126
(u 7 10 0xe70f40cacb0c2731f87c4c4641dc9729e3f596189bc351920a30e1e25d5d8dc7e62137a4a4c0c337b288acfe92a12168aaf451caecde3656d3745e7f1f89a8c97a2e1234f4c61a45431456398a15062b2f27317898154795092224d734f15590915488aace543131862454e4e5194ccc63eaf)
(br 129
(u 7 10 0x80a1c49a030720222446a4e7e11b018dae48a822633598f86054290c661626f1b28226e0e8b9459ba7602c325e42d4f3d63e47c42e5e3d63f774b8629272f08ca1e9e7ac7ece464b923209185d3c92a535b80d141fd2227b89145214ebd62e2769304ea6deb1f15d5aa421fc8ca4e8b013160eaf)
(br 133
(u 4 5 0xd1172fb25a5155e15e815c8bd45450a5d8719)
(u 6 9 0xa28fb514c628f133fcd4a89a250c643f87fa186918c44df628f1346e1c8695e61947899fe6a12ea6a433b8cc7c5c88d1864d6267f86844972610c6a10995087b57a063315)))))))

set_option maxHeartbeats 0 in
private theorem b40 : ClosedState 218 (0x12000400008000000000000000000000, 0x2000000000000000000001009fff888800000000000000000000000) :=
(br 101
(br 135
(u 7 12 0x4f52f1f12b19086a33478a9fc3b9133343cc64e222e8f122771870d4f2669c5ea4141534137a2e5d132cd5c84c9e48ca5c548f28d5687ac5c8b1412582bd04f20ff0769a652abb082b4d5244e2a2550544dfac50de3d8c6234ee2a4a2a044c6262ce3e7a9060a284a90a17e96b1304898da65acbc569a65ac84ba06154a34258c6d30cb8ad6350bf52aa7)
(br 131
(u 6 10 0x12ebb0308954ccc5763d482cc54e3343367f012aa18451efa97a6662bb0809b662a790b4c1e4cd3f807d6f46c8c971324844cd54b2d35d98b03)
(u 7 11 0x2ec9d9238987f66c5425ccdac887a7c0c14750cf5865a8873f97610f3310ec36289192e4b10598a268d10a48d233d53bf41e4cd81869dac69d1c89b26160549e68b030a14fe26fd62837a47134cc157b9c8662d353881a2a44dfb2323e971137eb2492a62404a2b1531a7b4d7717)))
(br 93
(br 131
(u 7 10 0x1050b345c8c919234b95664c844c5720eea96283ba9e5a2647aa9c59c771333f4788d98ae642d31922cc56cb459c652e5584951eb9315a608c47d6c45825a35329b1211fd1ab391c0c3c8954c8c305f3c91a9956895152c30f260a2d8a12a5308f6991a9911a8b5c84892f43b249725e53c3b43a354f0f)
(br 143
(u 7 10 0x8b9322424d1c4df0310f909524888ac1602ad113334e2486024850f7aacc1dd3a3c91a1e4414953baad5245d822730f10280c54fd64b140cd478eeab25cc216697235320e2b310219c9746a6c91a2e11348c55210ba4399b0fa09dcdeb90814e8f54c8b948887bd52e49d133f421e7a90a263162a56c3d1a09d8088c9b58b152268287adf51543c3c62bf592a7)
(br 135
(u 7 11 0x15b254a7c344a818ce234cee87256b6f5131095468f34f86947121a0a2f3d027663175051a3cd6c14461468953cd3deab328e5385756727242133415988d53d1dea53c47851f02466ae6f3bd0446a9d7222c5048f2721c46a9d8b13)
(br 139
(u 5 7 0xc94641de466494f5b1926990d19269c053621a335eac959d3c2acc99383267ab9315fb13)
(u 6 8 0x3d424a4cc54b649643011ea26e034f0c58a8a753c3162b4191941494791015998a6f8288f3155628292ae47eb159313)))))
(br 105
(br 131
(u 6 9 0x49e1695c848084853ac35092b152c953bd4669339393f4cc22ac747909218585496b21498416164dc9c859372153ae429c77938c94082cc9e8a26614f0bae89da8c9d52c5)
(br 149
(u 6 8 0x11508f29e16f518a31616126b93151e315361420ecfa630bfa8c951da3d4f01051495b39279ea9e021fb19053a8ecea5c058b17)
(u 5 9 0x24c8ca2ec51ea25ef58593d2370d09cc1636f50f5087b3c06363d6172709b4658a80c5e9ea7)))
(br 98
(u 5 7 0x2cd1f41c4148994f1993913878649c464a044f61e3260a8ca863efd)
(u 6 10 0x81c2c47a748091f3f901207074eab443dea83881c64818c966c9e0202569f0f7ac2d013f901207074eacc49c8092d7ac7e36059c7e3685bd61e43dfaa7)))))

set_option maxHeartbeats 0 in
private theorem b41 : ClosedState 218 (0x12000400000000000000000000000000, 0x2000000000000000000001009fff888808000000000000000000000) :=
(br 83
(br 105
(br 135
(br 122
(u 7 11 0x2e4b3b0c2a632c1086aa57226f2d6197d534566aa22d81429532d17926aa24bd0530c35833315b24efbb38c18289ca4ec12ba21d3a86aa65ec509d8c951968713044668a9cd9d2a4c50782883d1e42bb0bb96890b0c24696cc512bb4e8147b8a632d484660d727a8aed2253d21085b794f9c8411c5772d29e7dc9d833d)
(br 92
(u 5 8 0xfb10d948c19e87710e8b499073ed0d42d5c9e821e33531dc21e9e21e868b8692f22df73b)
(u 6 9 0x13d126508255215dcc59625b190951ad833d4ed317da944653b42942146262812567a851460f519254c19ea85f6c3)))
(br 131
(u 6 11 0x30cbb928c120abb91bd482905af90b43885c1418d233d026a538f3baa74f3787ac151e292969ea8b97c9c093cf5ea6f1ea8fafa5f21)
(u 5 6 0x4365f4f13da7b0c51a5e32e4232e5b3109ea144fa86022149f0a54293d50cbdf727)))
(br 93
(br 135
(br 122
(u 7 10 0x4851a91145485222428d54a2c21a46ce52214682d45315491f90c6c9e8c52a60a28a909c556224714b8489514850f7d13d43a26fb46a742557a4e9394d61a26a2764e331344e8970ee6f42d467ac108718295ac95b47e0a9087dc2ca7c9e7a42caca8c283278fc1521b58c121c85c144c88d4e8afc9d833d4849a21c1228d358634cd0f3d18254c848385491b8b49e3eadc16a32d)
(br 137
(u 6 11 0x32cbd046a14469a6766597b750918a8b52368f871479d97a2d52126b393f63f1b11f7d88d6898a9d0bd55992c1)
(u 7 12 0x968a1cb67afb2622be778fb449684ad7e3e1219691662c642367b0704f0d9d91b1968b18a9d10e2547da1e7a90cb662a508fa758a2871941c4884ed9e6227d53acc7da212a31cf4306b254cd31f2b29ea144aaf5f6c324ea78b52f886c6cc137877214c51163bc35079d81c50f591fb3d4841535951a0a90c6c8685f9eb063eb9)))
(u 7 12 0x3ec3d5927d921829054863220af596c7c02f5475f9ebee4e21c2330131454eaefbacb0c4654a48c86a5d733b13a3258248c9e8679abeec6505053ee37130c918305628566771913ba8c145c92341808b1cb4acacea3283132830518248cf5f7278fc54515278c923898306324152389ae498a26cb18255992c5093d644bcc53612a34d6531619051596193d93cb52257ca8c8d050a321ea3195cb463efd))
(u 7 14 0x48445c4e1eb507f25e3e44e1e25c2858a1bc186369768c7d0f51849da31f133203278fc544841beb3051f61dd2b37a8c1bc832acfba99662ad3e7f12b04b27d9d46908c90f5b28e75982a5e3f1b11f146a15c8215062f5567f12a976891928c8cc4c18d2e1a4853f9473d7d8214a9a99fc418d73314682c2c9a8974e6173d7ac3d82c3)))
(br 131
(br 79
(u 6 9 0x334304b5818972750166b0c7a88d5c891ae64e1172325cab172b581866b2c548a560b142db274889544d8648d357ab444844319a559f887458970ee8d60ae61ebb)
(br 75
(u 7 13 0x1030fe87b34166c14e847d669d8188fa1e8911f43d669d66b0c59899568996588f47d720634cab447a3eb911f7dace4e08f5cd148ccec91824b7b8fc865af516627b5f1732f4788727b5f8fc9e060d193ab40d67dc9d5a59866ab4b3b69c4275a2950cd9db2c2a845c9c60ced1a304e2b987aec808a55d8203215ebd5422f497aed9624e9092997a4c23e4e90aed72d3)
(br 105
(u 5 7 0xbd2ed36f50f554b1466a3212345928bb878a92d45db364e51d3f42c93097d16067aaee42b9)
(u 6 11 0x2764f0313a80b343f9362e51a0914d92355ae45596aad2ce4e1217a97266c8c244d1968344d72791aac4b59ab5818ab274c516aad0cdd89c55b1864b5ea66a545698b132422a8ab2a67e45ae61ebb))))
(br 135
(br 75
(u 7 10 0x23c86860c2deab3142518a11fc9d608412168366bec2e5ea4344f57225460ae686f55989dae45983bb0572f50f59e8c325af54a82a9318d982fd5cb463e1275682464eadb69c46695a15996b0cf568a54564cd8f9eab97daec2e63e7a9fa027ced26b930d6a07f86c541474de5b317dc2c3f93d2b526262531fc61a55131f668cd1fa4c4fd54497770fd86a3e3448c9517ad0eae34445d0d1fa3ced76cb)
(u 7 11 0x3ec4dc51bedeac507da262a3453a34d8ac30cd21e1a504c1265ea3ecc32b6f502e8dd3a6088143c4d8a12ac32b625b1f4abd459d222050e1eb3d26b1f93c4da2146550d68b1667db043edeb1713f46c9a819ea8723e2ce2e30457e3efd689dd72bb1ea7e9a6033a266f1f21b1566913172d12276745d76cb))
(br 145
(u 6 9 0x33431596d306596637a788fae4e63d450e027aaccfb938fd0fd469a73d4844696acd4d88d1eb272c69ebf626bb)
(br 181
(u 5 8 0x19662b4c699157d8b9334699f77740859d3c73167270f29099a9b378b5464d31a68abed4abb)
(u 7 13 0x3345a9f62d4fbb88b53eeca336be6316a7d8b53eeca2d4fbaf974cb34c5a8cb699157daec669a62e49b1724d8e45c93f56d368d5d8d30fb9393689aec1e19a334a2334ae336823f4cdafb0cd30fd8c8b35a8cb699157daed023345a9f62d4fb0d8b53ec7e2d4fbb28cdaf98c5a9f62d4fbb28b53eebe5d32c62b4c5a8fd8c8cb699157daed4b7d))))))

set_option maxHeartbeats 0 in
private theorem b42 : ClosedState 218 (0x142000410800000000000000000000000, 0x2000000000000000000001011fff000000000000000000000000000) :=
(br 104
(u 6 8 0x1ae7ab1c439455c9357aaec7a8f511242876ce0aa34b5c2263eb93d6a210ab91af4940c9abd4bea3)
(br 99
(u 6 9 0x126508a15288ba151557c4c2bca18b9354bc52ca52110b1b4cb5c579f6434378c3173ed42cd14e2949aa862ef5)
(u 7 11 0xcd25c526963367ea319abb2c6aba7eaf0555746093a61998d74c9860fe43aec20c6ba286bcd69ea30ca41abe2e14657a6497b0c3d5465d8ab28d9a48d4f57c5cef030a197a6e11f4bdaea32ec06d6d9795d8fabd327d897abd863d43f92ecd19a5b5417aa8cb1a267aaecb18f591abe2eb3)))

set_option maxHeartbeats 0 in
private theorem b43 : ClosedState 218 (0x142000400800000000000000000000000, 0x2000000000000000000001011fff010000000000000000000000000) :=
(br 76
(br 145
(u 7 13 0x17657914466065dcdc4de425cc9bd5e1a167510d3abcae3f312b2a883d8ee2fddc3690b6326f4f5c96d314654888fa9d3717af74d92f103a7c7c8f98f3f57c745a84da85462858e2fb1f5d8a358c63aac5e9667b2ed5f13046ecea3206af978b3a9f358f88dd9d35163b393f211365593d8d96717d77039b91b9f8aaaba29e4b44e96a3206af2fa53cafb3aee2ef5)
(br 82
(br 140
(u 5 7 0x1171762ed5eb3121b28579ec93ab8a3d3d17a4b1c8e835d5e2f03)
(u 6 10 0x7723e2143b6717c2ad8ea10ee3296a40c24efa5a876a23045592149b1d434b1032d8ee17d511032d951498c13bdf4ca2065f3c8b35a8c115661c1e9a53949b1d4337))
(br 73
(u 7 11 0xd7a59134ae82f7272989338ea52554aa9f6a19ac7c358af31e620b3438ef5715ec78d88dd6c579af57172439af4b4bcbc98853e378f3ba562ed6644cd7638f535e07370f71aea334cee5147bc4c4acc6562bcd763d1c578ca474f25a91da088dd548ed04be2e53135caac76a22bc651665555e792d4ea1fcb51aea325d433f)
(br 55
(br 87
(u 5 7 0x11f22b1917659ab651e7e2ed4f25f3998d541fc369d67e8aa6341)
(u 6 11 0x51af42fac51969e224b51774f439034dc745d850a8c2daed3617b7d1d523130d12563e5eae42ce0627f1729e4f96b9ccdd46698a7d9d76f50b35a903608559675b17a50cc58ed7))
(br 154
(br 37
(u 7 10 0xbd2bcaae049723e7a95e47c6b922bd1173dbd4af0ed9c5d91da09310863bc76aa2e4d79b897c748e981a7c5c47531aac7c0e25f1d2b7172fa4c6ab1f0ed4427e28c4c626b717a091345eaa3d5039b97c25cd6448bd254fea1)
(br 28
(u 6 8 0x5f7aa26912c62ec5fa7a26b91661fd8e1ed822a2413dd46d717a599551434b5191533da6c32822627f2eeaaaf)
(u 7 10 0x61af4f526f030aaa1d7626cc369c7caf0918ea2e5f4b515f558f86baf4f510e61c7caf19d9c2ab2f8e8aac762e3ec8ea63558f853af4af282476ab03065be96a0ef1d4c6ab1f1991d2b7172fa5a931aac7c3b5122e89917aa8bd7d8f72ed039b97c4a85c984ca166f522a8faa71d23f314284da7cb32f4aaa1)))
(u 7 10 0x3dc54475a5aaa4c6833f2324e6ab1f1ea5e90b4763e27e59b5e0737059aee3e7a9195055e5554181cbc44d7228dae17aa3618c30eeab18e7b578af14b6094657a548f9ead126e95a7223ed398af4285ae57b1c9747))))))
(br 92
(br 104
(br 93
(u 6 7 0x4f6460d3519ac5c49a072f2ce0cd1e44e1b372c67b97d24895224b1a9e33126ce5648516a89236a31f)
(u 5 8 0x10344a6c9723e24dee28a7b3d4934b849a6cab81b041121db388511d1c8d289a88f540cbea3))
(br 94
(u 6 8 0xce4bbec1cc9735c5c2449750825e3efb45d36d306b285220d66f0ca612a2a742a8c8b8aaa154eaf)
(u 7 11 0x15e855091aa7094b36c64d539898aac7ca1246afa7c5c5d8a5228c2618588b12948a294c31730cdb03176508519833503932a326d4481cd26c1133338513995d2067a8a4dabb4689ac7c284ba378b549d2c2d66a378b549cdc46e5e1ea3526b1f60a07234882f9426145cfb0bea33345649a5092681ad4f29f0cd4991f40cf72ec8da8e98a4cc255c21c9795c7df661881a3e892c448e364baee2e95)))
(br 68
(br 102
(br 90
(u 5 8 0x3ed4b491430d1414e5295661a1644994a31a4acc9c8ca13725d6446c97414d91d5652ebd)
(u 6 9 0x5061a94c5c35d3e17a9f18e1897a4be1aa1a088da7ca5141a4a862e6f0a4af542292c7529172b32f47d66fb))
(br 107
(u 6 9 0xd122e50b045089e9bc618b9a228e9faadf6c71358b814d25f63049d68a8c6393520650a956612c4e88d4d9bd7ab5)
(u 7 11 0x14129c2f4958fbec31d4e18e5f285f6a502ee3ed140eb219495a490322e689f6c722e4663ebb049d65a2b543859d24accd47bcac9ac5c6896b3f22f034d9351766391463ad54b1d0509bc5aa4d8e0aa8da637d5d8a317d2489f2faed364345d9473916a1837d5d94749488cb0c77d97c16b4963a854b13)))
(br 80
(br 164
(u 7 11 0x123150d20ea591a6da53c5edb522d70b246459b68d2454c148c4c174c1b58fb0f2b549a6b1d12214428e24a3ca49218efb15ea730cb24e47326a1dc95a3a5cd33106fb58bd31e8e1666f3f9413ec3cad526cd095348c114ec722e53cdc63beef219a639aca71481963a6b24cb331d6aa5)
(br 148
(br 142
(u 5 6 0x2cc9513f4debb8f294b8a425052a0ba4ab042eacebb6b)
(u 6 10 0x246572bd33093669223147f52859b6b5c4cd9b4f22e30f0a0af8bcf448d332be2f4d4a88bcf6425e66af523e18e592563627f730de53d5e1b31))
(u 7 13 0xd469669237acf4899eb210b3a0848ebb412ca421bcc34ac742cc3362a98df4de5952f0d31c9634d5052631c8a92ebd2568e45d3115f133d646254b107ac4d2a86d04f248cb312a7b15ea5262b124627cb3af8a32549f999235794415f13489eb412c90d1f68bb1c3d92e45d3391af4aaaba9a899a8cd32be9a9534ce445dea8e92bb8845e9af54752a1ae694748bbd57a0d252c4c4e533aabd64319)))
(br 104
(br 140
(u 5 8 0x2742069d3592e9b11b4dc4cc311a2ccacb053ad7)
(u 6 9 0x162227414885195451cfcf70d73d56691a74b33904aa8cc146955ac9a4485ea0bea32d692227453d6722d4909038e94940cf58da465f18e608d75a9d6b279))
(br 88
(u 5 9 0x177197ad9c2e9d47a9144da2645e3afb18e15f39aa824ca6824ac57c5e32a70af638aa9663ab5)
(br 72
(br 148
(u 6 8 0x7922e61a354114a14b1730e067708d092b51e4e224649924ca274a52d452a6e91b34b29f19a2487514acd1f661e44f251c7ac8e8295)
(u 7 12 0x4853e86866d046bad4c3819e4294ee1953e5640de229462e61df5414a88d3485e86966a340cf97d653eb512f4c45acdeb21ac2edf6331f65f28df44c6fa45ecf412cd242c93a628a5434ee0f26516717ccd288792d6b2a09653e0cd46861a8cafa08355b50d5a9657a0deae964be9942962e51cde3ed8679049899238bd052b39))
(u 6 8 0x13ed747430a6d486329d1295989a32a341965245c7781838c648c964669e53e25c8724d8ea50ca288512346691a49948f50f58d8f5a39648e9ea498c8579bc5794b173ecf295))))))))

set_option maxHeartbeats 0 in
private theorem b44 : ClosedState 218 (0x142000408000000000000000000000000, 0x2000000000000000000001011fff000800000000000000000000000) :=
(br 100
(br 80
(u 6 10 0x22566a7b34528af0ff532576d598cd7dc9c9795e4fc6f23df653c1f8df2f116af53c4c16966cf64e2e6812828cd265e52452966522966a6555d0e71790b5c4f5292c91940a6af5)
(u 7 10 0x7d30c4bbd411ec3528a525d035a93749d3f0a0a26927acbd5614a7d57b5c1172f528d7499352c49a8c236a95ea216959cc8d94595c54458deaf81f5628b91c9d5ea712f528992944f47d52d250a0cd93d7c66cfc688d7336832f4989099a3fd7c61cbe0627e93a5eb10898ba95ea12749ad4a504f9e9274992753a655eb3))
(br 80
(br 122
(u 5 7 0x224d3242448b12ae529ccdc2ac49a2f1e22f434dc4bd6741be85ea5ca6a94a6b068f19)
(br 82
(u 7 11 0x29d3c4f8fea7a2f3d11e3f8de890df2b097de54e2cccb5a9138b8cba7c8c0fea75585f1bc7f5986529f571672b2529c86b17692a745cdc2932f8e94f2932f29659673178992121c53eae796b857e7a29c6ba4c5c4aa934f93c64bc879b4893cf63214f4b9489f8ac99316721568929c3ca729b939939ac60956599fe92fb)
(br 102
(u 6 7 0x14111337112a08894a493a2f3991b2c37849aae821137d0de3fdae6e22646b31239ea3a1fe922c44fe4e919fe7216a812f440ce4409665ed2512fb)
(u 7 12 0x25eb33ec9fb2c2d5964bd664fdf61499f93efb29e3065ea713d4ae7e4ac91c665eb33ec4c3ea3a089439f4a7c742927d9e87db9aae821333153c2ccfb3d0d2524fa98a3a899b87753c27f7389a240e5573d7d98f2da8edf44beda348c13ed1e32d72828c83068f19538464df2f5994f45c47c9df6c31566988151e3222c4cacc2332758b2c6582b97c8145a9e46af))))
(br 140
(u 7 12 0x2266bd1c1f4a5899ea40d1b6bcdc44d2124281be844d3457b068e2be46074559f65f15e8b52c5c6892b32e2e276822b213a57b2f265f14e59d9c2c54e598af65a2d6a13e35d5f175055613acb2f42951260d25f727060c4d0621cc3688a52bca58f595a36831eaab186975384394a850b552a4caf112f55989728c7909745d2ca38a4a5c8353c6c44aadaf2f)
(br 90
(u 7 9 0x7d126b3093aca52a71279c8a59482be265915f2953ac41267d899aed110629493a2641041296268ecad6699166658cb196878e83aacccb1267d196a58989710d5254ab36681c8de52d2459c0c297499494927e8193889bee6acb12f20a3a66af5ae89)
(u 7 12 0x5299a5786ba645985ea25af170995a47a1138ba249932a9c6b8791ae897ab466e1ea4a9e4948c51ead13cac435c3e9e6928195e991177a89d12f37af5ae89a0aac7a95e2c5962bcf553b4c14a99599411e56214e30d66992d25a4f2a51550f3414ca16920651e54a8927e2ae4eb1658cd04fc4ccd44b5d7afb)))))

set_option maxHeartbeats 0 in
private theorem b45 : ClosedState 218 (0x142000400000000000000000000000000, 0x2000000000000000000001011fff008800000000000000000000000) :=
(br 103
(br 90
(br 104
(u 6 9 0x565120f35948c745189da8cfa29d231303cd65352053e2252e47c8c927a0c0d46d708ec9cf74991b5391f4752710e35ced2eb9)
(u 7 11 0x40c8b2f40912ca2e428697aa7119819210652269649e330345852a0c912653e10341a643352e895eb5c449239e8992bc978193b13b29cf49da2452daf0313b49e7a8cc851646414e6a4f51990a4caf1af034fae43885e5286bcbd372832720890abc718c937137b5abb3d15990c65721f6a0cbd371473f17a9a9294d70ea0c9d12b3))
(br 125
(u 6 8 0x8a92f3f126688a75ec6c2c57a04dcdd171b59b344de1a19a25d62b95eb4c328d14b8b326a9cb463e11ab311b89b466ebb)
(u 7 12 0x26d3209b4cc9d66a304dae5a2c10d1af85ca2c5cb44da23c9b2cd32bb0fa32d1624eb34c92153abc2e4cb26490a1aa7aea8211d4daec53936c168a5c246995997a1732725f87544689671b5d82e53e51b458214e61c855e1ea5ea06a32bd060accbd2761c846ba830309b5d8a329c4dae582d14bc649ba3e40c136a34caf58a132af11f6193753d169b5c89ba3f2113b5c93b8fc354ed3)))
(br 107
(br 100
(br 87
(u 6 9 0x49d5d4cc294c14551717041196bea09413b8975043c99b5f45c34278936688351c0c669464855f4645be4e97d04ea1e4cd4991328d4eb3)
(br 81
(br 143
(u 5 6 0x172accd44be36196b721243190b5409660bf8329c2faa29d9eda337)
(u 6 10 0x4dd271ea81c5c68a2eb7a3c14ac32d4c13fd3cb78774ed03a3a6647917157412373721a68becbe22e8b2d48da2eb33fcfc182f52062e5243bcee1a45c1fd05662cc8da5da32f))
(u 6 10 0x8b55846d4341116284ff1759b3425d662ccb60671fe364bacd0a13353e2a9fa2c4bacd96087449324bacc1fc8b66a429b81ad4136a525ea7458284ff270ff1b23f0312f6193f2431faea5d66c1)))
(br 140
(u 7 11 0x15951c4f91740ed2a51218d91f81893d7c4592f2fb485cdac81a9425e5f59c2acc90a07150a161840c0c9d91f53927215c85ca5cac91f40acda2a3132127215cabc175130ba89d257a47c89af45ed9c4cd25a252c3794aa3c9e2e4544beb34b09f2f493abeb2b51274ca8493845d1c22ef629e36a5cbeb2117472cb599da5e4213f4b06ba49a33d0da53d1fa49a2a328e9dc8606c1)
(br 125
(u 6 8 0xa4a254255af46894213f8ba2d9619a895ead4538a16196a2842261b3b5ca8c27c95508a494677252938693b146936891513f314757ac1)
(br 90
(br 165
(br 79
(u 5 8 0xa108da2aa19e85cc569e531425e87f1ae066517ad1)
(u 6 9 0xcb197171470313b81b444c89729c27e4f7baad12bd25e2e489529820df5f033478df4f4be2a28e8f1fe7e8b1173465e49d2f378d1127afa24feb3))
(u 7 10 0x51d35132971492c8f21e543151364c87968acc2850265851c0da2041ac9224d63af7136cd5ea2412f596884da7cb30a2408b3acb44b6166b91124b88dd6566d14284f49b90a2c459369f136b35089b4e44da642b335475ee66a257a27b1b1a25667ab314f3da764f5418da8c9e8999099a3048da3e89aca6e0737))
(u 6 8 0x5ca8c40d2624c22d129b5e88959b343d5461329b5e89b225660c27f25d3e1fc6f1292ea7d16c10d10d18fae54627ab966862a8ccd2be82ab)))))
(br 123
(u 7 12 0x9ba2eba5a85acde1a2bd1f8bae445d1a47d565a8579171715f0d64a9c899274b8b95a890ae592d10afc7c1de1a68a9d92c311722a60cae3a6184fc7c8b8c195c741775f8fb0d4e14f4f1374d89b4bcfc5ea3c44a6e9183bc354e22e81254bd4bc7d72d317a2b7170a7dc62e8b09144af4d12524ba2a1371d3451744d056a4745ea1b2b47c25e3b176984b92713a57d15171712b9da270d34592cb)
(br 87
(br 139
(u 7 11 0x4094b1914e59b240a1ae5ea9716625447b35728d918409bc20627232ac91a5e3226c48e2643a9cb364aec5990251d561629e92790d7d4164893c8459c4c20d4ab18c89d4849e8c97a8a750d4f59e4eb111a3a962cd0a75bc2d9174793840c66ae47e7f1391b2c205358e895a3eb929c58b2e8a32d3f14ea0ad315058c0c955cc8e9ed3)
(u 7 11 0x167212430d066a5ca708186d0d619dd675f131368671dcf630ca74b8a723451cce4b94eb913261895539debed30ee5384aa9d76434cd2c5972316b59869d9d2f95861d9e0628ef51668a8b1b0e9b3b90c6412a8d9184a963034863240cb3648a711f8c82352e18d949588db2af6470feb564acd8615f59b248191522b4790c6416319818bb117330feb5116a790c8d9727))
(br 83
(br 143
(u 7 12 0x49c8c8c93f9212552e0de4bc6493bed46c31512cf550ef7d3291a5a8b31673523a4e627177d832d64acacea316353e6b2f2c6abc4e460d632ae46896749123256ce97c5c938979dc863244d0d11a4ea46d108d2e4a53b9eab364aec6194f30c58a4317408b14f89b182f515960b0d2ad3)
(u 6 10 0x29452becc91f6a308f93b2c558a5cbdf622d925452744c4b8415a852cbdf7574291d30d7a44d962c723246972ac47b25eabb29e285863063ad3))
(br 93
(u 6 10 0x2d466a265072a5a5158e91f40ccb40865916fb1171952df43ed82598b3379022d4fb52dac34cfba6a2b350b9a78b3dfc45a3c7dd7e4e04fbaa2c8ca7446b062723)
(u 4 6 0x2d4a54d425cab29f0391b2c668c532e3ad3)))))))

set_option maxHeartbeats 0 in
private theorem b46 : ClosedState 218 (0x40102000600000000000000000000000000, 0x2000000000000000000001051fff000000000000000000000000000) :=
(br 92
(br 94
(u 6 8 0x8b12f3312e92a2f2128c25e6612ea1908bf519842fe660f7add050546546851365f89fa6d5e4c44d08a9098d3f4b88c8bf3def75110248e0653657694851e6d)
(u 7 10 0x2e6a119e33e573b1fecb1fe3fc9765861cd22ed413ee8b1f40c5c32dfe1fe7bcecafa822435f34ab71f4088fad26d13b5063ea31fe8fc84ef0d11e21c8f7b99e02d9e6ba1e66b451ee839432fe2e8fc84ee1e4a296c3c99b210a1678a15f89357ad50251c6597f170bf4866b0727e6797e2051ef726a8ca46a0c7cdb03))
(br 127
(br 101
(u 6 8 0x90ac50e47a2c2851ebd02ed3321939210ad3cd162e9f13ab5a7e448510b14597c43a25422971748c49c9c43cfd32c7)
(u 7 10 0x21a2758eb123a66ad46689751af416277868994f98e13a30a657ac50af22e2e23ef71428b13b8f9de1a26cfb1367dc7d3e224991498287d8c9b57a22c5ebed8ead079a48bb8f89ddc4c10a114f0e226e2818693314cc11eeb3cd44663f211423ee3f174f8a1264891349ca324493263232449328f5e846f024d18d8ebf))
(br 87
(br 100
(u 4 5 0x2b45da9c3ba2f0d0cd8fc0c46d4ec7)
(u 6 8 0x772749f16abf0793eb1434a9c8683cc8d3e2153946421d3a69639391a51916a7940a848c96a31e0a40c9f3c88db1d4e0db4522e93a7c48d6243a0ac7659071318faf4475319fb1c8f94298c5d7e99))
(br 102
(u 6 9 0x1eebd508819fc9f58b2c5654921a27d5140a84f2081436d245cb5a4bdd1212ef764ab419e810634fd02204b3390934f9030ff17409e54248d2b41c48e9240c3faf6b31f10240ed210347a4c5d12bf)
(br 97
(u 6 11 0x26463947027909ef35242814c992ad0c14ec5dc7ceea72064c57a27c7740ca389de066a23d02bd4cafc24307479173dd3e087486574749d07678afc863e09d1e6b255083a2e813cc757ea1)
(u 7 10 0xa1063a86b2691590fb49509e45393f6590726b175fa648685dc7cf74f94733c99a42b4c1d7a57d6b134b48bdafaec3dcbfafa833f8b8a1304ac9a4ac88bac44fa2ea1a49e48389f25691af491c0dee179afcd62e998e88b0e24d50e32e429f08f7b93e67af64e9b))))))

set_option maxHeartbeats 0 in
private theorem b47 : ClosedState 218 (0x140102000400000000000000000000000000, 0x2000000000000000000001051fff200000000000000000000000000) :=
(br 99
(br 147
(u 6 8 0x2b68a52ea3470cb5b53a5697b5304f55eb50cbbea764a5653d99c84a395a1c5215e94123657ad41f759a3b067b49)
(u 7 11 0x15b33838bd0d656cc62948f2aa840c6a153d3e5ec323616fa7953a5cd60e29f4d14fa687d296735318614f79b7cd65f132864d6662be26749b6c8c5fc6d13a39234cc65a37034d69e52c509465ed5628596296973597b5c46e4a2e240a841b53acb186348fabd978a6bec3069b4f27aa0c8e9248c65aaea5cbe4215753d463ed7f231964588b60932604a7a95432f14fb788b0d23e93d2b54aa1a5c4e6aff))
(br 93
(u 7 10 0xb59dc1c2e60f33143839fe59c3cdf63f570b1cee3e3ed4193853bfc4ee0f4b091d04fb7fd5e6ab319e16aa704759a5dfe247272729dbfe9260460d666abd1fe1ff578f8a6cbd5752d338393d0af56a2c3eaf44c96a2cf3b92ace4f211726194550c9accc25d629e9255fcee0f03)
(br 96
(br 94
(u 5 6 0xc335c6185aa242d512416bd640ff1353851a9d9e2c44d5121351324d65ae7d)
(u 6 8 0x33cd729e35d8629ed745c0c35d2ba485fa349d4f6422b2d71ae9d17e0e4516ba366a9f16b135b6a7ab56b8aca740766a90a344d521ac9f586b3))
(u 6 10 0x28ecf2770713327b3b458bd4f6365b4224ff3d4eb5c659454ed664f4bf192a316a3eac428299d2d462d563476b824ed2a29459acec5654f9aa8e2fe77338394f266d728e9ad163eaf))))

set_option maxHeartbeats 0 in
private theorem b48 : ClosedState 218 (0x40102000408000000000000000000000000, 0x2000000000000000000101051fff200000000000000000000000000) :=
(br 98
(br 76
(u 5 6 0x5e4651f6a10bf48d04246262f53f2835d525ff05)
(u 6 9 0xc117e2f60a9111d42922a1048a85ae0bf48942d717e4fe9e97a4695c4cb339048d245cd4e45d65420ca5248b58da4a4860d2c61aca85f617a9111d99a62a14e42b47115a8748d260a69))
(br 147
(br 100
(u 6 9 0xaf0cda4a244ea9c0c1a495e4d9e8932bd9ab30ba1fcab96db99553a1432aaccb887fa4bed9aa1061a74b9a42a4b3542274a71fd5ead)
(br 164
(u 6 9 0x14f05963d4b174d42cc9f9c5574128255859932449fc278af32eda715a838db4669a54323089266822f4cb5a8cd2642aa240fecd2cdb41ac7f669a542fb)
(br 76
(u 5 7 0x2829ec14ad15eb3282296af5a8ff82b2ca08fb8295a2bd664144e8b357ad59628c874154359)
(u 6 9 0x99a9ea10711547f50bec48890cad311572d7a746ebb3d50c144ea362ae824f6462e240a8436b2cbd4adf618c7f13a5cd574126b230a134beeb289))))
(br 154
(br 56
(u 6 8 0x7dd642b49d25e7f8fb6bad6b28915e3ec50ababf7f85a943233ec17c8b48d0626990ad4c55e2be26435aec9)
(u 7 11 0x1a444df65069217e32d04a8916b5113a0a467da86b2890ada08ad5a87da1d429915e618b54346d09a9d6bb24508a98c29ea6430a7a895a8990c25667a890d744afe822824cafc44ad4112a745996a19181ad4269142a48ff4feb28924699a2e3fd139fa65f62bcc3089868dad70fb9fc4d9263))
(br 161
(u 7 10 0x14926430a7a8908b3dc9d4491355d046b9565249927a895a84eac422f3d9ca92cd50c8c3fd3f658b1292cd24698c4d42fb07fa25074f566538771ec8b3edae1212059aa140c52d16af56b24113698ba5e4bc89aae8214ea125634d241853d5aa242d4a155e269991860a845a866af6d28926495d25f62267f8873355eb31fe57a9c2674966b5c668a4b35428182b57ab59271)
(u 6 8 0xa10ca2460a4bc66c8c91bed42692825a8fb8291d3fd42991421972f5a9254be8213150c5df635c308a19e9f6cd91a244fe4a0cda7cfc57a933d9194f9782befb174be62c9)))))

set_option maxHeartbeats 0 in
private theorem b49 : ClosedState 218 (0x40102000400000000000000000000000000, 0x2000000000000000000101051fff208000000000000000000000000) :=
(br 93
(br 100
(u 7 11 0xcacb11ab904dd0d5e49cff53d96172bf14e4dabc5fd245f8ff918a72429baf9312e4cda0c7d03172824995e1fecb0ca4dabd162631725e31682f73bc3441d726585797245d9b5f19b415fc0c2ce3eeaebf29e3e15f4517e57cc62e2d513296becc45acee0e2249184ba151f2bebe8d0af9f93d5b425d1b5faba6c36b15fe0411fe5db6a3457a0ecd08f838857f88d57cf64eb3)
(br 95
(br 154
(br 92
(u 5 6 0x4d2048b8cb4fa066d06d4f90d4098c076ce2047fa9e9fa8a768d)
(u 6 8 0x2daa6a1aa4a44474ff17d3b489e41b5fe13d4ed04b5ac88d504b5a4a2421c9b4f96648c27d2341198ae8b3412f9573dc59d2e7699))
(u 7 11 0x8fbec818cd8bc8c3ee3e45d3e48e061f7175993b1491731f40c5d030cd295124cacd1b5f0c13c8a5449325644cc8c1e5721b532435129f0c144acc4485061aae9b53221b4122f235ca05362048ba9447e837d1174f849a2566ff22ea79173052f7f89929e772346d442925907786a0679488852cc4ea0532c5))
(br 125
(br 139
(u 5 7 0x28c5ea7ea5891d264e9f14f4396722e92167578f88b28a9f6589eaf2995257aff)
(u 6 8 0x2273544acc89af44da46898abace3ecf2ce938aba4ccb8695711faba5ca727e23479a4c9d6606947c9ca709b44a5d7aff))
(br 130
(u 7 9 0x11f11f9da9707099ae9072b327a08ff173075acfc679277b856936992a293a25fe3fc5998b594e67e20f430b659a3441d1fa18b3afa6c48b1692bd13215b07a18991675f23e83d0d1a2642ce3f5f20e7bd0d362a20fb43ae87f26eb2991169988daeae64f21)
(br 145
(u 7 13 0x7bb148fa9c8f93b1fe862bc8fcec172892b63eff9a8b3b2c90a822b62f4393849d9e7b93f8bd0c478b37fc7d36970ad22ecb48859bfd120ef0d0815065e60a7c4be828bacd721969114f50d365e59659ae5161673918232d23492664891790ae4fa23c569729b0ff3589f3cb2c8b94993acd3213657a64908dab921a90a454e8d08d26d7233d9612eff33d6617a892e54eb5)
(u 6 9 0x17aa731440c3924d1ab920612e8b19e4baf59617a895389b0cd21dfe8959853cd4598794fa6c40ec627cb6117354387959a357220eb317259a4cbd0ff9087f9c48d8b84ba457a59b2e96b5))))))
(br 123
(br 95
(br 154
(u 6 8 0x2770316a266ba8bc8c449922d6a229cc32d6761fc910fe31ad5434b23e11a4ec5e8a98951206798e8332848ecfc4fc4c509e52341)
(u 7 11 0x52d030d0da28d03030cd44932bd057da4b5a5864c7e8235cff4ee4621a8324c43506435263b20616b3b4993b619ac5e9ec44e46abafa3449440eb31fa0857a2e8116a9f1124caf64616a91a7eda09f86a065657b4113d819254f57b23afa6c2653e247032f53a4e4819e486a06c95785ec8c1de1a122995ed0546c5))
(br 101
(u 7 12 0x25e6d8184d52736c5d0d45abc1498ecd423e4e15e43c9ce250d1b174351626a912644be8623c933fe4e123495666a895ead43b8cd5e81de1a81abd9216750e2e4d61a8b122245321564fd2e4b24c4d4e2b19bd12bd5ad0416c979392fa1927314cd14944ad57b05)
(u 7 11 0x5cd2c5ec1422d3616abd898b911351b165723081ad68223e53c3503648ff22c5660e2754e90a92bd82b0c44879224fe2e48946848c3426d22bd04fc7e1a4d60624e9115fac8559c692895ead6824ec8b16a9091fa4af60a2d42e56b210b9929355ac0c3789b4fe4a4854e26c52536895aaf64618a9ac344594661c0d92d7)))
(br 96
(br 95
(u 6 9 0x14e8bc8c53e2f4b3ec52e2f0308786a4225ebe40d36292592658a40c9d92e4ed474b9aa7c48c6bd2d6a2367f48d4b8b8519178da6df6b3)
(br 107
(u 7 10 0x1490a13c9127f1665ea341fc50a3516234b7a7e7f5985792eb30f226cba2bd9a8bafb245e95d2f56a50c9b186aec9e430522e52416a9b2cce456536895e88912751c5c565129e83dd6536b5598509bd1729c137492c9593c972b54fc8c4f8a322e924cc9f162519de1a5642256a46d257afb)
(u 6 8 0xa7117599934b127958351664d90c1449dfefb0bd1c54e11ab927cbd8284f916b91164f87126d7aa791845a370d12e53af5f6cf)))
(br 102
(br 147
(u 7 11 0x6920ab93242bdae11e48d5ecb16a57b5d1717196958b990a7c3ed421f6a114269a484bb2c9f84dad692d74489720acf242d75caf4524f21642e32b3cd64504f22cd25421971720a95a7f5901e51b47a08d7919f749448af22ed70af2356acf5c8af16a90a920ff498bb5d92b3)
(br 77
(u 7 11 0x35c225aeb50bd2ce8e2067927e868d781d6547a8afc46ca0cfd6622551172449347d5ec145e8bd8b9471164bcfd9e45daefb22e25c7da8e4bc7c2727f1664095c97b1c5d7e1161f6b95ea5d9e1425aac45083fa84b12cce4436b2284b1a49e48b85ed6459d267e2826f1f4b581a25af230284afafc5c408ba5291ab35f845d6257a048b24a57e2e5aacdaec9)
(br 70
(u 7 10 0x82b5e7e8b29299a7e9740c648458f6cf5cabc27d7211b4ba24cf59845892a2d673f0c957c5c52647036b833c6c97166af0c935957035fd7c525423c859a048daf4518bf81da435d663ecb55fd251208959b5c204519b60628566bf6488ba078517e40d9e8112536922bd4857351)
(u 6 10 0x2cccb0b34ba0657b5c568af33d66658b516abd08b9f8c981acc485495091748592af6b8919f6a12061668123f0d509e44351722ea3a58bf9fa06890bbafe060fd4359b26a27f))))
(u 7 11 0x5587fa893922e7962a6a0f2acd445599735a0afc26a65d3e2e8389dc95334d5ae162d714f8bafebe434b90ada8a6b45a0b248ba3a9d91b0a3629ec58b2c3495f3c9929b6bc8c4f5ae13b59b0c35afc4e6fa1e67a5fb5c2353d6b86bc8d7e9baf84759e475af4b19e15eb12ba796bd068635c8b8af4fdaf2317e53d724bd45565862fe3a4f5af41147678bf8b88d15e7f8388d1127f6bd2e6ab5)))))

set_option maxHeartbeats 0 in
private theorem b50 : ClosedState 218 (0x1000102000600000000000000000000000000, 0x2000000000000000000041051fff000000000000000000000000000) :=
(br 131
(br 92
(u 7 10 0x2aeaf176cb47c5799e30d171358e82fab68ab54094347c264b5aea4a8f36c0c136c36784dc7c1cd0ea15f8c327e8faac48a851e23ebb4b87d08d929e42651a8c9b446b355e9519a4b88d09ad764aa107d1c8ab0548af40f799a5e7e7f881d7cff4788197a8f24e66a859e8b)
(br 80
(u 7 11 0x15b3553412ec94e811f5dac9a5233127a1ac57b2c45a9e6b270794594b5f88bd2d2765bfc5747348d3a13a56d64f24c8ad4f652f5029e92694a52205dac927294e8c310361ab48bafcf24a45f88b56a656b1d028ebd928f561891af4cb45d64d22548b94992cd)
(br 86
(u 7 13 0xd26d1e4ff3342be868f8950ca1ad1a82d2430d334960b59348a891a6b2c46920447da4b38b52f91729564f2912c65448b398cf23e4e17a8f4c42f51e67c9d3612c8fa05864144a916797a89ad1449cdea3c1411e621bcfa47d2c7a97d8ea63235781b63b491ea494e75912a63917451175d7fa642be4e7f8951b6622559ac9)
(br 83
(u 5 8 0x4c51d0ba3e93ac711e2c59e8b03ac75326493a24cf560882ca52295)
(u 6 9 0xaf12e558c75a827e8b7fa1c7fb1d624c54512b3689940c0c4eb1d5ecb0bd06d238c76588f4c6469957831e8a27a8f0eb558ea656a4f44ccc45ebfc5ad325ac7562bf)))))
(br 143
(br 83
(u 5 8 0x204325869509517d3a1329f15d4c9929536cc45a922cf0bb4f9292ed2ac1)
(br 92
(br 75
(u 6 9 0x3050d0fa41522bd0de3e9860df591e4c29520a3c99a810bbbe94d3c9994699224b5b9ba324cc4c84a8e6b32545eaa6d)
(u 5 8 0x1559f88bd353f3d982bf19a22f3f3694d3dabc3349192856a3c9b61886a056acf))
(u 7 11 0x3041b57a9917a132bd6795ea11fe26e7e27d2b9884c88ba053aaf4bb2c45d5e7f9379f8414da993266217a4fccc3c8bd4c9932528a7fa63174b827cf21e52948b0d250e64f96a16b798ca6e9967ab48b93225c4bd1436cc55e27d3913f331374cc95ea0aea64db3133c4fb041e4488c33992a2e2f49f4ca5dfe16acf28423c79afa6e91618cf25c4a4619a52ea13059abf)))
(br 95
(br 127
(u 6 11 0x1231318ba77731318d95d2d5179193114c98a6491ad6776716a0bd63a8eb3ce459d574ccc63618482a64b59d8c713282ddc638a14fd5e675b1864f97a264b58e8a5a862e494c319e60ad61b37)
(u 7 11 0x4ac95af45a8af3d58f3f16a9990d27f1d4d89748c5a61b2b0b59dc0d7261bdc2770d0992d5271d9584ba04930b2cc6ce33c934fced478d8c33060615d245ea12d3b5c881d7536991365c9eaa719ab591cdca28a12e7558e8b9147aaa476717aa4cdc51eaa319479fdce6317))
(br 83
(u 6 8 0x939ee48c93b06fe9f0973064e49d237b8a132e2f5f0810955dd0e2eaf14b95845d2d3b0a1cb95d47ad72b9389b4eca5cac8ea771b15d8ec9e6ecf)
(br 101
(u 6 9 0x92a669f1ea5793148e4ec7133136bb4f93103eaecef432636757c5c93abe45cb4aab1d9fbdc9f9272a7179892745d5b0499b70eadd9e46ff)
(br 149
(u 6 10 0x15ecf18e2f59ea112e25d8e26dee464b50813c86948b0c244c32bcee479369967ab412f3f7b85f097a39ef670a14bcdc4ca4a619dc6190d285169b0c35088b4d9035aa3d9eb9)
(u 7 11 0x3dc27eaf33d72176cf0cfb5dd55b2727e1fc5cabe2e4fd5f27eb97b8618f545c9d9e9b0ff5e93f0bd3252eff33d5a035d6d3b4bbfc4bb3d720cf34932bd1867b88cc9d9e1930d465fead01ad466d0ad5d9ec5da5dfe30ca12d59eb94781e53e5cbdc5d8bd4b8bd2ed197a82ecda8f25d72ff0bb03bc36bab945893a376b2468dd75322b43b916b961b3d3737)))))))

set_option maxHeartbeats 0 in
private theorem b51 : ClosedState 218 (0x1100102000400000000000000000000000000, 0x2000000000000000000041051fff200000000000000000000000000) :=
(br 99
(br 78
(u 6 10 0x2aeff1358984ccf4aa31b552473522f3d34e046066a44c8bc9cff9e865bfd13a6a949998d9aa9a5f54d92d644e55e2bcc323685b5e0611692ac4ada0e9965d14928b350982f5)
(u 7 12 0x28468a14ca9a28bb042656a3488bd968a22e68a141c57e0e542b552869514143173450a0ff58a84f2a52e913123143075a8af60a9c0af8bc4ede49ebe22f5b7facc4c9620a5a5c5d334290748d6a2bd82d73ecf49a899a287d9e9591a431b257aac47f94aac87fd6c5f6ae7fc1ccfa2a64068ca11c559594924b2f297354f5fea13cab4ac8fa1f43ea650a1ea3ea9c3eb5d82bd))
(u 7 10 0x29ac32bc5391f4ac47d2e53ce586ff11f6894ecf13a1fe3fe3ed1a6a7abf0f5be8acc157a15952e5ed1a69339eb5c9399e04edf5eb575f94549e0e2cb4526abd117a29379d96393cf56a172cf2fc2f66a45e9a0cf68a673b9eb5d8235c51e6b1f2b21ee8b0712e2673d9193da3c9c2c7357a8b4a473d93832efa589727ba2c5d5f03))

set_option maxHeartbeats 0 in
private theorem b52 : ClosedState 218 (0x1000102000408000000000000000000000000, 0x2000000000000000000141051fff200000000000000000000000000) :=
(br 133
(br 130
(u 5 7 0xad8e5312670720e25daea2a632f0bf21caf8e99b3f1316b94583857d1d454fe5727)
(br 100
(br 175
(u 5 7 0x3b97e56d144c65e9fc346ba8a9882bc8f2b2cb072cab9b5e4f3d)
(u 6 9 0xdeaf4fcbf05d1f67a86824d5eb32fd9a471311747d9ea1a4e8abaccbf669fc44d4a618bf6692f2fc8697e5517e7f6b841cfad72fca716a86acd5f4b))
(br 95
(u 6 9 0xd70f22743a38ac4cc97a53a841edae4fd5e4351d2754a9914a668b5294cdb191d43898dcc8b96b5b578b3139a3a4c2be8e8b9edae45c8bcfc5ac1e274b)
(u 5 7 0xd11899ea521666bcf69259107569ae1aed12856679113479ae4f56699))))
(br 147
(br 100
(u 5 6 0x14f4b2ec5988b20e7ba5905959546b8bb2ae0e7f)
(br 130
(u 6 9 0x5cd653d4d712691a725ae5224ca12f6b337057d45321161fd576b1253c8b34cd2eb226f6b94c1c13aa89fc71aaa62cb04ea64569e6b21423c853514c14cd64ab2b)
(u 7 11 0x11d27a4f4b32904894b3d476d2ac91da49e447507658cb568679265559a644f8ad23aa72ccfe2b2991039eca44997b1d5a82af07b5cf45aeb220f6b94cd4117534f883d2d2b5ac754337139be97a4a559569594a539ae96126f6926ea1d6450ebb498e8a4d2c3fb2cb48a72ccfeab07d48868ca5492c96910258d2448ca4f211ead2cd32b5094a736b4587f558349c45398c668f27f65a867b23)))
(br 154
(br 63
(u 6 10 0x1e45e63a990539a479265422b2790d73894256a656b4b0f29ca522b4cf11d44ed6774f533230ad474f21aeb52842d4a15ede45a943594c848c4e533715e619aec9)
(u 7 10 0x599e4990f232cbb4c913a5afc29645a84f216a50de45ad653258d1394cdc176995f8995a8a5a2ccb50c8c619ae89b242b4c12069d509235349d226ad3c889ad5370ff5ac8c3fd5a5e891d5440ea6b54ede45697a4ed653209ec5e272310750cdcb194dacd565271))
(u 7 10 0x1050b1a3a8b66a844de0a4c53750d647fa3a7a88e9a481a495b1eb37ac9e44fe3aa485263abfa59334bd07828c3236d79b8ff27ad72b64f60f1d91a64668cd2ceb69b8cd3fe0e28e3bd2c3e93b1b6bb2497a524bc9f21aa12d66e1333129a197299ec4e4611d9ec5c8ecbc3b8995a86b22644e968b0c23baad43371ae98850d3465cf62615a998ec8c5798655c7b2cd9a0f74b6bb24ff43))))

set_option maxHeartbeats 0 in
private theorem b53 : ClosedState 218 (0x1000102000400000000000000000000000000, 0x2000000000000000000141051fff208000000000000000000000000) :=
(br 123
(br 130
(br 147
(u 6 9 0x9c972bd2576509b9ba3e23e57dae0ec30af2f54e34492ab491a9d1a17a9dcdd1f23e9dd0d36bb050eb37b4d95626ec14fd239db5c4b88391c5796c9899e974597acb)
(u 7 13 0x5153b17eaf30c65850ce4aea6460ae57eff029d766597eff4c51a32cc30d247cf2bb3b99e33c5d96a971a22652a4fb05729b1ae56c2f5825ae4d2e1ff3724660ceeba196619fe99468913054911f4deb279060ceeba28c8d5da65375104c516af6595d2ba7f2ba9b6b89b5ac9c907aed64c9619230b9a29239d92598a6d7743))
(br 145
(u 7 10 0x4c96ab904f9466b6092e5ab44538d116aa7388a6ae489b442567aa74695d45cd10d19e8a73469a8d2d536bb0b94c6fac49134c69a4c45cc74aa91798cf5364c49da633d0bd4dc76a21794cc7426d431313781a273b9aafca1989474ab93881a8cae9ec1957e1ed42648831ed6b3b2ae6a29c2657b333448e8d19ead536d7)
(br 155
(u 7 11 0x5688d5cad49e9365587f648adcd422c32a8e772717a4ed829b5ab5c2453a17aa7608c12069d648cf1e45c94ec12754226cb92b56ac328e126619ac7b9d84fa64a7276d1274b54d84c61b3ba898b5ac98903bcab264d6c3070a0c94bc7c52c0eb698cee6abf0a55fa4e15a53ad4bf38811d655cad4c913bafa6abf4684c6768ed7c4ccd4459a2bf907b2ad536bb)
(u 7 11 0x72b9272515794e5728d23aa491d28e8d5cd445667294cd49e82ecde419f493a269d9a845e633550c65c9cfe057a5d4ebb1075a825d173d41c198f27757b2cbf4687d1534f5869d1962b68a22f3d31c9c6584e92f1f6193b6b9fc53857a9d7625c2b502458eeaf6580b2d152a7452aec40a06af5fa36bec9))))
(br 102
(br 100
(u 7 11 0x11aaf1574b820e97afa35277f81651b2545d5eb315e3fc3fabd66c315e28566a189d9fe4e47c8ba4ab308b2ce7a839173babe16117332aa294b3c193b40cf725183278cb170852c916b54db5c5c8c4a067a12ac31365dc5d1a2ae9b1370311a8b986b3a883dc951722e4143dd56f64712a61d9451e4a61c3616bf)
(br 92
(u 7 11 0x1174cd424f56b230d74588b0e86ba2c730514252d3d5a8d7050d7516cf8295445cb5081a8857a549325c73555f8b31160aa8157c945fcce0b0b1052d57648c57c141ea8182c959e0735506fac85ad64721771740d7c45d03515fa6c2a26b24d7e10291c1c0d2975993eff034ace4a4591791abc3796abf5d8a6c8ca1a4f0506f0d28b82c94276814fad59e8d)
(br 52
(br 95
(u 5 6 0x4e4ac8c346d4423569415220de61ce45564a61d65430b)
(u 6 8 0x6b849eb32530d9ea10cf598ff65883b2cd7998b332c1fd42d78bc8c3b8d75e8cb15e60a4ad74586b85567a8421693d654325067d64ff50b0d6705))
(br 148
(u 6 9 0x590d716a3945a446bb04579234d837a465916a393fa8411748afe9622e0b0b0b232c5ab5d22608c30919fdae2d59e619640b67f6b99e618e54327)
(br 44
(u 6 10 0x35c85afc5fb045596ab119e3f88b288af4093346caf4d9332be8616a61a2ebf859231af0593a84618bf8b8b15a8bf18640a851a3d50733c2d516d7246afa18cb2cc5acdc8b93d5ac8e4f49)
(u 5 7 0x35c3291a85afc8bac435e4a6194349e6e0d79ec5e4615e8d0de61c2d7ea1))))))
(br 129
(br 90
(u 7 9 0x13abb32e4f0714b13d93c8d96af12ea3a0e49e46cf27647523277374d92f0add2e3b1785883c74305233b9aafc3c8c9a989dcdc9dc8e7a26ea59fc9ba190d17f5514a59a8f4b8581836f9dcdc32c9b9ec8e4e3048b116579fca5b3c1c53264a766ad7)
(br 87
(u 6 9 0x4762e83ccd2f1874ba0e42e2f4b1ae35c4f15d939ae7922ebfaf94507baec9eaac924e15f65c9c4d60e35cafb2e4e99ae84f6ce6bc9c4f64f079989ea6af51966bc9e2f23)
(u 7 10 0x1071276788d13393a5e0f233248b8a54e84dd7cba90b993282fa769b11a345375113747d554ccd6ae45ca8cdd22bf050b0d3e27dae0a14fb5c4c9a2cf91826e3ed76491d04f9ae6647c4ec919acdeba9904ba3e4ee6f5f4da16d11ea8ec5d7ec1)))
(u 7 10 0xd11feb304bced13869173469a45cd1a2afc4b8c95d9231a253c159e1a2cf23a86ae48b92e8d5fa6c3fd663fd7e23ea72cc68966bf2b23c93d344bf4c992d73f8b327c59b24ad8993263f0514727f736b8d7adc8c6b87f4289eb5cbf15d459a2cf4b8bf5dcdd3751064b5c59afe960bf9dc7e0b0b))))

set_option maxHeartbeats 0 in
private theorem b54 : ClosedState 218 (0x302000400040000000000000000000000, 0x2000000000000000001041051fff000000000000000000000000000) :=
(br 107
(br 140
(br 162
(u 5 7 0x41c2fd1a2cc58c1d3b6d1a23e83edd51623f074e87b57c74ac959a48cf689033d)
(u 6 9 0x26b1d123a49a29acf429f338e92351ca3a536d2e4304ba3057b1d1712c9a240a967b6916d9a94753caf923a3db4b194793d967b39))
(br 154
(u 5 8 0xa122c45d1fbe94bb6a3b450fa1f54252d223dca3648591c4654c9735d29652d4624a50c7d7f39)
(br 142
(u 5 7 0x8fa9f0b1594d883dad5993d044a4fe14952ca44397e57d3e174b112af95d16638da64f23)
(br 158
(u 6 8 0x5f4a0db4a1a172913650c9b8b94f4de17250a7d2d3785c6cae8b3b4823ed30b9bc9c626d29c849272592249cd7d3632c9b1371713e1ad462347f5989f4dc6e4f23)
(br 146
(u 6 9 0x1ac326aaa583dacd3f9ba475d0c9aa9715666e42e9619327a0d14a1a1664835a35723445c8b92451b5d4341feba42cd640b34f3691675884da1737ac90ba58a7a969bc2d7f39)
(u 5 8 0x11724f1b0cfbec7c1897ea0a9729094a3f4129294c8d5f4d91f4a6170d))))))
(br 95
(br 142
(br 180
(u 5 9 0xacd04225ef2357c91883a4e525c93f0a12a8e35f09e4186ba53cb4c5ae764ce2f191294ce2f0b)
(u 6 8 0xd30b969a164d50d5548ccf5837509baf91785a6a2b7171419dc1e3345091ae6be27f558592333ca0c1c8390f3f698ac819bca644d91731ae66b5d))
(u 7 11 0xcf01acf50d9bda48f90b9bce46794a272aec9426da25a5033d26e8bcd5734f0b4b4e82217599493f504449734f2bb59929234a448e925cd3c69a17599eb3446c46e6e7ba0f25b4886bdc85cdc92c1eba9ccec94a822831f46ca0c941b64a9baf88933c92c1da647d6725cc7167a584f34eab1724b378591f9a89d0815cab48bcf63345))
(br 89
(u 7 11 0xbb04da8b2f335760795caed3e4bc874bc1c25f2752847cf45654585cbd8611db4c9d1b15d46d75939e59ac712f6388b23a79839354648c845c1d3f8ed2d0e19a3788f7319b5f27b1927a474c32393b3c09793d054b15a8ea7b19438b93259a119a3a3e8731c8e941a2c5c9ac1ca08a0dccde1bc47af93d91c9cf2af)
(br 101
(u 7 11 0x141a2cbc52883aba9d34e3a24e7966b1c19a25e3b3f0a0a663b07ae812f418fd6c26b1da0cfca0c1e8a24e21c9723e8b17434939a71db4bdc4668a6193f22cf78e91d4652393b3c8390748cea24f235894b48d196790748d8e246750f251d0e9928ac91234dac4da3dc5cd3ccd12e9a9395a67b270ad41e2e15a83d063e8cd142e6ba23307a283aae519b4c7502af)
(br 92
(u 6 10 0x7bc1c23c4366e91a6dee25e970be4da7c1e51a4da328f83aec4fd23048e52cd369030747826d9a6d57b4c4392e1148742c7bcad1e4652f24ecd8f9190b643a3445b4e0ecf)
(br 104
(u 4 6 0x136f723ac720e2964e57483a4e8cd163acf)
(u 6 9 0xc3064bde6a4a67b27252246f74cc7493ada49d220d36399f2b14920543078eda433d1e8393633c63a249b29669a463a33c47a5e7bc1d8611e993255f450924888121a40a84f2176f733cc744992cd)))))))

set_option maxHeartbeats 0 in
private theorem b55 : ClosedState 218 (0x302000400000000000000000000000000, 0x2000000000000000001041051fff000040000000000000000000000) :=
(br 102
(br 100
(u 6 12 0x1695d445e874d2162fe2e12b418fd1491933948b35a6830d16614658d514fcfeb31460f75d246813fabdae283450495a5025a6be9b1670b013b5535a3e50a24a0acd03515f8a89fc59c2c83c9d8f25)
(br 105
(u 6 10 0x15ea1246838b17b87d2855ecb10755d450cf4888150da4f24483ca828919e9108a86a8652ad24a4fc2051624d2392a3dee14293678929b55eb911248cb597b5a6b2919846f928896188148e2ebf)
(br 95
(br 133
(u 5 8 0x4fd2f24a94c5c3ca525c99549492984c344d549ea4a94afa252c301c4f291528c344c96b337)
(u 6 9 0x123b4c5c448af5cc94928c19492949494c5e460de89a0809f699e9e45a67a56586891238bae6be9b142081acd04913c9591bcc3449690de61d6448e2eb91599e986894d848e925cc5c5cc951b51))
(br 145
(u 6 9 0xc79e8ff2713e9b1079ea922b35d3c8bd44857d6d9eb5d3626645c74526a220f3319717b486bc5c45c1ebb3d93a8444899c1c2cdaf17a488bccd722bea8ae64a574aec9e528d)
(u 5 6 0x13693a7c9e95992b5c93a16c70f761852ab4b36393f2ce82ab)))))
(br 96
(br 95
(u 7 12 0x8ccecf50a335a16d710b499367a9694f47ba8e3a6f27a8693f119abd3c95cce3a4f4a7a770d23635823d5cc7a786d99c76a20b24acf4a7a770d9c93b27a47e6ad73d4314f2043a4c7b4b10a3cc8d4226cc534eab1daea64434a59d91f4a44e54b192530d10b8d94f8ccf5ae29b1b29b1f4f5ea151919e41335d62d54266a3198eb442164dd3dae4d485cf5ea2fa6f2a2a5155a8cd63b17)
(br 107
(br 140
(u 6 9 0x5456919e474f34b099a7c8d25cd63ccf48b932b10da2942e91ac323a9909e53cf67da4841b3da252ca5ce66aa3)
(u 5 8 0x45d1f266688c50f7351ee51a6d424353512299868c6d1751cf51b2325257491dd66ac9))
(br 140
(u 5 8 0x27abb30e2e9f186af04a9635728e3e23b5783b3c26ef541a0e2bd66c7)
(u 6 8 0x13ec32165998ac71354f89cbd58ea10af4689b2cd2e47c22d43076798f23063cd566c90bd5084dc74f56284592e61b3d72d3))))
(br 78
(br 162
(u 7 14 0x1e6b29cb1c2cd299381f60e59b1cfe46937410b10f258abd9620e996287bc1d2956b4c1a2a0c76a25066a113411418e841da6859c5513164a79ac83469b1b2b6a6c7c59a9b179c892e948d504689135594afc25e0e0aba6e2f1d3d57e187076987d30c2fe66a7d9d5114b2520ea7b0a9aa6492ac46b8bf52b458e1f469b0a9aa655f190bf528c72fd8611747d1936b2c62afd5e0fec70b23eabdaec9)
(br 156
(u 6 8 0x32e4e61bdc91a32245a6af0b348e4e7ab1c136bd31c46942af9189e9fc58abe32d70a6bdd861bc99236f718ac76b89fc6d191226989957c7deabf)
(u 7 11 0x814f9962be46bf8e89d9555063abfc4a646997e34c8eafc2fd76698a51223ac734c18d8e89508ab23abf34c6b97e509074892399abc46d239e90b1419ec1e4a48c83b4e3ac73cd6483ab293840abdae30c83c9cd79ab244758e31c5798f59438af089344d6344f2c79e8c7518c310246d8ed73d4839338bc757f19)))
(br 72
(br 162
(br 105
(u 6 9 0x15e2bd62cb09557962c51ee678990f2859f55eb925220e679e696254409e67a33d622bf1f15f103693cc75eead06f928ad6191f23e47e7e970abd063ecf23b074c88fcd62ebf)
(u 5 8 0x20ebb31c579075d87f63d045a4796383164aa541d5e31c23572bb9b95f5448fcd682bf))
(u 6 9 0x4fc55cdc2bdae8ba3f2327a0ee2be56cf62863cf5ea22eaf23ecf5cb4c69a2e8593507962d34da10b28da423da7410c369a857a35d3b16d5363ef546830d2f4d1af3f0d75798e9ba961abf))
(u 6 10 0x6bafc4b9562ba9ea1ab93d57ebb11b7a8a1236bf6bb1c16d72d311635cfa0facb2ccaa91a5ea7a2961abf4c84692491ccca3232919b57235c91c9c28e7a8d12a9a83fc8eba7d43542af)))))

set_option maxHeartbeats 0 in
private theorem b56 : ClosedState 218 (0x10a000400000000000000000000000000, 0x2000000000000000001041251fff000000000000000000000000000) :=
(br 156
(br 105
(u 7 10 0xc74ac5ca9e958a153898a928529695a847faf57e2ac98d1597172664cd22949313fc5357e53d3e2e060d5e9e50676b913355d72cd95c341fe9aa295b0c1c6aae77868ff4ec559235dc5c91cad2a186c51fe6199abf4f8a0a149d14d48e343fd5c2e49d334c1aa92347ccd7b1f)
(br 130
(u 5 8 0x52462b1d2b19a35c4cd75259f8d71aec563a572319a8d835cfe4dc6ea24ae861b47b3058b0d)
(br 145
(br 139
(u 5 8 0x1130a6d5d1b1f14e31542c72c626c8d08d60bfc62c4c4d89b29b369a31489cd53abf)
(u 6 9 0x92cec63d74a8a4e57cc5a6d2449eba34446842b457ec5a686894dcfa44689766b96f5fa8caeb1e6b1327e29a8d688c111abd9a829d7a146c568d342751a58d4d0d19da7547355f9572f446b45771f))
(br 95
(u 7 12 0x18f1b21b1f29f17282555411790d9b8554a6d9da23061b1b21b1f19a1a240d553b17afa340ff8fd350da0898c366e19abd3446894d19b0d5ed06da086a7d1b1f04ea34b1a9ab9aac5ebe9b22e506da2764a4ac68c6c304a568c7caaa8317a68a6a829ba444ca9a9bb061ac52261824ea362e55c3ca7f1fa0851c7d17046a263e9d2263463e8bb06ab35)
(u 5 7 0x7b25c659124352f7329a35e7f1f11f436a29398a18663c354337)))))
(br 96
(br 104
(u 6 11 0x20cc723ed718e6bd2c04da4f496bc6d139e9591af519ac8c2a28d13b4290d49a6e7a2a31f35d132265763f3b9aafc24f1b24e6bc8e7a4ec86d0c236ba9ec9e5305)
(br 94
(u 5 8 0x2ec82b0c4d63a23a9b52d6a09b5ad2426e933d2b335919591514ccf60ad7)
(br 99
(u 6 8 0x11ba89fc1427fa5cd48da862ac318ff4b9a9a6a72628e94b156a59fc719a9493fda6bf26a3c88ea85324344ada629c995fc7692c5)
(br 79
(u 7 9 0xd31514d98a475a6bf0a76983fe92852851f5fc5c4c82763e8eb4d4e4dca8abb236b8d745d132b2a4c74546469baab1f5fcd42d4a19b83163aff8288ea9da657448a9c26e3ab5131bc88547e9b171264a50aa4a3f33099a88ffaeced7f0d)
(br 74
(u 6 7 0x4cc44e97751862be6769136a198a4a51f69d74132b929da6132d328b355fcac29da626cc510a8f942d30be50cd57f17)
(u 5 9 0x2651746c5247f2937b14f57ba83fdec53d5eba29ed34b04ad1f8eae5a62e5172657f51))))))
(br 102
(br 134
(u 7 13 0xc932c6798665847e92a1169509e45fa26a27f02fb18cf2d899da45cd46822669fd7c5cd466e2d3332db3f5460a9b1694ba621e445d5a8919e98ae6a223e930574f27f24562649dc4191e4dae48bafc506568bb2e7e12f5b12625d721378f5ad7e5ad973f2fa64cc666d3)
(u 7 11 0x46936b934c2a29b34d6abf08fae5a695065a2e3a928a115d5ac7450a3a69a492b1518ecfc197278eda444c4d97f1b9e85ad463b494488dcf44cc8b4d847a2da71d0a1dac8fb4869ccc41ed2919fc9572bd0898e913a1b1c9191f6991f11f4bb4d7213f93a82b512ed3659250494a90331172389923fd445e85e902b9a88a6a8291ae6be9b12e172814d8a128a894fb4d7f17))
(br 90
(br 162
(br 104
(u 5 6 0x8d5748dcf44d52989a4c49e2e52d4189b2c519362757e2bb41658972bb3f41d771f)
(u 6 10 0x12ecb1973f10a5789ad6d3f1555257d9ea3b6965a048f8b934c69afe561f45f95a999aa7c45e8645d1d9a9a6c7))
(br 168
(u 7 11 0x11f18e35da283844af4358fa524bd6bb4636246ff197278bcf4ac959448208bf48af53215d8f996d15cc9491a2e1329f11a56b4424f5944af63f3514a19f5912e91295322b2ff23ed74492b2b325102256cf1fe97468974dd05730d14234c2509b8698e246715eddc19596568af35c6a0d75e9c4ad36d7532196814343fb1c4d82fd378f2287f0d7bba6cb626c3f29ce2bd44869c5c69c35731d)
(br 174
(u 7 12 0x5ea64c90d74c99217a99324c214329326d21494ccf52524648ef264cd44f98f29c09548690d36831cfeaf26e4635d9e33c3d0cfc3830a6479ce94c26e7e26b13678c726e467f2a86bc8c835902849ab459f593c89aa846bb465231cd1649f4948f249c93ca4939e54249c5686bcfeb2bccd4368f29b4cc746789748e2e2144da5c69b3e1a18c3ca344297e65a6da2b9)
(br 147
(u 5 8 0x4f54b7123a8165c5c6793d65b448e835e7a92a44659496bc7512bd)
(u 6 9 0x86d048b9ae86cf45c84757b331973fb684bedb3f5da6c226bb9f88bcf525434b68494894a711259fa2e869fe97431725d8c32e696d3)))))
(u 7 10 0x1854d495a088ecd463d7c4758a4ee6b4b1358e8d146d057e2e4bf31c8fb460a47c8f93f2b0858eb1c2d277a48a4a05968fc5da609f8fd0505094a6eda22559af94b2b3419aafc30e3e9598e089b4b2e2ed3018c8d65b462615f9ab463e2bca0c7c469354c50225d16cb8bb253b45)))))

set_option maxHeartbeats 0 in
private theorem b57 : ClosedState 218 (0x200102000400000000000000000000000000, 0x2000000000000000001041259fff000000000000000000000000000) :=
(br 99
(br 102
(u 6 8 0x224ad11264acc8ea7a32549a886935ebaa10cf24d66631ae28489598d72cd921673da49c46493fb3864d5e6e2bdae26f252d464c5d7f0b)
(br 156
(br 122
(u 6 9 0xfaa1062afca6a866e2f5a682a440f46d5e89bc2cd39e87d20a8c9b69a34c6186d45c14539222f54269095368fa79aeb0454c82d74fe5b55d628bf29da69d)
(br 164
(u 6 9 0x1134c6fb0d2fb3d079588a234d344667ab294514e29d62509f60a2331314f16e32d70fa69bfe9a850589033d414fa02cd964f3d52857cf68ab51318689bc9cd342e7a35cd33150b82889b169a91)
(u 7 10 0x4f66e91a0a8cb5c3493f44d22bf24aa7a2e34c42afe1a0d242982a70b646586d710a44d22bf5ee04489235648589c5b6b88514e52c9c244a562c4caeaf24fcb6d75087744c858fed713249d42b30d38ba9c698a762afd5f730859e8579f6ba4ac8cd344646bc2cd342cf52a0c5899ff5d095a6923416baaf3687d1ae9922435cfab510b465aec10896b90b5fa457b65)))
(br 96
(br 174
(br 148
(u 4 7 0xaf2790ac51a20af36c151da7857a567b27)
(u 6 11 0x4dc55cf5b48216674f4ac21662e36ae216797acdeb249c69cac1262eb171acbcde931d2b228450d64d21598ea85321b50d14e7d64cc491a2e6993785857d64aca64b2923acd2429cb24ab264f3d))
(br 162
(u 6 10 0x59c7512b26f678c9842beca4f5ea2333d16b1da490b314d346702216752328ba5a14689267a85d4748ea7a7da4a5c4e9571a67dd263a0fa1f65d0c9c99f54e59d2425c6f53a54566927ab467b27)
(u 7 11 0xd323ac529b1923269cf49b9a607a691e58a8ce041131d9b8bf29da68ca5c4ded64762e2fc61a9da629e7dc75296294f8cd2c5543ef07498e88be2c5ec744a97aaf1a24291d1fd6b499ec9c989498e8d12f67a25f1d4c51921a68cf7024745263a23b492f67b9309e9fd192a91d1af3d428bd4ee052e1af3d29b311ea0f24f29eb5a16931da591927f1d0a75e94968cf64f51)))
(br 90
(u 7 12 0x5fc744ba96d7050c750ad3055ac94b1902cd263a22f5752559059a4c742cd265783550a946b942919ec9c8e9ae13fab885a4c74ff69925137ab94b1aeb1a4c742a87f106b21e4fa29c91b5d233d93d744c84c9a36d8ca1a17b6592853967270bd308bd4b84d2f47d42b5e7a17693d5c49d13498ed448e9599e88990b6bcf4448fb1da48a714abf14952acd260c34b1ae59a1459c9d5f45)
(u 7 11 0x7fa04a5a4e564c9ae836dc44c992324db5dc0abc8c8c52fd322fd12bd11d23a9ee052e5d93d93d5c564f244a32f517e4645fb24688c48c98a61062d9cbe3a9e4409a3514284c8a72b5934f57927464d1225ea504fb0fb569695054ed3035ab4a7b39f649daf051374161625da608e8f4d3695047962afd2345)))))
(br 96
(br 107
(br 134
(u 6 7 0x25f494e4a4891d26ba3ed059cb145a97e9b93982c2c47ed64e68e2fd4a144a49a41383fd2482bca664751)
(br 94
(u 6 8 0x123b4923a4927acc7437951ac95d24751a48b51a44e9054296a89b4cf40bab59b89e99b5149e460b509e4f3f82ce49ea0a20b5118739a983e96d313812acf69319)
(u 7 9 0x1927f127aea6493ad40eb5d4c8c927b195389eb2446c65864753d5ad245a94612b3d3f93db288b1277d9dc8e9279ea869219a216959eb25ea1275a9934b1279ec8d5f17105aea8a4ecf58e89da3f4d09d5357ef59c882d649190b490fe2fcd23bcec5fa0af59e8566768547ca6853516859dd9c4e69a132859ed2632d1)))
(br 95
(br 104
(u 6 10 0x1454693789a3a7fa4ca6a7a7f9371de3b4928a899397fc7c0e63fa1439a4d4e23452b15193b88d0f69b2cf194bcec9e93d2755907936d3672f5)
(u 7 12 0x23e7fa5cb29458fd9c4163f574dc4754e5367231498a3ad3ae97b4668a9509194a7fd250a475427a898a3b6927a1292edacff8ed742be9b391ea57d152b1713109e9fa2f49ae91d19331b498953457df67257cc510a39a6c8e99ad34f88d01e6bab4d263ac529ed33bc344dcffae89b097a4bfdf62bd6a0af469375f1761ecff5142e2eb3))
(br 103
(br 104
(u 5 7 0x28b1914e5e9458fc1449e2622d4eb526e294eefb0ee539f64bd3d4153697)
(u 6 8 0x143591f6a514e93146476d23ed0512251b4eba232a71a6c5a2a544652e4647d96b492332b53af455c7f3b89b4b8993ed8a136871369714fab9dd724f46d1a6a32d54f0d))
(u 7 11 0x648a31464aa0a971a2869fe3ea70c91fd664145ec654eaf1364ae4e3ee623ec95c1672145a4ce4a2cae32ff1f65ac415a359324648bd7dc5d4e2cd1f45d5e4145265e99bec1669729df62cd933111f7dce4a9846accbda4c65febb05a69e42942a78b9fed3))))
(br 102
(br 107
(u 7 10 0x14910236889a4c5c0eb3f5caf428491966729494141486a2f2344845d662d45b0fb9fd6451c811cd257a89a8a6ca296a2d40f33daed069209722d225acfc4882c89b44cf56b495e9310aea3cfc1ad479ec8e2f2705ad2c9cc1445cde1a2bcbf52c26e5e45cde2f0b)
(br 95
(br 105
(u 6 8 0x11f0c247d869523e30cb59bc349ca7e0d34916b395089f2d5120c3251bc4bbed72bd0ff515129fa46224369136b48e6317)
(u 7 12 0x17264c942e4c98babaa2cc44ccb55e9661774d8bce4519174f84f6928959897a244dc6eb95ed4497a7e09248a8a3ef032fab84e65ebd0b544ace8e2529106d35ae42f6aa898b89751c33cdc2edf64c539468891acbb5cc5ebe1665ecbc5e897a25674717a19d3e225673702f2ec6b5c82793a81648bd44c5ea29b17a51c16ab3c2a629fcde1a3d4bd173aaabe2f0b))
(br 103
(u 6 8 0x2f44f9492928986ab425d36136919f83eda69511a4da7e561f6d30fbaba6e1ab9046d14a3829f61369396c4de4aa0a8d4226f0b1724ad4944c9d6ab3)
(u 5 8 0x2cc11293acd2e12eafacc21c8fa5d67275d8fb69bfc192b35d92b10d4bc7da6af))))
(u 7 11 0x55d031718a464992257ebd17e47c67c9d2217e914f8af077a4898d3d5e918bd1424f3d4a85ccf62e11f51ae61a1febf09799946b95e85fa5457c5c0fe975faf53a186bf19e9502fe7a955084aafd5f1722f0d0cf9589fa563e5acbb19f3f4d91722f6b117a7a773f5faf5233904994eb967a2e48c86b3d3e19e9fafd7ab5))))

set_option maxHeartbeats 0 in
private theorem b58 : ClosedState 218 (0x102000400000000000000000000000000, 0x2000000000000000001241259fff000000000000000000000000000) :=
(br 102
(br 99
(br 80
(u 7 12 0x1594a5490248d3499ea3a551598e91d9fa2ea49fc4f525474f22471345c34c769227aa0e64a0985920b3050792dcf6535d102348bd449170d31da495d15e59a054964d44129ae92350693130b5aec2c3486310255448d618d3a224a52acb33fc5e7a1936f1373c9930b1930792865e3ca9a57570fea98fb34d263b69023e7eaea9313045bee7b173f92b4dc1febe9fbee1739)
(br 100
(u 5 7 0x932d4ab14b47abc41c8f7a89d0fe8f57ab4ab88bcf69222c4b91ead255ea2b43fa955eb3)
(u 6 9 0x1e6967da3cad1f624d565ab2c499f63ed2e1fd56b32462ad2a4795a1233cad49c871a4bed969100aa97a594947646cb5a859d24bd07f91f698bb2df689)))
(br 139
(br 107
(u 6 9 0xa0ad455bec7ab240a3cf592fba49eaa31461f73f17a7ac8d3608950ad4a0b25667f14b5a8a3a663fcf6462cc3fa2d92af)
(u 5 7 0x196bb1f6b325c5d8bb65a3c32e46176cb69a7c48c59b25761729b698919d45aac44ea8596af))
(br 94
(br 164
(u 4 7 0xae8b55055d4e6273d2d23487d88b5ada5131d)
(u 6 9 0x2d307474a8883c951db4a2455867a2e0a33da6b906ba059e89ce467825e3a89ac8d31164ab3d7233e732b2162d63a23a89ac88eda433da69128d7247c2cd9e6bc16733f))
(u 7 14 0x34ccf08b2d440c159e20f05659a69f23a2735f2da3d9ff693f946a291f23a8b19e6fa0857ed3053264a7d89cc94449255c8811b673850b92f6898edc457926649435d5a857c143249d57b0c5c56acf9582475d3ec67d067b131f71f0b5ae8509e569a08977dc7692b3))))
(br 96
(u 5 7 0x575330a35e9f6a119e45d3e63b148bae419e4f98e561624ad3c9f8b831a52912168ebd58ea7)
(u 7 11 0xa331cfb5d119638cb2e62f3d172bd03d5e88ba7cc72f5562e445cfb3d22e5063ebd4a84babc5cc1c8fa3acf1358fa7c3ee7e28cb14f66317085ac54e1f51d628f52bccb56b1e8a91065d2c205973d8b84bbfcaf5e93d26a6927f7120e5395965aad196393f23e8bcc48bc8e722631f15e4fcac4c597170a757856a25ea1e499224b165b1e8a9d067a9d3e08f57ab4508b157a9c4f4b121e7ecb6397ab5)))

set_option maxHeartbeats 0 in
private theorem b59 : ClosedState 218 (0x42000580000000000000000000000000, 0x2000000000000000000001111fff000000000000000000000000000) :=
(br 140
(br 78
(br 129
(u 5 7 0x971525a88f47d0e2fc41accfaff17ec30e24ed06d7)
(u 6 9 0x26c6ba767717e4d843cdcb62ecef1f0974d85fad5aebd0ff5db2c9e89b26ed7154418c335d2e41ac88d0ea9720e63210c309e9b1dc55eb69b96e3e176c335c12a975da6d7b67))
(br 84
(u 7 12 0x12d2fa4959c29d870f1ae0b4619a68e8b14512eb9277753c88d608a726e5a1a41a51ab945d944b4d20ca2e9e495ac88e9444ad644a9a6f2564ac904174513cae4baa5a69b29843ed0f3cb14116973483cbfd0e25d36b10e64394510e4dd645a207330f2565831f8e83fc93ba9e448c96499fe12cff6668e24e668b17335e9a1364b24cffacc6cd275)
(u 7 11 0xc3027a06794cacc7fac44d9ae2c48f97a81a64aa254c22cc89ac4bd3ca8c0bf51966554c8610c29f4a8ff13697588236ca9ea2c58c6c25cfa46d4572bb27a47d652680979ea063e0728d49ae53e0819f57e2f5069904d4d8fa8d1369551826d2e950754ba654ec1079ac849a1e2622c9f079ac88da390340a8c3e841a8d02976b84091aa7083408fa977f89323449d269f0d222cfa40a5d72b5)))
(br 90
(u 7 12 0x8ed2415d331511d6b3216b82a4979bc85ff0d0d7ac84bcdd7210f9a9046b9735f173332f31d9c81268943c7482ae44b96646d46d7a4c7c0d74fd64f229d524ed72161a58e628d0a93d6448aea52d068ea244750e48aa68227456edb1d21e63a0e7224cb28ea9ea7c9d879224bea3146638d78da9e9313)
(br 84
(u 7 11 0x2626924444ae447c6bc365a9705c9e62611b13a085f6b31f1ee8f91f89a36630f25abc92d988989d6924b47fa4f210ea8785d9d51a1d52f318fc1425b1d878a3c3cc7898d728e05b45106cb13476822171d1864b5ae8ec6c638758dc4e92116951342e92a8927444e9265a3e750611a52a254ea9725e8290f89a348f84593430e928f9d6f2126b94499662fb)
(br 92
(u 6 9 0x8d4987325e3f311332113132a9c224e623e8d4ba6c475f6828511234d88b59a367211b2310f5f91b1315749996fb0bfaa93b5450f469633060b1f9884ca3446c144f88558afe42bb)
(br 93
(u 7 11 0x5fcc44d92d4bac45fd245f85212a9709b58afca21411ea514eafc44d3a8d2cce47a8da5d533476f22fcfbac826e6ab3dd486967acccca9ace17e82d4d67acc766209d28afc148a29726636a36720bf89a7ca3a4a245989b44e464b8f547427cca10eb337c4df623f1d23eff12ea389f9bbd47bc4d7e99)
(u 7 11 0x5f96313186041c4e1e273137da7444e1e30c877da65662270f1eafb1ea7f8f545a5c4ee2611298c3dea8358b1c4c912485493c8832fc4c8bf415129753b044b45fb0cd786885afc56d6629d7e20e6f0f7a835d7e82d644b959448bf25d33311515f95b87ce426f515f87982d263e2733b4142fa852df2d8dafc4b51f448832353224e42d6456dea890b65667699a0835d6d4b0a7418f33b9cc3e26a3))))))

set_option maxHeartbeats 0 in
private theorem b60 : ClosedState 218 (0x42000d00000000000000000000000000, 0x2000000000000000000001111fff080000000000000000000000000) :=
(br 123
(u 7 10 0x13b42c1124bcb68256c3d92f4d306931b1824b848adb41958c111baca769790c345a92d2829cd35120b645a245a9ee7e60c4c2de7b9f8acc15824ec9bc6c64ab3054b85fa8d139c92d14d9b8975365b1b13d3d89fa149da5d4705a4c7c8d846d83375085cc843fd5960c7e0a1496093aa11358da8d7f31)
(br 143
(br 81
(br 140
(u 4 4 0x3143dcdcb926625e36a7)
(u 6 9 0x3243da5c4c9929d09da5d724ed829317e4b58225d4e0bf3dcfcc1629554dd1d23b0515ba89422d4c12fcb513492b6326aa40c50cfe5a56e6f390b91124fcdd2d8d89749e0b31))
(u 7 9 0x2248da06b325e24c9d90a5c1be925588929cab4b825e934d2b7034fcf6089a48ff1b1121fd3b0313a44a5d66b517e2b3278292d17254475acc1642224859263d8a14dcdc4b8bea88499a5432da48958a14dc9c4bc6c49c0e32c1))
(br 133
(u 6 11 0x172891161928b378feb312740d5b5251259ad45585665b4d095afa5e5f91dadce51225e959eb492be4dd7e97ce566055a550593d7cbf04eacd7f2f98b1c82889ad4bf3ee923ec2864f052fe62c1)
(br 98
(br 96
(u 5 9 0x1cd27448934ca8ca923617e7dd6e3b490a3c4d1b50844932a35fcc4538a3a0d524c54319)
(u 6 9 0x27e284999885d2266f07989a4d12ab0ab9c8ab988ab44aa42457e2fc44e72a4aac4ad135fd6d122fc9695654a2496a3b492262fc89aad123dce67e2fc99ab25d0a189d1c5fa4e62a3))
(u 6 9 0x1050b1b11e2ce4e53c418692052f2f8da8c4491946d2e06f4ca14518baa159b1c5a8995251950b0428eb64355b4ba6208b9ba32a1232b56087aa071d0a395c5ca08a998c6c1fc9f126bf60c653b33)))))

set_option maxHeartbeats 0 in
private theorem b61 : ClosedState 218 (0x42000500000000000000000000000000, 0x2000000000000000000001111fff880000000000000000000000000) :=
(br 99
(br 122
(u 7 11 0x893248b8c9868ff908899881e67f0d02a4eb0d4bc8531a3ac44e88d64821f2dada245893a974c68e08744a7464ac6a2bb11dac9132570d4751244d1da4859c3c21f5b51d13139c90d17f1b1530f98b14599823ecbf8e8a72aca996897897aaeb6890c354cfc8ea5e9394387ace722acafa7efb037d9d354488ecd4439bd530f2fe630b)
(br 97
(u 6 9 0x770f65992e851191a70216719b6842a647fc6662a1096bed2e2744ccf44cd4662bb18214e89ce4899f7495994921f3b4b6630b226f7)
(br 127
(u 7 11 0x48c5f997210d2485312633d588a4c14bf62893082cc4d2a72924850d9da0c86b2def2b0a1a08a1989310bf98ac4bba393117f4143c1f6429c95798c8dee43d2307d9c8a198a24918a143ace7b130b5349310cb9181cd4f233d92e09dad9f5673d5884c57e1f567512462fcf64b8899f5673d5d858942bf07b34a9c56d3243acd8b19)
(br 137
(u 7 12 0x62d0458841aca3b3917e7ba16274b1a38b12ecbf3125a1525dd6e822b7452171d9c88109d559bc5fa4e62890bf85893126a162b0409942ac4bb9e8bf4bcbea6aaccfe16b30579191228497b425720c995984e4bf3104595cbf230799ca268e29289132b309d9886d26647475d81e6728ca1493629372fd2f0a4db6964e464ab3499bcfe1627289146c1049a857f31262908bf9cc8dee7d)
(u 4 5 0x524fb183192563ed775117e43df70b)))))
(br 93
(br 127
(br 140
(u 7 12 0x4dcb51668d26e988b1cdd279191749d668f2b2236626098743c608c510ea33759a1cb39922cd6a13aa8cc47b2cd1aa713a4c5232ce7a11acb24c55e4621d6685a8a8e23731067b1aa32310eb31579bb063ebf10329c10ea2b3ad881dd48187d29c8f04781acc875151e6e3051b0ce60a37952de49d37b585ad3e6b2ceae0609353e6b2cea62cc5398eb64315b81d1c4e9454ed8226357a8dee3e97)
(br 143
(u 7 12 0x81ce40874d2cc979c85ca5e424d4a3a6a9ea67212b7390a72e637315fd545c8971737d32844a5d31aa8a48519c8cc75468b34e56a159818f7a695159ce52164cdc5367a031bdeb6972cc4deb213572c190899d4413f57a9b04242a731a760b69fa9bde6305157b3aba14e670155729781d4440e7a46a748bbde7323)
(u 7 9 0x13d43c91a6e973249089b973338e89ad2460c862e14f318dafc9c8a8a34a89635467b4191853c8c3057e64840d7e992caacae52f3790c344c44c516a722ebfa388d2d459a62870b34696a64a9c7a8be46cea87afe7a27c5a992a719649afdef13)))
(br 95
(br 137
(u 7 12 0xf51239ca631f46c4e63f571a3139b1c5e8e0b93b9539ba2f4727298c7efa491470de64cf6ae27cb351d0b9b97c24eaea48919673d2a7479b9478b9212428daaf31123b1ce63e750a74dd579ea3e2638f54e8f0f15b449496088bce52191833b1e7754ca4a5a8fa7e62f7)
(br 122
(u 6 9 0x7d4cb061b23246a4a631b09998891c0e731f043cb53227417c874ccb6721772594f2f90e9998c3cb48c15c84dc8cbcad34725ac9a0864a5c4b532b306f4cb069317)
(u 7 13 0x233373dc466ae488bdace6953c7c8784d693518b849a1e321577d8589b49d3b8a49947ba9a1c44932544c14b6929ca463f1d07bce63e45c91c7c8bacf378c85464640c9360c669e464544ce60c7e3a1746f10da8a4d4932c1ee49be9050971ee7a58905448cc4167a588abc151249b3a1e10f1ca34566cf19a8c7e62b9)))
(br 123
(u 6 10 0x14ec32e48280dea72660b314d8ac94937c144bb25861832122e87a473921e123a2a5c26a7a525126f82cc5731f13e0a7becc61e225235a8ada2491a9d9313)
(br 135
(u 7 10 0x11f54489a32c122644e73231f655c8726b279e8874dea211b350775591b678fcc412c6f1669925ac97a8218ab51122619eb2d0957aa767230cac9629e8c34eea2b98c85463e93a44c313212725d9d3544bd49d9961551b2cec18fae6629722625a60a6496b25ea5a444d3a28ef596d6c2752d89c8e720855caccc18c81a4778f97a21c957aaac2f9224ed7261a5c7a9971594b44efa97a3662a7)
(u 7 11 0xf44f8ee65234b50beaac972f844aac97a8cb44e6272300c69540a5d360f660aac9761891ad442a5ca8a3573192361026f609510bec198860c9ca8cc46197359908a8cb4a6c6e93051051dd2e4147723767a6a462e566c9097d44a6c7d0223a81b58c99249ea3f671eb519a8f544e461922ac89326822ae42f50c148d562cd6a64c4c96a4253489c8e731f09761853e3f515cc654f17)))))
(br 95
(br 81
(br 123
(u 6 7 0x2248d264a2a62b926225c544a1ad9ee3ec30c54c6923153196a1e30273262851120fb5b3dce54313)
(br 143
(u 6 9 0x13248b149d1728912a4e87b539314489512a9d29c98a246767186136929b87b1929b46d4e2144ba4c98a25735126240e3a4e5ea4fe26a109757464d0aae9744b92e625acfb42c89d6e730f)
(br 133
(u 5 8 0x89889d2d038b860bd5139bd2444966227170ab379fce487853e36f544e6f31)
(u 6 8 0x1eb371eb170a18b93745e3652c7ac6e1e4ad2f43c525eb1799a9c44e8e3054e29d4787919474a3c4c9189136949608f6f59b8851ea8ed25194e62ec5))))
(u 7 11 0x98c7c136899c93998c4c3ed0b0895cc7e3a47c8fc3c1ee4222692f789881a244b859d64f23dca75cc8447e0647c9d4bce45889ec6e3f197fad447d4b18453a2e1dcb3a8ea78f9ce361317ad2e1e049d263f1d13a49bd426e938fbfe0606399a9c3d9361727321c8dbfd271f4b8292a1959315263eff11f538612927350c4c2363e227212a33149ae5eec1))
(u 7 10 0x192b109ea3c23e071f7f90f12e59c9d4e44c89a828924e977bad48788f2071f7f834936b1126b97baa423e97879fe21e7b08d3facc414958fa5c4150f9890f12b968738dc7d2ea32327f91987839a843faacb2a1a414e6978fb054e04beb69796a9c43d2ecb05390650cc61e64c4c22ea72a52e1359dcc61e25cac89754853d6583212b27fcc60a0cb56d4e9764c7deec3))))

set_option maxHeartbeats 0 in
private theorem b62 : ClosedState 218 (0x180042000400000000000000000000000000, 0x2000000000000000000001111fff100000000000000000000000000) :=
(br 96
(u 7 12 0x81afc0957aafc40e6ed7998bf8fa743d5030894aa5d7eb1055acc57a0d8e152a1206a5a0dae51d035fb147a96311f69d5c5fccc6bdbce631cc3548ff266f54b9492f49e93a41a8431d8a20e66f5a593d1ae9d1ae4f93a9c23e775c891a7caf4d8af25d6628c950977aa74629f651dea4f0c925d4625d2a43c7d4e2247fa5436a1a4f533c49542bcf54ad1c7aa3a7fa5d7ebb)
(br 88
(br 82
(br 101
(u 6 8 0xd312d638ff69a84478a7318a73d9334fc3c27da65d8ff63d4417e1e47844ad4d3538b2d1dfe2046b4fa2c5d53da78a3a86d2af)
(u 5 8 0x3ec5395ec51ea5998ac71665caec5445f284438f7471d912087b89646d484aabf))
(u 7 10 0xf5242af065abc32d5e69a3a045f8f53fd8e18e812a2c9a6a242edea1eb6951cc92a24c89097b474f6d2ff5fa5c31d6b408a88c254bd59231c1557e56d2ebb7facc1f6262fc5f9976d19634d8b457f8a8916bb0975fb4d72116bb7a869b14f517a4b8aabf31a22747b99212ab2d5f23))
(br 80
(u 7 11 0x28cd31234a92f5485fc0cd317e65abe3e3d52399a7432d635791d698baa8c1cc97c0afc22d2e25742535932f096d3d0651d2312aa5348954ed2e522bc7ad6d23998a31726bd3ca5bfc32d5e55c90dbd4b63c4c7d9ae2048b31caf65c9e7aa70f5638408f5a38af2a5fe7ba687f53445b1c81abd4a2fd4154646c5)
(br 92
(u 6 10 0x1a75114622cd3166af40b14544e227b711ae69d45022cb334f642a72265f889a24c518a1662aabe7b7140894a5e9ea1cbf0f5869849792f20a7a81a888992744ee33d09a2a3374cc7230d9642bb)
(u 7 11 0xc55987a9b6a22c6f58698450551538a6a474106d4386d5fd4576710a7a692e44ca3918bb3151f59a0444cd73ec84a5a261d489147a6d2d130714e825b1dadacc41a958b71408cb1969497615e512058b451ff1da0853a3e5dbd642a9)))))

set_option maxHeartbeats 0 in
private theorem b63 : ClosedState 218 (0x100042000408000000000000000000000000, 0x2000000000000000000081111fff100000000000000000000000000) :=
(br 80
(br 138
(u 6 9 0xbecac486268d94f95d1c51e630f29e44d8a44d7e29ea714f216bcbc35ccba79311f6825348d983497dc9c53e766284c6833b46dae053cbcd74b46d7e2d54f50596ff)
(u 7 10 0xc3196ff1821a539528afc9df61f460db6834906b99747bc87da0c843fd7e505967d829e6215eb552b2c45a8253bd493bee8eb12e230d234a8c3549710c295435621496bd04868d7a4d3d26254a91864bdeb0d0a36b84952d254f2904392c1cd4aa71820f42a9cc6152a2e9e56d2323a7ab0449e8e86a5731a0852d1c52c3ca4c9df6c5))
(br 88
(u 7 12 0x21e97bd4adbfc25ef5a3c849492f12effa3cac7f84b68e48e7affbc8712257965ad45f913438cb17e65a1c55d035f9f5fe2567d29cbf14ecb578b32421834795a9c1fe835994e5f9f5eb4110d41841bd5660d645c3c096af53b4c958258f6ff4c89bc0c9dcacfa1eaaf45a0d8a46cbb2370d21f0315151dff2b5f849d17530a52256a45cad974f13b0a8d1e62f523a4b6264b5eb5387a4efb)
(br 96
(u 7 11 0x7dc5443d2607da0bfe2abf0712574f49838a74a0a4c5a9f6898ab5ca48932bd2a07920d264b083499ed3220d1623b49256a4a4c5193af52be8214a7724ef57db146b9fe2be627a8294d72f07d4ca8c4ba567625e35c4f5b64f411528a8bfb691b2792f41d3c57c9f93bee9213b6bc546bcf6425445e526579eb4712657ca497c5656a7)
(br 84
(u 6 8 0xf532c59566cf2b243d3ba591da09674ed2b15f0d98ca421457c35666592f236486fa4913a53d9c98a42a0cedaf15041a9ee27d86ba0c41a9e6235c42926872be82c5)
(u 5 7 0x44c547d89da0afc0e2930d7a8a262a3fcf529576b3046d04a4d44e24ad0235e42a7)))))

set_option maxHeartbeats 0 in
private theorem b64 : ClosedState 218 (0x100042000400000000000000000000000000, 0x2000000000000000000081111fff108000000000000000000000000) :=
(br 107
(br 96
(br 129
(u 6 9 0x28293257150b920e9ec505a9874753e76524b993b3c9e9499593d32699a7840a256a61c7c52cf2274cf9091f33d0e12f492e537141c9a2a835184da7d7f33)
(br 149
(u 6 9 0x51c538a98d84ba4e97291478d8a4c6c53abeae15f4729f4d93c541cc4bd4e978d807344af48153c164f1f13e1125ca7d469097f33)
(u 7 10 0x82c7c2bd064db3c47ccf97915898a0c9c49ca446d2e93c7caca3e5064f1559d242772fab84bcbe9651d370b5cee7b1f0fb62947679471eac953cbe362bc1dd4c2837d9798c2932fbea7c52529303655065e8b99c348d8a5a4ecf0acc9e77152b3795a85e65f4b09767c6d2761849deacf0fb15a084ed4e4bef66319f5325e173599da7c2cb470cf4bcee4e15941b3c9d106a797a2e6721)))
(br 84
(u 7 11 0x98a94628a31474ec8663330509e69651898c34a5a372b97ca4818a15654628531979794ce431f1278996625f3126341868a5103610b6dc4d219572a10a7cbc4e95f47b892f94cc65621ca381850b0c19483412765665e58c8b27445abe8f3390c5497a261135ed06924be1a20451d060611b619c42ca61065acc5666b9038d9676053e1cd27145ad642cf)
(br 80
(u 6 8 0x8aa24485164557a3fd669d1725e8b320abd95845d1e42a722a81840ae41554ec959a8c2d73d538174a353ace56274c58189d05d45a9e42af)
(br 92
(u 6 9 0x8112145a3e10290a2d0aa70e24344f6e30340845517872b33390b3c4561a12f0d9889daa31f24c4ed1f86a9d02266a790a8c20499a5c996788aa6333498869c459a5686a044088b99c854eaf)
(u 5 7 0x29e9a4862a8b14eb308aacd0219642a311586862d34a7c560610290a9d66af)))))
(br 83
(br 144
(u 7 12 0x3fc4be7611b61976205a73b8f8bb7f857b3e26b90b534d624ec9d8ff459a41c52f31548b7cf4155174714a93859abe631f16a1672757bfd42cb22628f374bc2ed3e4ac7e621465dd2c4ad2a4fc6dfebf07faee8e09b91a5ebf998b124e21b3756d2ec1678a8cbc2a6f246caf0eebbb5d1ca88d3accee3ef5)
(br 134
(br 127
(u 5 8 0xa892f48d372fec6bb1374beb632e86162cb2ee770f095a8d7e658b9305774b)
(br 135
(br 152
(u 5 8 0xcf545330c15dd1c60a9434e76b91522f4f560b0ca78cb4ee862ce63282772ceb6af)
(u 6 9 0x4a48f881acb0c348b1659662b38751d8625e555654a284b108ae469a9eb041a7594394658d45733b26e4b539a38adcce8256e5e23f4d0ee59d6ca5b0676f5))
(u 7 9 0x4c451e36f5186284b1305ea3d460d5e632f16799a3655d3346e6e4c4a91599dac412f337aa76c197b3cc08d356d4db886997723a885dd8d330c197c6c8dd65864dc579774725f394cdea58c25d871b27a4bf0eb3ccc17281518c14a8b958b4e771f)))
(u 7 11 0xa0aa45ca0461a8425f1f618fb7ab04a08a9679270b940982bb7f8c1142cb0c38d97628e4efb8facc57c97659272a44aa0a9712f7aabc5491d99a4ea3049d52af82b2c5883d52ec14ab4e3e24ec532dfe23ed315ebd0a32bd4225c979ff4b60a557f2b)))
(br 95
(br 129
(br 155
(u 4 5 0x266266c1a0bd45453247d6a121a8aee82ff)
(u 6 8 0x50c59d2f3329e6194f1833329e619deae4552b11d95ddc9996a2671d60d5d0e474b523b3330d2f1f11b4ac87b388fcf48f96a5dce6ae12b8fddc47e729ed5d2eff))
(br 134
(br 127
(u 5 6 0x43c31696a314258b4caf1315882da65824dd66131a3a652abb)
(u 6 8 0x9f28457ac44f8993bb042869ec3099c85723154214d2372330aed62264fb5044fccd82f508328e952e65e59c4c9f7570fb3bd1e1e5043d576992da5e9414fcce6f31))
(u 7 10 0x8aa843fe3e25e5e25cbb9bb040f2a32d5420e68a92ea10af4c833cce4bbfd6ab1a9af47fa6e55c36a5e3e52cab9fe9b8838fc6d661a6a111d5aac57a29f5751d2925299cdcff162b78d39c8892c52f1f4acac4ccc35c88aa8cb550898c7c247337acdc8f8b550576ff4f9470ff5dc7d4130c98ccd2a0bb4392eff16a61c7c2aebb7fcdd6721)))
(br 103
(br 92
(u 7 14 0x82a2e62a9266af151033ad57657a05674911f8787da3e87b3897beca79f616a81208b654a1c77ab83065efb0952a4548eea63ec9e45a1ca79de8e34c5aaee6e236c31598791b55e5efb25e98897bed1f9dccd2f0d07b46ca79eabb8f9660af2a5173330cb565c0c47d2e698cb44c2b33b8aaa3875a88fd9c46d2eaf93241d1c46e3e93dac595155491f69e1d864ec8fbd4a383123e6593b2e6721)
(u 7 11 0x15e7a9748116aff1eb210d32cccb52a627f9eb0d0b565c0ca484cece4ce5e978684eb4c459869790841c550362b040e24ad5c52cde1a40c879e4fb628c326ca0d2458c345052a828b558c0c61849d2ec3248c32d6765fd3745c8596a9))
(br 127
(u 7 11 0x3d44cb144ba2a28c54a7c1ed42af62b0c8f92114f4d8b529e8f12ea79866b8fc357234c81b258a08e9f49c8191fab8a0d270e878932166e8705ac7d3786a5d66bb0af548bb1153f966b11a640d774f4583155231542af6188a95c52cdc4570ea0c9c58abc5291659a1d6acb)
(u 7 12 0x197032767a8bb5c9870d0cb8189dae4cb30e1a970a3b2e062e45dacc58b2e1a18a53d66bb28e5d84c563472ee824ac58c866618aa9285862c56acb938b904a96290a6576166a161bd48197699812b2bcaa8586c5179ab890aa44ea8586284b113ab35ab2e3eaf))))))

set_option maxHeartbeats 0 in
private theorem b65 : ClosedState 218 (0x1000042000400000000000000000000000000, 0x2000000000000000000101111fff100000000000000000000000000) :=
(br 122
(br 88
(u 6 8 0x63a9c54a54639c426ca767c8c4de52a114163aac4c4594c9032f4a0a555e22e7922f296381852b331731726e7f9664b454e8f414aa6576bf)
(u 7 12 0x12d0bb5f8d3490bf679e42852d2763e0a4cf62e27e6e8fafd7612a4fafd9e34c13a7d14d040a49b2d041de49a524ea5e4a0d267a650759ea854e991ae508638a761a8456d8632d3a31e528fa5e5a11746aee46a917e2fc5fa663e1ff231fed311a23e65ae955236661b460a7c60a562ebf5d846c8c9197a246bb4fafcd35393309ed561a97176bf13330ca78689981b4d9eb9))
(br 134
(br 92
(u 7 11 0x67cdc3c99245264699fe67a9cc32ba3dd87731622872f1ff5569829d1acf91826962ff0ff69bdc1dca769b3e6e9b0a76b8b17f80adaf3734def2b13b5393734dee28f231379db4d9e2d4aea66c96b8c919269dc429ed652d2399d35ff3d1464c48fbfd7627c46942951ee77ae86b90ecd14331095188bb668aadf532ff99869bdd860a1988a18994b7f9dd4e19a932856abf)
(br 95
(br 100
(u 5 7 0x23e2ee6ecd19a61d6426f414cd763dcc753bfc538af6185dcf5151153bbde8313)
(u 6 9 0x898b2134d3494a447c3bcdc94a559a283158984d455fe98a644c8b51e45396b390b250a66262d43e9e42d49659ce4564b2508a198a65feb1))
(br 107
(br 100
(u 5 8 0x14e9116a5072241267611024c9521849329d4a590ea2929950533498af2d5ee18460cf54e7d)
(u 6 10 0x4c99495122528fab52564d92918675388b0ccd41328a0bdc2ce82935584d9c41665299f59bc959949418a9956aa9))
(u 7 11 0x8991349c5444d930b2c41dee695cbc3e89eced4a2c59b3733c96a6f1f1314c9624551f5481435b8ab1cbb64bfc26d6a504b53c87fb4c1a54226cb2b59c85acee524fc4c52e5ab3d1f26e27f3b2f33196bdc8a94222a655abfd522bc2b6a59d8a545626f70b5588b5137415d915295ee2bcbb53bfd92cb))))
(br 107
(br 92
(u 6 9 0x82b0d332d420b3b47d4623e9f5a98445516554c94de669317ecf23e989132264163e65b08c908b28d3589cde7a28489a37373245995d1ff7945c1656a7)
(u 7 12 0x8286f1f498a7a995f811f85de587310ea1872d98aad529501d6f33104d1d5695e68f3d4ca5242c7f06995a9c9baba99a8293a488e94e49cac59834cdd8355099c7547bca6f315492744cca8fa66c7c8a849a6cbf1de3e2829329e57492168a8aea2eb38f8c7115459674114f1789cf592a1))
(u 7 11 0x20b3154a54aaa522cd92335294555522b3154a842ccd32feaa9b8b582ae44a827b2357ce457b248a87b9ecb3aa8a798aa54207563a64b127a3c866cf532057dacaad75333158a544f532312a0cf515a4857a642658e57ce56222aaaa7ac764a857e33c5d9425acdc45c8ba34b55d89ead59f231162bd66c915e19abb142f74f89e9635d30d174aafd7313))))

set_option maxHeartbeats 0 in
private theorem b66 : ClosedState 218 (0x10000042000400000000000000000000000000, 0x2000000000000000001101111fff100000000000000000000000000) :=
(br 92
(br 134
(br 135
(u 6 9 0x5acf4589875917e2885fb2d1a0a73bafd4331137098cdd1773ae959545122e2324a12d7035d9ecec53845a9da624c469dcaf5d850a7c5d9dd7f4f)
(u 7 11 0x2bdea0c95d8a59dda6a72be9f1702952f45b4e6e27a66b04b191898d64b11a72f7db3c2a260ad66e1822767951a4ccb7db5c2462ee6f510bb9b99c519e449942c14f85f334a14a88bc8c2ee9f37060a341da899a29d434b3bafc6594f5084593eb527e9794f47b4c1dea26694f50afe96182d7302a8d3d3b11a50cc66ef7))
(u 7 11 0x1374144996a6482a5ee81c2e6e31eb5a4c81c2c60c6ca4c560b2b26e28b17918a94d5038792343c53c158a0c14a8c159a07056bc7c85a360bb5fcdc244b15d8b15fc8e2ef51ae2fcd711f8d93187cd53e236cf43d2b043947156b90f18a456928b67cfd5226b0f176cf59865b5c4bd16a71ea65a7c519764aafe2efb))
(br 100
(br 134
(u 7 12 0x53c3cf70a159b1c071aeb1d6665abc2cd8e4f61e7b821ef76598a5fa46b217e772bc7ba869ec303ea858e0c112650d066f631663bd3d7ecd0915da3e4b4b7c5d5e13f4b8a2359dcb35f85994eb10a7ba95e41a858ef50a9a58992d4a90f2979ee71a085195e7714aa0897296a5b0aa4a6a2a2242bd27619fa2d222c27f29c29526539f40f293979ee7116653866db44899b3b51a2582d7)
(u 7 10 0x8fb5c63bec47dae09952b1df6091a7ada4b5058fb5c31e4e182c72a5aefba4a84548bf152d77d87715eb30c3579aea98fb142fca914258acc7db1e162a429d4258acc294e25894f50b1e362fc91abc2ed7e6d15e8b17657acc0e3515294258b1c35d2229d4258aa62ef5))
(br 96
(br 134
(u 7 12 0x283490b496d0e4dcdcb98a1506ba26e8e952d224e824dc9550d3d7ecd0c353896942a562857b1d673b1412858a59846a4c1babc25537b987bcdca7ab937a4a857f3109ecb434869ae92e81cdc81d2d6a5ad2d13685a573726e336934b5f8528a3a38ef3b14b52cb44ed46998972a4a39fa4df6d7)
(u 7 11 0x81c757e99256a745c40d42254c51174acf65a40e0a5044757ea090b9ba842936d508b6afd054acf41434b5057e47437db60ac595935296a0afc2ce7e95c1662d70e2254a95088bcb6f21b49dd74a9b0845c72a11ae9393f28b1796a3e4ae76959e8a925663a5414aa163cec95c7e622cc9fb1c518c75fc540a750b5e565984b68ed70c53b942a563c6c27c6f6b8d749e8e14ea1142c552c5e92fb))
(u 7 10 0x2553122ec521e31e4e31d270a58b8a563c758a4ac2854ac798bec40c4f54b17968a117f712c8bf0a08eabf8baec3ee163ee3627f470a124a962ec74a8639447918f2d54bd453833ebb236582d6ba99b2c3158efb528cb2bc246af248c2a198826d6a2d4fa58d3150b2d9a52c8b8c77de444dcfb63a8491d0412a976787dd6c505f73f63cb5eb0d))))

set_option maxHeartbeats 0 in
private theorem b67 : ClosedState 218 (0x42000400000000000000000000000000, 0x2000000000000000011101111fff100000000000000000000000000) :=
(br 152
(br 92
(br 125
(u 7 10 0x2ee6a6522449e160a395a4c9aa8ea79059fa262ad71154f8d328d7abf17622aa99f8bb27c44a2aa99a8512361a26c10248a5d36cd22a46c8b44aa57acf1129f89758443d3c9f833aa66a8912e9b678b98a35851227d373523669cad4e19a8927c4b8a75189766af57f1f)
(br 134
(br 80
(u 4 5 0x1a6f702f9e8a73bc3c7b8a79ea2a2bd62bf)
(u 6 8 0x2ac14e7a3bc3cbf196b8a6a1a73b14625da6bd12b99b2efa5104ab3e463fda6176913057e27acf2a29eaec2273bbea6b158793734c898576777d8ac3dee8d))
(br 107
(u 5 8 0xb9994892a24fd3532a844f97abf27e22aaf5e86f1278fad69915ea730e5705)
(u 6 8 0x2cc416561bd7b3330c61882cfd6628caf34d7a15e61c14d395b142ec4f97abf1768bae8235765fcd52b539050bb9ac3d8713))))
(br 84
(u 6 8 0x89a3ec5053c3d8629d8ef518e26ca3a3e4ea2ac353becac90ba5885d2d130d246e833750886ccc63a4f0b0cd50c55f6d7)
(br 76
(br 134
(u 6 9 0x87a9c43d7667bd40a750a958e5db142ee1e4558eb30a77db5c5067a2ccd64f8b31dc6b1ea9fbc8bb22515a49933344f92abb14157c5712bf)
(br 122
(u 5 7 0x34c2aa50c7e6a9f155148ca50af41552866b0f8f96928411ef644cb616b3)
(u 6 9 0x2858e0a19aa7caba6eb3093286968ab1d7f130cd26d122fd2a31d42fb17e2fc5ec151249c5ebec57afd2a3dc31d8a7bc4c4ddef1b13e4dd7a59c7c4ad350fe1dc49359dc2d42d7)))
(u 7 12 0x29dea29d8ac71a6508a13a8a18a835cfb50b1c4d6a262a2b0d34d24285ea415ae3d4d726aa3a2e823d47ad052b4354e19e85cfc85cac508430d7d84a97a86bec86a9c82ac414ed75e9a444cf595a6a5e92d176f50ca590ca9186d06f21946baf42f4b3328b382cfc46deb35ac886ccc899668691637d0434dea285ae4357ea719e6381bc5213542a76b9595fbee9289))))
(br 156
(br 134
(br 80
(u 6 9 0xaf0a5628af53b0c0ba555388ac3cff45828ece9ec7ceed3089cfd4642d5e28caf59afc0c2a79e859c4e164be2ac70a56183bb4d722a59612b8a9dd7ef7)
(u 7 11 0x7ade5610fa7f8b56b9ea890b520915a484bcf4c55c9152268223eb317647cd759a26c2812c2ac8c5b881dee2c517297226b608b1dd4ac55044dd0f8fe069a25b1f5067e5e54914e518d743d5ec525e44d042fd1217f5f15f0f5ce062a9102cf2241584fa18eb32fd121a65fcbd2b22e3e8d353c7d72b1))
(u 7 11 0x659ae81040952d78f866cd4a9898b31ae6386bb3566819e85b62a2cca98fb5c4555229dae31d7f1318efba4a84898d714efb44d021af1f818454a157c4c5462a898aaa04a18fb5d66b922a2be2e17e6bc5df615f4535c8aa7e35e2ea910258acc2c55e524489b57f038f86d15e812cc9f8afa793635e56a989b1451a5e1b57e3342fe06285671f858b30bf8fc0cc787850acc15ea185b1e26f5))
(br 134
(br 138
(u 6 9 0xbf20841cbcbaa102fe1eaf15eff918d72c46b9c44c95431d665f8b56b9065f59057aed8a1ff234cd961dd7e4cc57cbdae9111711250b1d661c4896b889a857ecd)
(u 7 11 0x29ccb0eebf1ea6587ab1d7eb11ea1d4509f566658751f57e15f234bd530919dd7e4bd375993d762c4248c235d827d12d34cc21947d60bd4328c13b8c145a454f3d0bf588d7097578d730d82f51ae8b2a54f330aea96772cd4622453a45760da9154891122a957b14448959dd7e15f1b2769695f2b6b87b25d96f7))
(u 6 8 0x11b062d248b98f3d8abec456929a89abdc3de6b3d127a4c55422cca94558b1320618f3d898c51b43067b710b35d98b498b848d670f0c19ec5c48e1e5444f8baee6af5))))

set_option maxHeartbeats 0 in
private theorem b68 : ClosedState 218 (0x1004002000400001000000000000000000000, 0x2000000000000000000001151fff000000000000000000000000000) :=
(br 103
(br 105
(u 6 10 0x2bc61a6c4652b4793b126ad13b97a3f2b538a714130a331f0872bcc3aca772b3b8af116619dc45a9c8f83883a8241d1641d8653dec37986539745389fbfc816192b41d1f379dd36b9)
(br 135
(br 101
(u 5 7 0x6916aa5097688975a8ff4ed16b908b7bb0c3ba0e3fe060ef474ec3bd0deeaf)
(u 6 8 0x113284d63b89d982c353b441a28cc7cd62a3253448b3b845ad54eb90872bd768d96319b130f2ff0da4ca3a872829294eafad89910ed11ad63a34afa3a57a849b94e4dd5b23ad676b3))
(br 90
(u 6 10 0x2071d13b529fed108730c969379da958e3fe0623c87107bfa2d9ab30c37bb2c25e064a5412a3377bae459825759a8cddee1ff2d28e4668261232af91e06d7)
(br 80
(br 102
(u 4 5 0xc30de1549545ae41be4a619074dd16b3)
(u 6 8 0x839479da3a2cc614548e973517fc0c21c42b0da206f234eec311d9ba1d66c719632c8e1975f378cb4b8d1186cb96929136b2d7c32d8630e622b2695cd466ef7))
(u 7 11 0x31c31ebe9bcec2bf2b81bfc1a2a52e676898c77fc8c6884db448b7f8594c218f5f3aaa2ff468d107166acc669eeb91337bb2c7fc8c4c4688e6a232cc22ccb93ad7c34461b2cb97b8b366cdcdf050a76098e0d14db047ba062559b2d465ae40ccd00ef5995c0cc2336530513b3fe07195c9594748ea625653196bdd9697)))))
(br 123
(br 107
(br 100
(u 5 7 0x51c98ceca3d544bd044c68e9d8a5aac2c2490b2acea0af49994359967f9d8a5455175f)
(u 6 10 0xad12f3892ac3262194379c6b2cb030e8f3118759968566bf072b297a0aac147ada7f594ba0e5fc615287fafe30a5e8225ca51632e5594b86152d466eb5))
(br 101
(br 127
(u 6 9 0x1a2326f669d955115147cfca88d30c3652c551988ad92a8f26e7f9f9ec26e8225f612b6979dcad87c5443d5134d1ea5)
(br 152
(u 6 9 0xbf94782abc51e5b3f030cdb652c60a9bcbc13e5e1866114f6526751378c95790504d61962c93fd7c578a522ca7ae92f22657d1e4a1849fab50761852cec3d86148d1da30f)
(br 157
(u 5 7 0x12b09a30cc2771322c4be984caa5192a88a558d3421e8f52861972611867f4bcfc979732b61f15)
(u 6 11 0xad41c3893f4bcee971424ba9c8a92e7f04795126a536911e21f7926d6d2e4dd4a4de0e504529736326c3fb0e7f1d1438783f9ee7e254ab528a1c3e2b13))))
(u 7 10 0x6b1436903d378c92a89b349dc61cc497a7e186d39bc74899fe193315d8ac9dd2f1070f2b27f8818778fd64df050695393b47ceec914e1ecc23aa8586d11375aa0a47d0714e83dec9dd0e1e2ac5aa046f2bea1a7ca720e53a5d864acb4c1c3fed225a5cc19313fed28f23a24e629da9da6b9)))
(br 83
(u 7 11 0x1231ea28e91a5cc96b8b98ab042459620e41d172d2a31b3046489146abd770f20e8992d142b3129968c99db458648d290fe1551f472168ccbdae26f3314799c6483a1f517a8bb4548a92b99d7c9593b8a97620af535e67517f848b24a1162830f60baa159a355ec706d305294561e1733b3d63e244b90af94c7443cafa8a2b3112f99bd60ed3)
(br 107
(u 7 10 0x19a91951a5ad449456d26bec92671916a818af097969932f6391f46451e96b51654568ec93fc2c21694cb44b9165055eab115af93385b259a4cc96a5c57a3ec981892c5455925345930b63a4c5599215966aacc908ca0d8e41cc966cccc231c08f25b1cca972ad3223e971fec90654b9561d48541b1da2584591c45288626e3628c9b3cc0c4789741b1d6ab1)
(br 99
(u 7 12 0x1fe165dab44ddea3068614a8f0e643a0d62187075d861c1e16d11ea506861323fc87295a3475885a9867f082309424949938a4e2a21e9bd443cd0c5aa95762621de772f16a6887f61cfe16b319a57a2a19b2f4fc7a8f5b184696aa59da2729276899ff1549821a445aa957611eb513b8c83994ad114ab5bf92c3d4cdb1a267f9254cd5e41cb30cd329eca5ca87934cafbf984244c2688794c9dd62cb)
(u 7 10 0x5dae4b308195e8e4bb2c55d37658478eeb932d760b18cecd49b2d2e24c1868e51ceeb119643837d05253baed5f0f015f47659fe2a1578a9032be8ecb5891f0ae19d1f47136172d347cdc4dd1e4d90f51ca8cdd66875dbfc81857ac59a618b105c96a9b479331966f1968b4b820e66b91726f57a4da6196455430ef515ca7c7f8d37a8b35a5728f0d356941495661849922d960d3999845591a8b5cabd7707))))))

set_option maxHeartbeats 0 in
private theorem b69 : ClosedState 218 (0x1004002000600000000000000000000000000, 0x2000000000000000000001151fff000001000000000000000000000) :=
(br 92
(br 83
(u 7 11 0x2563d60f2f0521ea9dcad07bdb3c62eae50e770f0691f582107b8ab65f05546a5cc1489072770f091acc7cda770a12bc43caf488db31ab91d4c69220f334f5ea22a22b7b5659f2f0615f92b97bdc12e86adc3e76282f522ac78ae8c44bbe915accee3e81)
(br 123
(u 7 11 0x50d7b4d93183cbc8a8cb5dcfc0da9b65bfc8386d077459e536cf13fa0a665aa6247c40cbbcbaa3377f88b2d49b8c6768f12a204ff284a54786151840dec5da06914d8951f49998430ad526bf1333c9254892522cc39b8ff1373ba08129e46d1fe9dc942ee6ec309bafaab331893147422e6effb49310cb9fc74ff1259b89ba0cec9697)
(br 103
(u 7 10 0x2fc494c39f8c38f88bab9dc978811de7e4bd0fa189da076755c66cfe56870f210d6a0a47745cdc4ce1612a49abe5624c61a55761bcc34d850dec4d9427745c1c8f82591e5f986660e24ab346d9281dd36c114a6d618ca88323ef611f7b1de7f2b0d6106a11489348cff3bcdd1697)
(u 7 10 0x10715e12f1f7f9331bc25e3e0ef678a9f4b55f84bbfd0b23b291ff1583a4c4d841cc33313183c955e0c3250933c9227d5f95f4ac7f93b3fcc3251fe8b4bac447d5e4bd5712f1f09b4b8ad47cddfe4944ccc221cfa9517b244fa21c974de665aa04438de929dd7e1369332c1f52a2d502bf12640d0209e8f9b53630d568f24a3e88f4591f61a5c2066692abe0ebb))))
(br 100
(u 5 6 0x12eacb3531162ff1ee5789e96291988bb3ddfecb)
(br 88
(u 7 11 0x1a49b4743e916ff3342beb214e879ee0ca3f2b58ea59d834d2452ce48394b298e82cd2450ce5199893910745692456b27922a1e6ba8b1531de929cc94349159c8a58cad5fecb2fa4993faca460f32511b4f8916387d40ad4204b2076aca04d2a75289118434c941b54aa798836a9c292793e9424e549091639021d2cad63a0f24e4c3252b292a667d0f29c87d8cad5febf)
(u 6 9 0xcb1e47fad44f4c36787faec4dd1661b3d362caa8c654e2924accc31e92a09f40b33d4a63a7fad4508d298894d263a2f3197aa9d7ec1))))

set_option maxHeartbeats 0 in
private theorem b70 : ClosedState 218 (0x1004002000400000000000000000000000000, 0x2000000000000000000001151fff200001000000000000000000000) :=
(br 140
(br 99
(u 7 10 0xa51ae8aad426685538b567833d5f3b4c430263a0bfe2aa12a29e9ae33dfe1665dbfcf224c41d334f54aa72ed0ad10a58a8d7455263459e3fc68cc4f527a5449dcf515bea9a174279a24db2a954ec11962d4d14cd4a214af9889787fa3ccdea07d2967699cdc4ce772f03ca3ce2131bfd448d97c5a97f999a33b3fd1dae3447a8fb4115b9d9fc2d5a21f4f5a09c5feb1)
(br 96
(br 107
(u 6 9 0x33ca0aaa136ca27747a891f9ea9c989ea16b632f33b3eac42e59e2827d58c0c1f4c609ba4ac4a0ae4f230cb2ccd4b15)
(u 7 11 0x1955fabc678992d4d121e4dc4f6f3678da9d7ea5151be88ad248fd46ca29aa4cf4bed450247d0f48c87df682b919e979078a8bca9cd130e1f311658f85fc7c5de3ecf8189d93bbca9c53b0cb2aa258d061ef50b314f515d8bf678b285f936a2bb0b98f97ecf2c6064c453afcb583e85996d1abba0ae62aff))
(br 93
(u 7 10 0x3c91f5cbd53b0bf9d8a3a1ca3a5e3e12ebaaa2d19bbfc5296a4c41f682ff5893123f3b053ceed6277510daaf0e363a0bfd731516a2d47f9eb4158856531a8bfda23449891b28f519ddac7f9379dd0451d4d2a3417fa625ce768d1a2546d63fd3ba09c5730f)
(u 6 9 0x22a07945ae59e0da6323c3e9e56341277330b126f596b852562d74de76196b12564acd79db3dfe13729d96ff0cb588bf32e2a18652a8452b442833d2aab2b967cee1eb5))))
(br 133
(br 100
(br 107
(u 7 11 0xcb23f032ba92a66cd22a8388f2fc552b64ed31bf9fe8e276392765597b1c655864c457e7b3bae94929e66c127229430a6429d4b5f1074b14e652926594ead27aaca767dae94740c49962cd92830515bfcec83cc666af)
(u 6 12 0x2ecc1163a392ecd04fe8e4952ebf66c7c15eacac6bf66c1c29cb52bd962bc2bebf3b44d7e29c51afd86f7083b0d1368856e772f27689cfd660b29ee9fa4c7bafa94594af48cc499a4acd44d7ec7))
(br 130
(u 7 13 0x19b3b01d9ccc41aea49324b19a7b9d939988e4474d77b85f9aef79ca0418ed73367641e3a09942b1ccd98a4c30cd77b82ce8ed763b4428f3114f51126546d20d7a3cc6f24d126b14c84ed4eb19c835e768ee3c4fe3b6b94b04818bb35ccf0ee1d502bf26692abd9a1315dc1c5ab3c94b04309221dc815397a24b3b95a5deeb9)
(u 7 11 0x41c2be7f23c58abe8e97b5c2d6268e91d44d8e475a219e9fb34678b55289fa671d4bbdd7224a24e26c72273f286494d11034bae4c1b9cbc2bd1d35d8e66c1e96bf0b56b8aca945fc4c24d333117e5ab5dee2953144c3c96ad7638d716b2909649a659a103528954bb5c44d6a5389fa8f3b44cbcb1258cc532bf608bca644893b52ca42d5ee2fc2950aa11aeb563d65a32d)))
(br 161
(br 123
(u 7 10 0x11f5dae4529821970f414c95792f14746c3d773110f5d82ae8fa361ebb5c90f3243fad59632c92aec15eb1659fc9f93e9b5fc4c0eeaf3f9364544555e7f648af28e67a6c5291a50536c10c3b98aa2bcfec95f86798313192c30c95aa95a216b6b1155ad6419e473256a51cc95792523e87dcd768d2b25aa6e25cc182a6d733b)
(br 99
(br 70
(u 4 5 0xbf1329ca52d122a98859aee26c9)
(u 6 11 0xa18aacc8aafc15a77185565a8988b2932957e0c29313d66c8ca550ac42772997a0e89b442ccbf16763668774f6629db241473b99f491eb292523c8793b99f59589133d5a271))
(br 93
(u 7 9 0x5052323a4dc4dd7f1f1565057f077ac0c2fd92132bf608b938810e995fb041be0a5aae42557ec94db34346b2304d19c931164c128e37b45324c453ced920f54cb4498b24988a3cf4a0c56265ce76b946868d641e5a2992aaa6ae24ecf5a0913b4822d2e3d2d42091e79acae4e30f)
(u 7 10 0x162bf1963d446c3d72cf19e8e80aacf5ccec33d727109dafccb589927f87ad40ff0f5391309381a6c58887cee2a7f5f90303fcecd63d8b945c3d9ec10b108b5088b4bae59e2fcb11422e52e2849757b3d3626633d154cafc4a415f5992c557ec916665ac4fecd))))
(br 168
(br 63
(br 104
(u 6 9 0x26f5d7bad47a843e7e9dd6c6b9ff37ac9e44150fad82854b3b3d66e23ac123ab51c8b530483b1cd3291861ff0f5d88e9e42c60a5fa158e2628e9358299)
(br 96
(u 5 7 0x2bb654745d88ead6927914b6b9338e891b5c124693eafe772903b9f57e99)
(u 6 9 0xa723ab5143592829296a31cb5508999f465a2c8ead6927914217f63cccb534850d040c23edfd8f331aeb53cca42ad962ecc75f87d16a6d35ce20fa42b2d421264f4cf91b355a99)))
(br 70
(u 7 10 0x1fe2ee6299069529eb292520ff98aed66294ff4c57ec119e2fdee282f705567856dff414ddef3b5a89dafc95a62346769309b1ea62132554fe76cf609412830f21e91923b2a9b312b63dc2b77594ae30fb9cecb2a9a304b9c0d3240847dee87d6cc124b03a0bfd76b9)
(u 7 11 0xa55f9761e56af70137a9afcf2bb8185f8f2cf7b86ba659ab125a91aca8e8d733cbb2665ad24f24dd5b3351d26f3b94867b445ab5c26265a487d3454e0bb1ccc66ebf4cb0406d3cafc122475d8cb2842d11caf7bad68215781bfc5da0707918cf40c5f8a167b344eeca98bde6eb9)))
(br 70
(br 96
(u 5 7 0x8da2a9302e6766b2262d4d19da4d7ef71a25bd39277652773d0429cc5572cf)
(u 6 9 0xff9cad44f67214eff4cb1c0af5fa627fc558e30c22a7b9da36bf0b59eb2deec908b6788aafccf7b84f676cf40c456269dbdd6ab9))
(br 123
(u 5 7 0x28c1e56ad10755f867c155e11caf5aae467858c15ae1730528e8ecdc7fd049b8ffa0ced7ec1)
(u 6 9 0x1e5aeb10a3b5d62af0b2c7cb15f9652c59e04928f3b6bac606244b917e6bc8c6bb262ac10d7648649731f4981f5924cb5d6217e99132b11420ea6f2ca8b82ae59ecd)))))))

set_option maxHeartbeats 0 in
private theorem b71 : ClosedState 218 (0x1000004002000401000000000000000000000000, 0x2000000000000000001001151fff000000000000000000000000000) :=
(br 135
(br 83
(br 122
(u 7 12 0x9db4c3e95f191192d31d99a3e57cb4a0aa9ad85dd1c8cccd1fbc9842ee8e4151d0c34a8a09754719998b3a8e3e8902e84b67233755188ca157e34ca982d4420b5b9d8bcafcb5c169e2a50e34cbcafd02c51476298f325a73d0a389c5c933792a58b13)
(u 7 11 0xd1129ab8b327b4d8fae425ea6abf0253c5dabeae2b74796cc42bf024dc871ef4f176afab96b56e3f1d0adabf023ee5aff18617e7f9a88332422586a15487baf2bf62c4c57c5fd4662aa8a3cc6c22daa92dac58984fbdc59d1e3e061d0f6ba8cc45fc56861a6b91865dacc648a9de50ebfa789f15262b1cbb34eb73b))
(br 95
(br 137
(u 5 7 0x3dc7ba8e7f068ced1f7b91f1533e9fe8f352d6a78a521da231df6c5)
(u 7 11 0x5ac556676750c55e76fb18a1dc875d9ef4f1ea0d12dd0c5ac7e7610e57c74f51eb4f1a24568624e3e3de9f3bb6a0c264b68d81b50e992327d5d93b7d8b113b8f8c5b5a647bc5ca3bef22294949f447e3262a643168e94beeda950abc771618a5dcb6f514a498b71d4391d3342644162bd69e1a6bb7fcdc1844116d262146d5d8cf0f64b8eebb24caa3dc3b93e4ee6b79468a3146951dda6b9))
(u 7 11 0x7ab1cc590ecf30c1869f5c8cf31467ae50634c2e6823d43dd5246ae5a2bb3bc7c4d4a95c85d9fcb6aa4bc8f7448cf94cd5a21a2cf0f5a78834c8559ac8368b1d8b130f56289bbd5766185caed2e3149d9eab90774992ea167844d9ea108b52b158efb11f4493753c2e4ee8b90e9f04ad3d0e8babc1051d3f8ff4689b97c9507d2a91ab98ca5d7627713252932c48e8937a89357b158eb3)))
(br 123
(br 95
(br 157
(u 6 10 0x13f1f15f6495599895204409276b3fcc9a09f44ce962e60a58cb59fe5b32682992262e6aa3fe82d12560a3b38bec6164692269a29f5f8587f42d92a7)
(u 7 11 0x2ac524af8b87fd44cd8faec9983bd24af2862f4b08fb5ea2544a8b5d314691d132d762c6c6295740e9e988546068d7fcac7fa6223f5723f332ae47e662fb182443b67173512aeb9a560669e5fa69554144a973412d895d5d1f19a954c66e9b28226e8626e5f2858a5251f9ac4c8b98e45c63a86e62842fa0489b1e9229ed7476070b))
(u 6 10 0x63aac29e3b0511f29e8fa9e3ad3129185860a51be6ec3558bb1fec38283728c4da542254e14e5d245368108fa9d2247d467769ae48998e47d86d1112226a2628a78584aaa444cd457c2d92d7))
(br 138
(br 107
(u 7 10 0x419fca71062d6b6a48a353a2499a2e29c85a2592234526a253e767f5ad2c448b95a8b95fd045f98a2d43f94e9732853a5c6556d34922b544cb42ce7d4c452db5060812ca94a3a9a28e6a7da4844e0440b1331294165064b9f54e0818590f332d440840a24933ea8d7319045ccd260ef475c499d36921638da1747968972265fb1c2af317f87f1dc93a7a8e76fb)
(br 95
(u 7 11 0x93227350a797a3e8ba94cda767d8971ae96ff1061ff17a487dd1e26b31fe0cda7db5064ec8ba66ffa487dd1e261fe89a4c3fc52cecb28519259c4ae5e8fcecb2af5389aafb4b3ec3fc9ac7ef6a3c642d94f47ef3415ca04898cdbd99f5ed220b664d9c7dd1c7fc5d4616c47cff8c98aa319a899feae7727e5293f2966229dfe1436155e26c7)
(u 6 9 0x2263fb1c89b3c2272d7fa9c57867a6e6231e26c507dbfcfe1f6ff5188b9fd8630c97bfc30caf32cc4225863edfe690fe469f58eb3051a77195385794f4f8b8a72ec4bb4dfe19b3327a89ad59eb9)))
(br 141
(br 107
(u 7 12 0x152cd544232973ee5e29e7f0a6d3e9296c667a5463ea711225a7dd1c4151252889a3d45363ed520caa513b4d9f632b111a548bf9a897db54f8c82feda4d29cb6a5536cf0bf56e8e5cd5b97859d1d198f857ad51914f05a7863a5c2faa27f19e8b9bc2c4bc54af34f4188115e4c94f478283c9dd2d14aa3bd5f62bc3d906a50d24ca8d7ec5)
(br 99
(u 6 8 0x1a6bf26e4dd7f0b18668b3c8b861cb54929e59d0bafbd66e2bcd1276bf3d65ea723a488499a5ea2829fa2f3551d5e0f57d88d9bd745f9f66d2fac4cb54ac5)
(br 103
(u 6 8 0x1a6b923ebba5c4b54a4cefa9a9778fa9c9d877a78fb89d1c5f9133f85f22c5189b294fea1b4a6644d6b37)
(u 7 11 0x1560b3d6d463fe34b3ccd8615597bd5a6a70a7d257657898a9f492632d53c5c1dd875397b46415e3b27d4f33b381fd8af5a38b9869cf50ba4c74a4a5b3115e96885da6934f8b81ddeb4723ac4a32a891d3d58b3d09f7accc439313d53621c81de55fa7c2e6e53c555519aa9af519b1332253919a394db3cee3ebf))))
(u 7 12 0x33ca723e4d91f53bd4989eac50a5989173ed9a7a9febf176044ae53647d66bb7f92b1feb3638830ee2e450bd5071f67843c7c5444aa863ef525e157a8acf192d7418fc74958b3ca65f3b2660b94dea2bb2a250a6e3eff5f8bf41442d479d855e925cd3e6642e6f19105628adbfd4f67a172b15b5b67e5b66f2927a464bab22bfa8c7daf03)))))

set_option maxHeartbeats 0 in
private theorem b72 : ClosedState 218 (0x10004002000401000000000000000000000000, 0x2000000000000001001001151fff000000000000000000000000000) :=
(br 135
(br 137
(u 5 7 0xd12cca716668db4a6a7a5062a2ed41969574b6d2c52c6b495353e5a2bcb5cee9735)
(br 157
(br 83
(u 5 6 0x30ca51622ec54318c38c98a69dd4549056189f21def51)
(u 6 11 0x67b442c7751ef515c95168c7c2ed8a116c32a2bdaed730719e63bec57889618c363accb595e52812c5b4998c2d9fc1050e2ddb50619b2d5d52a2a2a53366e34d72bf))
(br 167
(u 5 10 0x7dafc61927651760f79aa468524d7f570b9a8c7c66cb4459562e4bf2cd76af)
(u 6 10 0x1a6bf23e999f6c7881da5510fbb4aa38f5282eea31f4cc2ee3f3f2d337b5c7466866d6c5fac63ecbe438cf61dcd425ac8728483ddc6997f63ab9072cca5afd5f31))))
(br 123
(br 95
(u 7 11 0x2075d4542f93542dae5ad0b8e8932be63671334554b988d342e3a2174b89a844c8ee26a9b34d3e14ad32970b27e99a6d2acd0ee26d3e4dc85db5ae334498eeb9a790b63c55666a52925cdae3a1339ba4c9bcd54798d444cc469a62ceb54d4c985d2eea8a89ba4d6b51c528a7b5b4c52d26255930bae8b931e5b11f538d35cd8d0b4dea33b)
(u 6 9 0x1519a95d52b0cb5414a7853cdd4aa3885cdca3c157616b3709b99c159e14f8f14fc7a94136879f99f6b69ae440e6e27735a590b0689b48d49a8f518292b2973514b57c2d92d7))
(br 129
(u 7 11 0x9b4cafc979678f89ed060e27f5d4cf1e266bf1335757f8f52862c7c8fa7f07b5c7420d9e12ebb31c2e646cf8381065ca5d2664cbc316ba2ed2e35c1c246935c95d52cdd7f3b1359f8b58f8ada6e6e232a50a0d5e3e9fdae3a4cd2b2831f20a26eb648e573f082dcc5ac8cb3a0a9795d1c30a893444fa6eb62669317ec595a1737b693d0935f99f6704be5d6f67d1cb3a9682cfc1a2935fcde76d7)
(u 7 11 0x26ebf30c2554f8bb3459913226b397898a26c52e59e0af5cd3d318b92f3360e4fc4fe462aea331cef3b0e2628cd448a53b863916b527e97a5cd32d246648c713e4ed8e52d17338c851cfc51ccdf69316aa0897a26719685b1ec9b918b3ac54b106b6cbe32af6b88528483a4cb6a9289acc3e99abd92229eb1c5d464bd17ab9dc528a59896d13b3ed25ae89b1d7f15))))

set_option maxHeartbeats 0 in
private theorem b73 : ClosedState 218 (0x4002000401000000000000000000000000, 0x2000000000000001011001151fff000000000000000000000000000) :=
(br 140
(br 138
(br 107
(br 153
(u 6 10 0xa0935a794f51e628304c48bb2d3d068fa9c59682b9045d1e6212f3192f52d3d4752e6b6d2768f86bedb67a3845d969f49)
(u 7 10 0x4ae9e58d6b030b2d2452db68e14f7b282b52cea3a7c6c2968e46e9ec7097d35355a9355449a92420e5e8ba79234adf625e53f027d24697ae531a0d5c5191b136d62e4f21176d5356552d2c8da9614f9ec6ef646d0316c8d95e7fab84d92e7d2e4a55a85f89b812623e98cb6a958e234329728116d2aa625ca2458a8223f49409f5473b))
(br 127
(u 6 8 0x13b47d67166b114f4b055e82bb30d721e4bb59cbc9d8fba48bda8e81282775c8a3326bcc3ca5b1d4ebf)
(u 7 10 0x12f31acc97828902219a935a4aa24bc979e430f0243cc3becf682b912f5992f2fc9797e29f02550f220c40a9d7e7d578a8b144191fa487d18e409654ebf52843c1c6190729d770f0a5438f297b3c504ee0fb8d0f502bf5ccec55e56146506aebf14ac79789b0bb9dd5cc710e58854efaa0a057f3383829d7ea50bb598a75fabca094110ae61f31)))
(br 135
(br 168
(u 7 10 0x13717d40cec998ff9bd9c628a71e44dd6653a1d774b1310bb40c771e0b959aec52972c50815da9efb3d0a5418f5598af294cf34d4eb1030a1d4e4ed722623ebfc5050af5bc8832e49d84ec42a53fecaa6cdc8217f9da0c45dea7fcdc25d9e276555dae4b6bf)
(u 7 10 0x26297ab6cf1ea978f558e6a12fb2aecc598d1c8e8f59a94b98ccc4cd722bc594816254e85988284ba4a8f45295453a163b3d131131abb3eb62c7358f87adf42fca744c749dcc42bcb99da3b359986896c3ea3a98abc2848553b0c26681c791d4eefa4cd4f9aae67b7515e6185fabc9eb0e62146bf0c0d96772f1659dcf54a28ebf2d225ec54cec37d18a97cd5eb2d))
(br 129
(br 168
(br 107
(u 5 9 0x11d9ea0b1f099da69e16b8ecf5058fa4c419728297e20d46cf1024cb14418833e932b1)
(u 6 8 0x14b3b266f55fcdc5c9337a93d10e2fd2f338ec7c52c55e7b7d506762af3b8ec1c8f89baed365988e86b3ed3c2ee6f410bb9bb457eff))
(u 6 10 0x10b23e47d6b1af795a94d4f5a22ca4498b354f69f57043c763e1733b8389b5b4654adaf3327aa3885afe6e4d48ecf6ae1a2c5a590713d6793d62b5e676909eb5d4a4ecb12fc5897f7d4d5eb2d))
(u 7 12 0x1ff310ff628ff1033b5fa947fa769a9492673597bd44ecb689dcf52fc993dbbb5d4a5546bab7497a937988f51337aafc5c8bf98cbc4f5724be62cf11251c45d3d8a1174f6794f1eb4708157857a2d0b2f53b5ed2077316464cd2ba3b5c7a8b96789da94a0ae499bd57e2052351c21442a56bcdc2e6767aace0b9b5d067a1474ddaf6d14e9ba66f582c7ea31b))))
(br 152
(br 138
(br 100
(u 6 11 0x14b7f93b87a9c2bd76142c32bc8d63acc40820ca73fd7c770833f94eaf3289b0967da9ce21369aa8d12d708d1751213207a8153abcca44cb6b1c469dd42bf)
(br 92
(u 6 9 0x691358785fccc9da8ebe8a3a7789a8c3c7a48a340811eb34aa0eed33e89143cbe89455ef33d428878f4bca451b41)
(u 7 10 0x7dceee28d17d1af6b3fe768bcb435ed61265d7fa6b4118a3ec46c3d6620c4b67aa728296c4d7e44cc5097969f62268d87acc4b54e3ecabd0626bfc4a64508d72caa46991318eb335e5a1fe33cc750846a25af731af4f28266c1df6284b2a9646a827d0824b6ea65165a0941489411fe6325abb44ee289171509476265a2af35a09657f49)))
(br 135
(br 168
(u 6 8 0x11d34d2cbb12379179a585f4dca75da642bc53b0c7a17d53c14a18eaa4264a68f7c48f51a62542b9)
(u 7 12 0x2e47bb24234c520a17f353151b794c850b145da268d5c897334598d353aed93751320f5522a49a26a991663dd4ea9b2933054d0543ada8ecf142f74482ee2e91d0c64b4c5f99e2e435345760f45da96551128553cd67a46cab6041ea995fd2c3d5123d532bb0a0d6d332163a10ec72ec7aa962da49eb264b99a122c5187435d8c5bc9892340f42dda443de576c54c85f9a6bb6495b0a782ccc82d1d532d))
(br 123
(u 7 10 0x2e42e4c331d43372fa7f857da6570511d549174acff5cb4c9d8aba86d220a236ba23505a8de41eaca335421855f694c82ecbaa1532c52faa0ac4a88a1b4a26923fca89419e90544a6c829430b091a88919e9128d5cafc8d9750a144da458d757ec9)
(br 141
(u 7 12 0x55d330f4a11aec911a504c52fa46de5525e57226741156919a65fb169217d85ac53d64d7429ea0c8ca0cd65e4bc2558e6bb16b6177370bb4498b67998d7044d266f2f1af4b18a44afe1628450ae4a5a64a09575c94b4ca155d9eda462a6e2fccd10b4c9933d8bcb47da4631cd33ee7e4f4b133425a99538991a6922ed72bf8b8a32c4cd091449652469ddf5354c83d5cafe6f51)
(u 5 5 0xc7216a0c1c22c7aa9e0f230a9628a75e499d257f17)))))
(br 160
(br 100
(br 138
(u 5 7 0x16650a344d5ae149408ee655fa444494209b59a24a12a8a950ccacd)
(u 6 9 0x5dccc35eae87a371f3dc8d82fe470f46d76256d77bda426d628d8d77bd746b8bb2c4956684aa6c38a6b0f01352b3d53b4deb2d))
(br 123
(u 5 7 0x9eae43e9224c8ff5e56d5491f2d44ed36bf5cd4444844c0eda1ae792268948895c0d7369)
(u 6 9 0x1ae9686ba46d28912dbcad29923aa91262a3239da3eb905fd45120b94dafd762a59f03042b15ea3fc8fa5af52f29911d61aa46789ea3576b9a8889a4481ae43f93d176899a8bfaed2362bd6d30f)))
(u 0 0 0x0))))

set_option maxHeartbeats 0 in
private theorem b74 : ClosedState 218 (0x4002000500000000000000000000000000, 0x2000000000000000001001151fff001000000000000000000000000) :=
(br 123
(br 156
(u 7 11 0x2ed366bd643161e11b0f08d52afd8e0c34bcb444d9e61c3c9589dca70a1fcd79f8b5d0537a6842ee32d98afd46850c96186293618b311edc44db5caca9e9dc0d7e0a1989031fd4abf63825d1b0f2e281afc628cb53b2576911374bd8630c639868705d3fc6f61cdd422e45c9873718e6192f5da1e1e127592448f18665a0d31131619ec1d5869718e65a9592a9)
(br 150
(br 152
(u 6 10 0xa52a2990c530899a8d642b28525d7e52d8e07262a64c95da448292e51d415e4a3da44b9435943861a861612e30d43599b9130419b6ca4d2c461b1592a9)
(u 7 10 0x3241c483b25234f02a90f514c863a2522324c718a44cbd535910f5d863d6c2a9227f9f8bc9542a50f5967c4c2d4a964ada2d45aaa425d5241ac8ada250725d22d725e5dd07639775f8b52a59e4d4c9152a512214b2f54d3c528974890720ead2f72f54d658631caca6a8595d25d03b6ad4116695a89fced92a96b8a95a435ca55a8a154b3e2729))
(br 90
(u 6 9 0x153a14f4b1055112917f892c0dae2570332d73690bb448915488fa24a96b93b1075d9af1f32d735111310f4fe776d54937206d744e1635ed224d1f0b89a47f52cec9a94a8fb5ea329)
(u 7 9 0x753156d23e35e57592e464867ae4a587a1626f3f1962e4c3192a59dc3edb2918611b3b284b19439bb2e1e14e7724ca132d93311fe26a37a07296195906facca4ff07fb2e4b318293b3fc9db0e3fb0c5c95914b3b61ca413746ca6765093765cc61f51))))
(br 129
(br 90
(u 6 8 0x3249eae435c54ae59f692db2d1fe162acb5e5b190bf96a3a25b1942daf2919e638cf53d724fc8cb3c87a5cc78e93f22c5095221d36797f844c2c9293f41ac4858b98c8a354b3daf39)
(br 84
(br 156
(u 5 7 0xff12d87a5e7fb1c8f8b18c820cdab164b5c2ce1ecf)
(u 6 10 0xc32b2d71126bd0430e7612f9db1dea11e67cedaf2908ea8d05349474b45d99f3b0ff5dcdeb208f41b5c9bbfd621ae8eac413782a1dfe30d8ebb0c382b3e8221ec723acf11a28cb14bb5e5351))
(u 6 10 0x1194bc3c5cafc26e8925d7e910f24de362ac42d51338c58da9522c709ca6479245ea09dd6562d714258bd485a32142f52da3dcee52a52b27a9e4ada8220ef515ad794a458f2d)))
(br 135
(br 90
(u 7 10 0xd0962a92c632c33d173bb6ca4588a99489aca6272d25247c94883aec34b3e333b5c854ca452c663a32c4eccb51e6f197fd442fccb5894e196b95dc0b942a1d663fd2f5b11a36a3b3f5d82150ea514b1d23a8cbfc10a659b51d549479ac4d9f39)
(br 93
(u 7 10 0x18a871518cbfc53b0c46d32f52622a89729d1ab9079324fe2a2974686d2258a91098ce532272997a8996182c4c5a0bd4f21c4a70c564862a64c9a0a72f51971348cb42c5968f95b4ce6261c32edb3f948cf19633f0e8b46c32e8e9495b0ee9f8fcfe722b287262f50d653b0e5a2e461a8cb112261c14968fe8c82ad6e0a4688f5591923b413ca1ea2a9)
(u 6 9 0x31429d1a4ecf562a142c5397a8c518a58bd453b0c154712354ea54288d15b8994ac548cb43d546828c3949514b5624eca8a72f54b58a2a33b09bd651361cb59ea9)))
(u 6 8 0x26685cc46ba821a4b198d44276d78cad4618c56b84bd4ab4b5e3227b170c7d66762fe173798cb489889a9451a26c318a85b5e5a0a799cbc1ddaf479d829d42851929113f51a2697aa5eb39))))

set_option maxHeartbeats 0 in
private theorem b75 : ClosedState 218 (0x104002000400000000000000000000000000, 0x2000000000000000001001151fff101000000000000000000000000) :=
(br 138
(br 92
(br 105
(u 6 10 0x10f21f4f21e2fd0f21effb3a1c5fa3e28dfe972765f8103592c4bfc3cee1e14658cec2c5772836740d3e3ea712f7f951504a8a82872c69e4ce6307)
(u 7 12 0x2b3412b24ee53510a3a090f0cf87d04a7ccd5e12f5906bcd6b3415ac0c9d847eb34f9e816b598fced394080de793bd3c3cbfc9788fd44492a50e21f4f3fcf2712ae52ed626687abece25effb1a06825449caa26d0fba883d1163e91682795882c60e87a14a796d2c4bf838abcedfe1548b162af879b662bb))
(br 88
(u 7 11 0x1592b23eafcacb2c5acbf5a896c3df62d4999f62fd6a790a7699330e253d3d8e61b896b010df6b34fa8a9421ed315233d3353cc2c75294f21e83ccd5f311962bcb581879295a61665f1c44be0e3ecb5a3b2d762fcaca62871f422c45a9e9e7da958eff0833e81d2da1e6b2751910f37141ced6a06d54aa3290c2548af42a3c65a9e32e667da958ed7)
(br 80
(u 7 11 0x5fa945fbfc67b0c6184499ec31163cbfd6a3fcc357c0c5fa3e87853c7d0f5790f41e6225c87a9cacc1d8621c9716b077fb4c4397e2fc87308b88d6438a75f9841af0217e4db8ad6760bf30aa22b51bc0d3cacd04438615fcc55e1ac43d2f3590eb33ed862766114e8529e4edf62d7024d2a2988439465fcef2e24656e5e61217026317e3f94e3ecc25aa95fec7)
(u 7 12 0x6b98cd2b50d3349842fd2f3085ae046b95e61acd044bf023fcc79ccc44beb225f597f9ae4bcd7388d72945292d18435c752b67671aca1c5395940a8ea221c3c89abfcd7439c4184599c5fe6195408738acccb7f9866b9068220ebb0e2c70715d87163d644390f698c31868763cbc4185153a8e62a9))))
(br 150
(br 105
(u 7 9 0x61c2cc514aa70a7618a75f9145f9316298427331529172a2fb7fac417ea519ec33fd420bfbba9467bfd62b5142988ff41e964dc7aa9c50a629514e7a861cdd8a87ac8ac9ff0733c41cc256d073883d4c37d565036197898b143fcaf98b2d62a9)
(u 7 11 0x153310f530e6e97a847a82d4f6a54c5aeb10e633d2e3d53958830c8a4ca9c546de9cac50a3d52f0fb67d6552139988f53cac43fe5e2cca7acaa5762c417e4d508cb2fd62a5054ab2a167b0c284acac59eff5ac3c52c81146a5d455231c579e430aa4528acb3d867fad54207fd3eb27aa647accc20f3b6bad56303))
(br 156
(br 135
(u 7 12 0x29502d302cd333123e2ceb7413082fc9a5534c8d40aec2947aa7ac75398aa10cb2e57608ea56385ca3b4d089b5cc42d882a569ac42cc59d45720ea448cf0bba7cf4498d289b893d10f7b29b47a8ae502224474ff9ea9c9a9377f92f9db3d42294ff14e5f8a565c7562b5061cdd8a2ed72151a6bd54e2852a0af63b1499a8e0f34da8aee9631498d1c7dcce5e47465a9562a9)
(u 7 10 0x1425896a14ea967cbc539679d8a97ac7c14aa73165e35d62162d75a856d672f14d7acdc98962d754b1c4094235cff5891f11d8fb3c678b18fbfc58b5d5233c35d1235d9219f3d19e89113415ca048f99ea11fe65851d073b6bac56b03))
(br 90
(u 7 11 0x59c8b449339eae50233d43030b98f93712358b5d8e2b28728c24e3e204a510f1d3fd4e25ca967a8432d4a7f8294e2cb8eac49494e6782eeb287388aca1ca30939b88e55a7c9ba965191f9eaccc24dd4b28c8fa9e8ba673d08799dec9ba674740ae61f51)
(u 7 10 0x47ca387a8847aab66ec72d67f867a1eb232d6219f590791068762d2c2e8da29d0ab1639334dc4687a93cf22cc36ae4a7aca1c3c85c94f670c3592aa8c3c996b15dc3c9d92b4dc20e769ba669e2c4bb33c6ba3a991be821022ed649bc149586bd366ea3618f52ea5894fa5b5e6703)))))

set_option maxHeartbeats 0 in
private theorem b76 : ClosedState 218 (0x4002000410000000000000000000000000, 0x2000000000000000001101151fff101000000000000000000000000) :=
(br 156
(br 138
(br 80
(u 6 8 0x2fcaf1fe2e4eed30d2528a57d846a957ec7040d7e7757846afd8e9111aac959348cb48865a4682196f718f5998aa47d832b1d6625e8929219455929fd7ecd)
(br 92
(u 6 10 0x14f6b8cd5fd7c62c3c14ed33a863314dab1026d5e8166981565233108d093669546d40834d126109b45943315353ba444985b0a32a9de3e5f5358183796a4157a070217e1e46d5d8cd69a049b41)
(br 68
(u 6 9 0x669b4b503f9dcc75f95b53cfb10653d7dae910da5a99a3356226a2d616d718ebf1865db152371092a26410c255ac99a31523411ae5d98e2ec2fe16c748858acd9b31)
(u 7 10 0xb50afa3452052d7bc8afafe929122e5a869dc692b11221535924482bcd041de920992c58eb30a963b5c42ceebf9d8810cdafb5c204da4ed22bf57cc41a4992b3414085494b495886babc35d465e54957bdc0dc6b899419daed2228cbb1a67baa41867751861a2e371873b5781dee30f5da4662c5))))
(br 123
(u 7 11 0x1722867f07f50c2d7ecd26a2be1614abb0afcc4fa32abd9650c50a34b48c39f91798c2d7e15956d2e6067e226630b1124bb4d7214ebb0619b52a458528b43d1b4eea307b08b1e9175d9b6621b54aaf62a444a8244ef614aca114a656582454e61cc4619ec5884198a958aa9)
(u 7 11 0x1fe8fbd4c50b16b84de630b5f854c7c8f952af698244a953ccc5f92f6bc2d8f1b18e3fcd75487f902b32e458b5d6a3fcc715220ac50fab157b5c25cee3691f5d90b63afd23030898fa52225334a466c7c6696122448cc577433f84d57691112b546857ae4cb04aa947aa2522a76985792ecb26258a528facc2ccca1d5eaa75480eea514aa75d8989b43ba955e910b357aa58b0f)))
(br 152
(br 102
(u 7 12 0x41c2ee660c748afc96b5e171b1a6588599fcb4cd4d35dc3c599ae2057e1246baa49113f83d240e2c75990b6b97f2d3b84597ec708bb1a5a9fb5d261122da5f103253fafc4492d4fcfec7508930569bce22b502176810cda459824ce3696baa55f1518e618d35c8a90549bd26ab09985952af6b848a867f22a9684092702286d20eea148c2d7ef7)
(br 138
(br 84
(br 123
(u 5 7 0xc3176276a761b141dd862b52b53b5c5a4da614ad41cfe284714898515e61c1c61ab61ecb)
(u 6 9 0xff1073896644c8762abc44c8757a9c57857c3d4ed30a17d830caf3290443a840ef134388724d4a579c56620c8f15e652b49695e499c5aec7))
(u 7 11 0x9332c878c5a0824ac52f6988d224ad63e0432d4a31d321ae23d7e2e5a62e576af408b90a77baecc714e1168718abce3691ae5f94b32c368ca330ee3283bb2f0a8b17230d8a81578930479b58a5cabc3dcb9579968b0876597243d071416055e40bdd8a234c52057e775d89a858a2616d70af3288d50afd8e91))
(u 7 11 0xa5afe6f0b0bf15e1dd4ec55dc3c12b3d6587310f53aed8ad31a631e964b840b1576f706bc2d8e141b3a97331666598610f6d57ca61e186c52568db5c5693395887b0c3dabca594b2dee082ab3475dc3c0a74accd5b62b4c2ca4d186578adb29d453ac59613bb2934b11d5ae0751e95a7b2945f6ba5f6826d62bde5aa9)))
(br 160
(br 138
(br 102
(u 6 8 0x31c579369a8408ef1f69ae43f976284711433509338aa58eb324a41903163a49fe6a25e8ba0536bf0e20826516671179328b30ee9738d7d520ad3f926710551fa266ad7)
(br 72
(br 98
(u 5 7 0xdacb1aea307a468daaf0771e83a0b4ca1dc7b4681df2ea1abcdabb)
(u 6 9 0xcb35c6b8c75f8174e2d7549375f0388ababd1abb5c89b176776583baecc75fd0c0cad7ac844b5c5dae69e14ebb0d6c71965fbde2735))
(u 7 12 0x8930a3431cc2ad0c76195ea10da548a93c85f9963150eff06d2cabcd73086395e6115e7922657409e5f857f9aea9388579a634d8e610af4c95a7913559ad42be2632c4cabc8726dfe18a81618816baa48208143aecc717e34d0e4dbfc508c730b0c5f871315525684598542af2ad6422c56a05a60814698abb0ee53d3b40b4cf20e21c66a62aec28dfe9d8772be9ed3368459c44684369a056ab9)))
(br 150
(u 7 11 0x18b59143315762ee06f51666b859906da1ef3534eb2b50f73886b9c4f23148206d698ff6596641b687bbfc7bb5c2071f5998a550f7309623dd8a41acaa40716597e41d8abb8788fafe06107619fec525e1124ba0ea79ebd5a635c44d6c152776597e6bcfc4ed860713aaa5af077ba44879a62867f26d7e2a5ae1131f2ec54ac566cd)
(br 102
(u 6 9 0xb6ca434eae9fc7c94857d5c5dcfe3f0f13f2ce3f1b27ef70d38f943172d35d8b346d0f5893f7bd74878578af9a9a70f5d8d72fdef69)
(u 5 8 0x97959619ff0f1862b2c3658976bbdc2bc41deeb99d8f77f9ae40c658d35cbded2b5))))
(br 72
(br 138
(u 6 9 0x18a30cbf17ec750e4414f6b97f4b8583bb2c38912d718ebf9a8d70eebb62dc42249b458cd18a5caecee1ae7110b5fa858f81)
(u 7 10 0x3160eb0b0c658d781abab510b5f8d72164dafe0687b342d45fa0ec31866593320ea77ab4c565961873b44d8b0f13542dae2557ef7c08d350ca19434bda487d6c628d34a8bb3b98f07b886bcfca4a87071076199613d83a9dead30256db3b6598b0f1424a8723f8954d483c2dae1c49da269565bdec32d))
(br 88
(u 6 10 0x6b8b0a961ea927e4cd751a75d81a1ecd0f21e4336ba3592ea9b084594ea92d43a912cdc0cb4a69435b6ca43cb52972518e899aefbac83c883591a6a5336e208215d97ced4a66cb463bec69c3f0315)
(br 80
(u 6 8 0x2bc3bb4c2beda604aa0378717f6d52b1c44d5920830cc21eec3aee04aa7aaa407f5f9851231c18a5abf498b90fe85afdeecd)
(u 5 8 0xa597cec659aef71a6296d2b506bbdd0f3c8d31134ed965b5aef718689c3d532d)))))))

set_option maxHeartbeats 0 in
private theorem b77 : ClosedState 218 (0x4002000400000000000000000000000000, 0x2000000000000000001101151fff111000000000000000000000000) :=
(br 92
(br 152
(br 138
(u 7 10 0x43c858cf32ca3690c3b3df687a849a93635ccf54d0425e8d5057e23446d5c83a4cadb2df614457d042a8879f8874595e8d87aecb491a3155f2fe822ec6593b10e38d0d768d0cb57848a3576c51762827165aa61ef711a1eecba09071435060f2f0a2569b6d2256f725f175182aefb0730eadbfe660775790745d7b81094a867e50e5f7308b7b88b53cee1ed3)
(br 102
(u 6 9 0x13367e044cd9ea11574cd9e5a4a1505564cd4b142a0a6d7e1765fa444d9965fcce0a28333266958818bdf4a0a4b5969bdc504a1c0ad29a8379f6cf54967135204a943cfd1727a49517949dda70f)
(br 84
(br 123
(u 6 9 0x5d4a230de450b142925528a242891a30ccf50832efa511752e90aa12f292a35a632c5f5965104a2ea3483a861f5117bbeab219ea19b82528c4ecee429966d698ad15994c1c23541659de1f5d)
(u 5 9 0xcf0c50cf4aa5eacca6ba28ea21dc892660da28a36535d545770f))
(u 6 9 0x97a34b481dd431d27b1787b4c34c34d4699cae0a21ed30d32fa8d42f7077468b5afc1dcbf2f9130f698bf2bc82aec3b8ad9dc81254be44b4dee91))))
(br 138
(br 160
(u 5 9 0x2934f10743e7689a9e37daca7d1c44e8e8b94f879af23)
(u 6 10 0x11a2ed8b0f07b9a6c3aca263ee761dcfb48c69c3f02a110f2478150ac41d6862d25abdca7c5e9610754b4df619b4745c81b5e460d3176afb9aae2b3859dd3e1f51))
(br 135
(u 7 9 0x89458cf3bb4c545766288969a443de769a8a8a2da6b5122126a1247414a82d2619b9419fc95173bb34226725eca7db6ba20f81508a7da451d8544947a7ce49d97b56a0f5da08508b52850f5952c1e4c24eca6c394f55bdea2a9)
(br 123
(u 7 11 0x1e5412c4a1041b4d4d4499f1a78d535694ba440de33d276b51e820a30ee6db5a8f41ae8a7dad4729e50cdc27f2b47e3a9d82951eaba7b4ea2a90a19ba0a5f8cf2ad05548286d6246b33716248c161645c611bc5a64b5919e9369b34606d21535d11654da542152612d21526149dac2a6d347a08b8a849114f4ee8e7127c33cd247ccb558cb6baa6a2b5)
(u 6 8 0x2bc1a6bf9fa44a088728ea2a919e3c9425590b26d7e1226122da6cd0bb24f021a6cf50830a4e82b5)))))
(br 105
(u 6 10 0x5a94f5917f2314e185534f59633c6394f0f7d842cb463c545cc7e0da59aead57ea51598acc462865c3eba43c4994b5d5a84b8b5678bb5912e93296731d1162bc8ba7d96cd)
(br 123
(br 95
(u 5 8 0x2bc63d4452d2dbb8419fc5a98d4a12dbba4ed62d477061bbb1eb30b19e9b)
(u 6 9 0x2ec3f936cd15633d3651c9316aa5a88ab41452ad616d716a878a89fc3ba6c4c89b5aaa68e152ab2e8878bf1526e7b216a8c1d2608f54ad54acb))
(u 7 11 0x4c513196152b56bb34919137d84b48c9f916fb5a889d1d23a08cd15262a16d709dd665f1396b1c25ab55f82965e83afd5e20f412d7058e899cb5ea2164d942f528292acc2a58ecb6684889b42d9b0518ebf0cb9693626ea585ad5af030cb5785299ab3173584ee83b2c599975154848d5e52b1d8b0f))))

set_option maxHeartbeats 0 in
private theorem b78 : ClosedState 218 (0x1000006000400000000000000000000000000, 0x2000000000000000000005151fff000000000000000000000000000) :=
(br 105
(br 92
(u 7 13 0x267072b641e664cc3052b41379331f206878a917e3591e25e3e951968b7f84cabc57d0c5792f1f0c3264614a95251d3f3fd168f83aec1ee1e1860a26c792be0e4650f14556937050963d8cd1cc4f44e23d0d1f4d859c7723d0c4dc7c8f5dc1d2a0da669844792ec319a2b4af36a660611f0725683a8482866a7aa19643ca3ca183a6d16cf21e8390f41d52a7)
(u 7 12 0x1655eb3c206cf879fe9d23e23f0f23f03117076780954ea1c9f5dbfc8fa0a15d45a960ecf4d85d9f5330bb4aa657e49d1f0acb3d164cc1c265769cc3d4ec126626692af4c18f8639fe2bc57b2e0f331fe30ce64fc7d3a1fe22c9983a3c47dfe83a6c4f92524e83a655ecb5d895c9d1f1233068e8fc3c11abb9186b65c1d4ea9))
(br 96
(br 140
(u 6 10 0x11f05dc3d4f6b30d1712b81ccc1334117ebba39036785fc0e677d04ba06c36793612ebb59841a6f036b861bfc7fa26c707b22d9e25d770f53af40a78fc6dfe19ec34cc5897717818c328e8fa9e1f2d)
(br 83
(u 6 8 0x9aa4e6904ec1666a90bf8f88fcb4a112d4dafdfe1ac5cc7d5123ea982c6c5449d0c65ccf66a4e4b99388faed530f)
(u 7 12 0x4143f881cf536bf20e6392d152a16b83fcb3392657e14282b5c9cafe3e9d14309981a6d7eb113e5c89f5989f172af1366f82857ae5560e2b90feb31037fa6d2e21f3d1721a30f40e8671087d0d2a7f1517f89f6689d2148e84d9e9e43892a4e66e7d81a6d7ebb2921430f3c9070a568c3c3445096279aca9221f5121f3d5c9c68643c4f4f25c98c9eab24f572719a87935c4bae4518f645a864e41536cf)))
(br 102
(u 7 10 0xe24d9171666f12a4fa648b46aec879051be6621f3d1bc939864a2bd32099abaa191c1c95a0e4a6870545b3c4b505348a12ac45a5c564d2948d732ca14c9fe86247072525c933054d84cc142ce8e2cd2632cd791aac22789679139481560a8b5ca864eb12668f850c5c1be0ec31871f065b1e0a31cd712ecb83ccd3a0ca8789955b2d62a9)
(br 99
(br 84
(u 6 9 0x2f4cb27e529051968d598b316637c14ab14a4d60e32d668da8aec7f9273fd3f13a544552754e978282a33546cb45652fa8c160f3323a50a0a20ea150c27ccb83d465b29)
(u 7 10 0x12e9d15a5e92b12e9398da5d944cd25c6ce53acf053afd4a50850e5b294884d53e55aecf21645599e2b2712d28d5d9e432e86938cf4d527899374b60f294eb44274d226f03414b2997073c93744cacc1c4e852c0d0743cf271a18a0aac55c3d0528f4915682ca64e4cc1568e67905998cf5e917969e4197478b8b2b3c594ba65d1e4a28f0599a7632b1))
(br 129
(br 84
(u 6 7 0x13347d8641c91a0f3365a7425d7a2f52d20c91aad96b10879e48d7f92311746acd5e51c2be468d2ae0ebb)
(u 7 11 0x33c32d25264509668b67ae48c88308b41a84d76784ba6d7e2328314396a7a7965ac413a9b4b9192448ca757e0fb491c438d0c65c9c5ea5a3fd5b190b35f92e9b3c9390de7fa645fa6c3488d26cf35112e8388767d0c41d1e1329cc3d2e4159f27688ad1565f8ba2fe3a8512e12f19c68bf8e84dafeba6d0bf31845ab51d0bb3d389052fd367903a9e485be8a29e41dae6859ea3572bb))
(br 84
(u 6 8 0xb31135987383a3c2e51e2359624a7919692a3566af11b16698abc65cb51aa70c34955e53c7c2cc3cb2d5e0a53cb2d3e4c4b341d1e17d59a354f51)
(u 7 12 0x45838d0eb2790793896993a6417e714e8cf132b33cc6408f1453a589c4156add053a8d09d50ce2544953fd64f24d47f0bd4f4f28d9c81cd3b7d12e7928e1bc2b388a39e44edf51b430f2b28859e831d14ab4ecd4458a29e53b274cb4427a9f27a8b3881d4f21d4136821cd450b7d1413c88b1a2b342cf51ab9)))))))

set_option maxHeartbeats 0 in
private theorem b79 : ClosedState 218 (0x6000400000000000000000000000000, 0x2000000000000000001005151fff000000000000000000000000000) :=
(br 129
(br 140
(br 96
(u 7 10 0x18ea3b3c968c79ba0c2edfe9b10b638adbfc4ac3d76b305b28d0f4b882ab2bb30d3e2ed5e2e45e8794aa859f1f1525285259e79a58bd8285d50733588cf26f1f15952d073351b5c8e91f9691d4b42eb1d536727da78cf11d9cc7e824d47fcb62e4b4274c36d05f5b57d4e91f45e3b5704edd5518ed0666bf)
(br 84
(u 7 10 0x85a3f7110585a3e12f6199a84408b31124baf563450a35c50213b592b74b5085990f52b2c6492ed758cb432e2e61841996c722e35d874d44887c2cb10ff92a2e61d6c42d874d4b8d72b2870c2a31921ea3a4eac54a30c879ff2525a9494658c5d6751)
(u 6 9 0x53415e818eae462a845086452abb31d62314cf31c2ccaf31e92b13ccb42bcc7ad84ab0c614959e2fc30d024aabcc79c94141431dc4bda895904ba54c23cd145ed45629d)))
(br 148
(br 104
(u 6 9 0x33c26f3b969375152d489455452d4eafc0bf278f70b9684b54abf2ad220a08e6a2bf2ee4deb683cb53ac704bcb523325ae20b514b48f2a220e9196cbd8ea9)
(u 7 10 0x13d125698bb24d5ead1233911d57aa4a089f1235d926bf1324fb3d2226acf50b345186da694d9c8a8ab5522a2a09e4a8942a91ae828c7978bb31d7e919689aa8ca9504910bf49a859ac909198ead12a9d2a68a41c64964828d764d2435d92a966999194911174128654a93330913348a42d274a85d98e7915a2ea44cda484bc8cc954c5e5ab1))
(br 156
(br 96
(u 7 10 0x10f13753e1662c6c99c8c05fd65a2c58d8bf87868c9d0f85868a44175423471abda8c34eb29e97f0f8fcb44b6a2858679675142d33a18d70c5a8a6635e16bfa7887acc68afc82b5e7a21f9105fc2d5b87a852d0894dd063f1d)
(br 104
(u 6 8 0x17e9eaec2fd1a21f0b63a74a92826390f5042861ea0b1d3a54c74315ae33c8f91f4ba6ebf5d8c52eeadc7462c3c5295959ad243eb6a6c2d8f2d)
(u 5 6 0x315226d09162d34aec94a88d7628c321f258592f10250d663f2d)))
(u 7 12 0x1250a8afd831d0976782f9e4915f951156911665595149562796389704d858692658abf60824a4a4152fa8b1c58b5d532d03cac65a4e905274166a1da49d2453249c9ed0cf32d5d84dc7c2ed371d0bf4dcb58247ccd22e9990750cb35d8890b15fe0c55cbc9a9a656d37598fcb59341))))
(br 135
(br 140
(br 139
(u 6 8 0xa8ac42674b2b72fa8aa42149d5095b548851e4a958cb44c4b11625369751548c1aeab196aec56d6628caa94ab15382954f0b61896e049714f8ed2d7e2cc51a9c4aafd76c1)
(u 7 13 0x832ec549769cb0d4ec129a1e65a33c2f6a2b14e821eb6892942c68e8585dc94a7a8acd520a599962bf2cc369521069f27502c517a549132952a23b33545451532d10ba6ce502a760b1c12a51e97315488108519e9d63a867220463a865a12aacc7d1329e61acc2ccfa13a9f4cafc8596744e8e998bd14f22726c2a74213268a14d8fd6513968a3a3e1ae676718b139ca9d8335))
(br 152
(br 96
(u 7 10 0x4741430b3154f3d15242d8e628c7106cf1f6bb688fb1398598ad15f97f0b1638c52f8c741d6c4ee169559cfc53a16324a9638518959ea9d76314a3c2c85b257f1714264814a64c9a29471665fc2c5fd064a859d9cbcc1d4f3db48548a9bfa0d37142146a144834a8c8ea1d5264a9ea335)
(u 7 10 0x216cd0accb576a90544daa711abb3355335096a5522548bb66c5c939524d4b35d9373ecb319a45d22bf858574db454b42a26daeaa54ec71170c51ed765a32539488c511a592a296a72894e88e95d5393b33106c523a276ba96c2d525748598a5a4c98babb2d19214ec99696716564d76729111a236d2a893d5665a2446291b6904b27a6fb4cb5324b48d9ca745453aae9518e90527f5996aa576d1))
(br 156
(br 104
(u 7 10 0x10b217854fc4d682294a329d42cf0c53cafc538a7678c510b31d4d355fcb44697a5488d11a794e8369224e9e415512544c54889a98cc54ed063a1f6564f29d0a76099e21ca7add4c3b90e4bcfcaca273596aec235522a4b69479ea353a305351373c89d50c2c488794eb1427542a98e889d4c566169eda44de173f10b3167e2e2acc2cc5a9d6e5ac7)
(br 96
(u 6 9 0x29d1d24e33d0b14a44ed6c514244952a78e8c5216b892a54a9e5ac723631462acc62aa65a166c35048fa174f8ecfc28616a1a262d6a1177418f8167914192a5654f1f44e5b35)
(u 5 5 0x1773f10b4d59ab30b3928b35d95b53496aa54ec7)))
(br 100
(u 5 9 0x29e1134f54e9112e79688c12c4a1aed8e24e628d14d49aa8aed672d)
(u 6 10 0xc52c65b691695665a890892a3254e8628e29d27a95564276d2aca24ac813c8c9ea8e4b1bed29996aec13544973518e84d4fe62a244c889aed13695665ac1)))))
(br 141
(br 96
(br 140
(u 6 10 0x5da9c4194ed714f3ed8a85a66c7036ce69a3fe5a5342174d14851df6b1cacb58e3ecff1af0b5ed24639ae8988fd160a1f6c73151f7fcac4cd39978c38fa261798fb0dff35)
(u 7 10 0xc55440babf85cb49e9fe4de1647c4ae3eff06bd25661ae9bafda24bd494dd8f0b9692b050aa53d539378589ba2c40bec54a9d8ac782ce49e8ae932bf17e324fb1a2bf5dd445f9492a35b2bea7acccc29eaa96c7dfe47caf11764b5c4be6e599aec7102598b4cdd2d689493253963afe1731))
(br 99
(br 104
(u 6 8 0x1518eaa45994aa69172a32fadcb49e87daa5fe226173111d8293a2751309354c168a53d0542c93c4e5b2927a948bb7f93715b97a7e9bafe1739)
(u 7 9 0x5d5fc2c4fd270525afb0859693917b514e951169293514287dd24f32d5893114339262589432d1666b8ff7da9218aff95d4553190a6d4552534a6aa456e1689cb449616cd94830d442948953a4456d3785a867245c9e962152a75dbfc549662bb2f6b89ca5a9122ecd5fc2e62c9))
(u 5 7 0x2a42bcff54b2414f1f11f9abfd531900eabf8bc2e6222f0b41652cd)))
(u 7 12 0x44c0a159b1e162270560ce42859e216fb415ae22eb122f0b0ad15ed724ab385b1cbb64cc445d76679172a549588b311785b5c89a16c764ca442d8e4e8fb3fd521fe27f2983aa428448a9e16c7649071394654ecf27c7faa46290b9c8ff3ee32c76090725e25aa7858a782850889264a92d667a5ec753c2e62c120e42d07548568a925ec153c2d8ec918e053b3d830595c664ed3))))

set_option maxHeartbeats 0 in
private theorem b80 : ClosedState 218 (0x2000500000000000000000000000000, 0x2000000000000000000005155fff000000000000000000000000000) :=
(br 123
(br 152
(u 7 10 0x49d771f0c35197615a25d7ea30c99fa92bb48cb45452724ea88c291215463fc4ca6c852a2915dc84918a29728da695111f46d167ac1092d9ea230e42189b2c85512a36d46836b0c1b4c23ac855a26c47ca220c1a4da6f1425dac8c564b0e5aa9)
(br 144
(u 7 11 0x1591fe36cfc618ac972b56ba5ca4972197273fd52cf196136d7a193b858a6cfccb054973654bb3e4f2b0ffaf8c31ee7e2ec4d95235cde2a592545ff5b1925c8c354d352e13232d645f9868d53430cd7acaf5831f085856b245d54d658642dae32c32d1f5caee4f07)
(u 7 10 0x85a3eb50b9ae93b57481875aeaa2d75ac9418b59929598f92324a3163ea32b2649595b4d247d12b56bcb41829398ad78d853553511866bcb64a1772705cd76762a4b993dac30e5a83a7e186225aebd055c285c976bb3d60d642a69aff8fd0413d48aee3e095cf56b6918254d7491a0e49e3f455c9070c193c7c8f854c1d1f37d642a60ec9618ae91f9eb0440e46a1a16839035455d928aed45278fad5af29)))
(br 129
(br 140
(br 96
(u 4 5 0x31c7fafc47d2662b5c518c335d42cf)
(u 6 9 0x28aad3c8daff0ad534f2c708ed45fe3fc7fd441b4958e8795684abfd1b4567aa4b297aa692716228c9767b5c6796346e7affb489192eb11374f51f7faec5691612ed78db3e8ab5))
(br 143
(br 96
(u 5 7 0x5766f5913daeae45c8c2d4475acc841dd9e5f842c91accb450eb249c75af29)
(u 6 9 0x14919e2463a61cb493859d441e56667c9dff211433c8939e6b25c90b49e5219f1d28626e16d7a48d749e42b508ed45217f929524535867f92528b498ed442369a56c8461cb59ea9))
(u 6 8 0x25b1d1272a59e2b27fb3e3b4118e4759e305af290d7858a931d623fcafaab2767c846387f8da48aee421af4910baeca467c856a047aeea2ff10e61922c709765846b0cb923a8759b3d5325)))
(br 135
(br 93
(br 152
(u 5 6 0x15113d8fb044695223b1f60843c4cc396cfc96951838c32e63f21)
(u 6 10 0x4b42e95daca8f072ca9e9fea3c4c2e4a98e913a3951185a9c9c96abaa9acc7c152a88c396d753f838acb0c3789fc2eb31d49e3e1676d31496c9e27290a8af5fe4752783864ab2c314746ae63f21))
(u 6 9 0x10b32cac9525c87faa4b99091d24f1394b3c5c90a4b853a2d1f147136783789714e5d1568da166facc7d86c115d486ca65a5a49cc3838b133c9496267c9c96b1626c7))
(br 99
(u 7 10 0x9156496a6431522a924a958cf89ca41aeb5306ae2d4c128a35d83679dc642a262a465a16285b5d6a0fb7f8cf89a44a8a52c354d240cf95bfc5959ec3549251fe46846bfcc354c1ea227f071315660ec326297a0ed78582c4fb4d0f26b9fead8c80fb4db2a4c53ae65754db2a8492a573b1477fb2e4f21)
(br 140
(u 5 9 0x30cff06d2ab5edb5113d8fd1427b3b5c96d0d79ed66a20da5ea9c0dd3ebba2d9ca2cac5157b21)
(u 6 7 0x54b3c9ec4c49e5b2b25a565552b33daec7c1d454ab3518fc845b493cf65a1af57958d7899550b9aaa352d08daecf63f29))))))

set_option maxHeartbeats 0 in
private theorem b81 : ClosedState 218 (0x2000400000000000000000000000000, 0x2000000000000000000005155fff100000000000000000000000000) :=
(br 144
(br 131
(br 92
(u 7 12 0x26230b3fa48a95694d5751a2d446a7c8c91a8b3eaeca195215d5dd852593c3c15ecb588af17a26e6650cb335ca1a855e8b6789f1362bd1a8b5db3422c9ba1a1629ab523a5edaca1d764e095abcbba2d0c23a8b5d96b0b032a863aa9a481f69b27928ad47499d3662f728a526ba0eaad0eb2522b3125215f4347ceb49548cf0591f54e9332d162ca4c4c28aa4c4955e45536cf15e4bac57ad3)
(br 140
(u 5 8 0x2f42a55abb04aa74bd658b11314d986565452a33157aa55ad3133938ad6192f7f9aec7)
(br 84
(br 86
(u 7 10 0x5784e905875914157987450a7b5a821bd871d18649c65d6666cd12230eb2184939fe616b29d66c948e945216699ef1d334ea30c5acde49c74cd9495913fc2c745af12bcd162b491a66397634c4d8c711abb57de54e1a6bb15ecb9986125a66d44a687f66a764a34d593fc3a9274eb246798e6984ed553f7b9bd8731)
(u 5 7 0x4e962cd25424acd6791542d8ea108e91d58d242ed3b314a857b1c4c55e60d86f71254eb3542cb))
(u 7 11 0x49ca8bfe4a3fd239887fc945ac7fcce62adb4866ab4334d37fc9434d3a66cc6f2990cd126adaaca42bdee2b449c2d8e0bb36a544ab2c8e891116797fab5a64944da844cab59b490cd4765249eb20b14aa6662c12625093149c92a930b053a3c9d57b4d5a19aad2856624ef7092a92d785b1c7f8c356b4d2ac9))))
(br 107
(br 140
(u 6 8 0x12528a5e8b1a6ad44e8aa9c4655eb043c87d38847a74bd2a8b54952f858b13043fd795a986a0a862ac7)
(u 7 12 0x93a16b9066b05421c5735514326dee66d243dd5730418ebb2742d720638593626d0b1c8e2a11ee858c1334e2b9aa83dd5eb91629b0aeac58f0ba4cac6392d18d8231c13a9b5092ac161cc466898b1c2849daab36162d449c98d1e16c7139be93f4c5264e549a389b7fbdc9c84d89763d1d322cd92cd588f70b1668977bc9c15eb166c2d7325))
(br 101
(br 140
(u 6 9 0xb926ea2891a745cb3e4e2c4cf29ab528eaf26ebb7fc0c262a6abe3e15a4eabe4e23f271418ad1dfed30b1938a0c55fec7)
(u 7 10 0x1292c433692a1069b24a299aa9aa88aaa4b1a4ab45396b4c9924ac2ed6b539861a6668dcbb99ab553312525889dd0e2a28a972674d33eaa2d6c217f3398ae42ee064c5a63fccd0996993a66cc5622744dcc430962ae93a6904ed64cd958391ee9d4da8466898abccd308a69a4106fa1a69b313353aad5482ecf62f2f74b99e612c57325))
(u 6 8 0xd312664a628fabc9ba62455371831f9dae4c318e34d9e26f0334e3e141b3cec505a65058f5b8a8609734d2b576ff))))
(br 140
(br 129
(br 107
(u 6 10 0x2c4faa2858acd23a8a74a0987151252823697b515153a12b458b93ed3e2aaf10219e815c89e8d229ea3d24fa5cc55421f5690833ec543a9419dd1562b513a8e8da474b96650220d370c3a8db57ac1)
(u 7 12 0x12767892abcffa8aa47fc5499b0413b774b8a0d168e133a8a8a1b466a92d64e2bd8e28a97187571734716a22cc32bd5327678bb0a1a8a8a9d19e23f41a2861c9d37a8aa515102588a3b3d1550ad5fecb1865463a25c4e96b6755e8a304c39b8a28b1286a29d23e91c5445502455425a49ece562b51325ab05febf))
(br 138
(u 7 12 0xb12e462962bb0c33fdf6c125e17aa13e98614e53e265f9972f0a965c9cbeab22b59307578b6850cf7032f49c32f025da4e0fbcb9345398cbb9d95718a65d2e27317fb1c3fd622c4588b15cb4d7a1432303eac45aa85af4741c4f49ebee46ff63d242c57a33d5213a59a04a92f5821865353189cbc89c9c53d624a513608bccbd4714e9491f4f50b5d8f2b)
(u 6 9 0x29d5e58b2c3fd96bd23e47d963058b2b19ea4945958ff071a2b5c5ca7219efb12abf11f5eb5e8b2b609131febf3ec2d49d598812f582d7145ab8a0ce4c1b2cac58858b5d6a54d258f1b)))
(br 100
(u 7 11 0xd357b167ea921e66acc3163e3150b0c5ae9865ac7c66c95af030b3142ad839f60b15691550c2c9ec9daec724e628586d3274561640c668b54b49d81b5e4a1feb3054c6ca4c5542c77d88799aa4acd2b216c789ce4618ff7d8bb12d83b4d8a21e35d0f08b1566cfd6633429e3e2a60ed3152f7958859662a29d15e20d86a915285b355b0721693b5c2a41fd9a4fd3aa18abed8f31)
(br 96
(br 152
(u 7 10 0xf720e7d98b150d793831d42fb8aaf44b552264c38982bd8ec517661ae48789930e2ab3838112bd61c55ae0bf598592f463aa5425cc55f73f18a2e48fb4e4e11f99c1c53b5dee35c24e45b88fb2b2d75e952a114e40952c5026a7d021f6cd54ae62b2b)
(u 7 10 0x23727b591baecf44dc9529eb25cb1427b1b4565628446daec563bec4ad7242c87c9e7a22b2b048aaea14b4af9eb1d8b130956b87d91b23f036ba567a41c7daa48a8a2a54a935def2b15d8fc0d722fc83aa46b95e35df6565472f28dd7626c72725654724eba474a916daba775d8acac4c95d8fc0d8b29))
(br 92
(u 7 12 0x24576604b5d05a70727eb306bd0c9514165aa5ef2b0cd3163e11f49522af216cd0e293a16b56bc0c5e883cfd2b43d523de722a42a67ebb11a3ed2b5684bbec3e833548c3075eb4e2a224b10c2a8a8167c5433e0e599ef490cf43c6146a269073ec557a54cfc1695e95239a38bd2a52635d022bc45b5c6bb3e4e7bcad9b31)
(br 145
(u 5 8 0x11312b40d9662abc1f74922ac549d8e2a32581b5c5259624b5d0b34dd25aecd)
(u 6 8 0x2cc2663f030fb939a60db1562b1c62aa495a0624f131af07639031aec7438b34ad0312789b1e8e4ac6bc0c2ce2635c7ba2b4983b1f1e93)))))))

set_option maxHeartbeats 0 in
private theorem b82 : ClosedState 218 (0x102000050000000200000000000000000, 0x2000000000000000000000001fff400000000000000000000000000) :=
(br 87
(br 68
(u 6 9 0xbd22ac711b5ecfca0a2a5063685c0c7e931858bda0c5c5cbe46095f3ed417ec3457d4b8b90b1fa4dcbe662c327057b29f33f1367ecbdf721)
(u 7 13 0x11510d2d9464a4b91530d2184863686994b91c894a36a127e9b2bb3c86902638456827cc9d17478c722e90ca43055252c34ca7f042995722e48d3ea4c2141aa1a14a391ed159ed7c86a7afb1664d91f2d2c8469ecc13e8cf5343dc44528f6fd0e608f1b3eb04ca23c54aacc715d54c34e275))
(br 77
(br 103
(u 5 7 0x25e8fcfc328176a6bd4091f270bd2087e9477316cae2f6931b)
(u 6 10 0x812669d11b358ea4495c449330575ea242b9ae7e8f93c2e96e275822d41953ac113860a752e20457599bc5a8a525c3e6662ba257a8f17a2f67e15d667f))
(br 89
(u 7 12 0x6d5247ba1a692f493156af81e52b41a490945cda25f732b8529647d284a61a4bd12a9320cf4868a15c8a563852a4c379d5564fcf77f9dc31d3f8a8a0a972f7e8818191f1ae3652d1b31c2ea04ab93bd41274a94a6f8b84ad0c4aca440bd68289)
(br 85
(u 6 10 0x1153e44a84acbc328fd3bcfc9e5052f7f838a54de4f4f51ef8f16e389dd1e7512a5096e175529d27e1c4de28c4a9c4be93)
(u 7 11 0x27572548a52a42d90a23c815ead59e971fa478ba38899a259108ad1d3144d0d4a2857208544a956ac706796c855a863242d3112fd5c88d1ea32a846986593a543da2582a30f9469723e4cf4a8570fb35906693e512115484d63fbe43d49f9d4fa15c654ab042f4a796c773e834994774ab3d5230440d2d47cae45666f909990cde2551534a253ab7)))))

set_option maxHeartbeats 0 in
private theorem b83 : ClosedState 218 (0x102000050000000000000000000000000, 0x2000000000000000000000001fff400000000200000000000000000) :=
(br 125
(br 99
(u 5 6 0x8f1124eabc3289d57a0c4a93aab1257e88f2be4ea3)
(br 87
(br 139
(u 5 6 0x4490d3b87f0ff4940a8c8dade858fe9b0a2cfe2a516425164e93)
(u 6 9 0x7cc9c869f32f25e29e93938a31f29d27d9c90961515f24be1a77093d162a27444d0590d843d8cf4dc6d7a0cfa0a5f455488f24cd312f49bf4449523b87b40a6e1b3f))
(u 7 10 0x2a4f99fa6c49937271732746b558b7af45e9ad3605aa66bda88bd7ea6ce71b0c1548934e860aa4b12d536d308d5062a256421418a8894092b498b9674fd1112a54a4c978fd1b8c2778693b13f99c548a93f9ec9df2a3)))
(br 139
(br 77
(u 7 11 0x2f512609755245733c6c3797e27ebf3983f29e516be6f338b72d4b127c0c13c8f09e18c579fafcc25aa8c1de3e37b4c3e4c25a8c169953514506b685ca45d6b61665d3e7173781a4e2f4892948a97ac1999fc2ad0d16624ef9a384514e624f50345af85121ab312658b045e90289aa89d21ab313d5e90289a090d46e46af)
(u 7 11 0xa2abcb4a7a93b1c17e57b1d2609363db4feb30fd2a4c21fa895aa8c6383fc0d663e45ba3446ad54618eb30c25aa8e966b15e296204c7819fd6640cd306f9797ec70ca388fa12c5b44abd270b16608f3a912234d6611ea21512b551c6c1bd2a1c4b7478a104354a3d6221669a548f3588f95ea906f4ab4d3a0c2a329e5fb1c2a51e3eabc0be7a22b733285f3bb4d26ab))
(br 129
(br 77
(u 7 11 0x4b48f8fd578fe15e8915e7b0f2434fe57accdf411235784557a89294c1308af17444adc454e6c137ccc46e6229a491765208a958689d21b7526f219690d46e2b092165884aa369495c5b4fe815983faccb12bcf61945ea754b25027a1e3e1d4893788946cb3578651cc29559388bd3dc34feb5)
(u 7 11 0x1bcc14e91aa924aa5106b710b3993320f252d45063f1b14a5093b0b4188da84a0a121fe4a9d3dabc8d9025287ac2448cff255087d10792a826f0893dad52ab30c73890a33867c8c6ba589fa6f251ac6797e1d96e761a73f4dc91d2c92a6f3b3d82ccdf410af308af37ccc96c242fd4a59c9616930a9a5a3646c35ccc1728aced41348f646c94c20fe2dcec6b1417ea4f1b11b939ed6aa3))
(br 99
(u 7 12 0x48c37d0459ad497c945455f549fa57c7fa59ac9ba4620e7fa19157e89324e71059c9e4a5a9fc4365efda59ec8a8578de939386114d49612445258a99c15d434397496925848939383096b3f8a9c5521272f7eaac559462fcf541858d56f627f4793893d1d2f16b4b25f370d644d05fb1b058cbcbf4b83fa542832d2e90a9759897a5435a5e975586f24eaf2129bafc2cb2590cbd270b)
(br 89
(u 7 10 0x869faaf0971fdf327097868fda4c6c248f7a28fe1370d7e9f411f4dc6e1a52cb2c9c57c6e420fd35a5c7f07f5783d9fc6b519867f25155155bd91d2312a27ab942d96422f6a92dcfd8694b25e28c36a59ec28cae9b2ac4b94633d5f1b9fc242931f4d8fe20e44a55ee3f442c8423f1b2b9034904d936221fe8d205ea1ed0b3f5193f47c4d9d47f102894b84493f46a8c9723686a6d5eb5)
(br 124
(u 6 11 0xa2c9c4be2a7b8456f6ab96c24857d9cb7451fe4e28b273ed0428a8316d0b5793b1ad4615e831528f5589fc553624ef5047c9e23453e94509b27dec93a4249e2b671564dd4cdf33)
(br 94
(br 77
(u 7 10 0x11b25f210f697c344b6362370dbd98c486c2869dc3784f23e634b87ec7da609e31a5c1d86f279fe4e12e632664f8dd4c5087bb8aca7e8fe2bc7f99933484fd1fcbd9418d8dc1255e3f986120898dccc92c847f3e87b12e631a623d2e6b10a891fd6b3f)
(u 7 9 0x42cc635a5c8d96e096d316acf4b825ced0b12e4493b1b57a0c284b54b823cea972755e7b2422170d3190d3b8a091a6b2123e9ee7e931a624d5e4cc5ad252113b7b279332670d0d349e4a99c84ee14a4b93c2a52e53c7ec7da64cdee77a984513a499845552599925909f41a66b47ad67eab))
(br 134
(u 7 10 0x28c4b9464dc7c9fa4c7e9360eece318ca914754167eaf0b7378559049b3e91f4456a9512a4787123c7d093418a547d3ca612a4451f4f11147927613288f28c294de84a0d7e19e88ac4bd98c25e3f5316a2bcfb3f4daa43dc7e9f68251c7e9372f848d30af97d2c97a3f3f928418b73b1a66b14a14d5b4baad0b29e8fa6e6677)
(u 7 9 0x1eb11145b8a831520e6794b2524a46e2a2ac6e46c999faab0fe9b22c242bd0625c6d55858b05367d2521949b20e4d936221fc25d1a6b7aad4929330e61fecb253789996592aacfa051226ca855a8294b596a2b3316a2d49596c241f4ba1365d9d85d1ce9a14a6519e2554b61b2c955321)))))))))

set_option maxHeartbeats 0 in
private theorem b84 : ClosedState 218 (0x502000040000000000000000000000000, 0x2000000000000000000000001fff410000000000000000000000000) :=
(br 104
(br 147
(u 7 11 0xb326c4a48123d161262fcfd46b71662045fd2e8f4d87c889cc924448810c88124da52151896be4359367dcfd26b111d5a51217434c44c1948a2ca52d7ca9431c5ad64f2183594495151463cb45bd05f22dcba9245aaea5d277110cac19489328c92a2260a2d729f1222d41d56a1267158da4f2122bd47ca2c45720b5ba9244feea5d2d24de7f1194961282969c5f2ab)
(br 141
(br 79
(u 5 7 0xb53c8c3c851359216b90b7c48570c283316da85ca4489513c852b14d234c51add1349)
(u 6 9 0xb544a6c6088b4491d1128d51adc248e611fbdd24f24a424a42895188f9fed34bac4244f2102b52c4919491f5c8489245898a791a692ab2923150b9482eca447d2512a5))
(u 6 9 0x4a67f231570729294c7c25c514718fa6d624a54a444ad8539dc7c34e764dc8d3ef704d96f575184fad4ab1433f936971365ba8e7e638971f45c8d294a4412761535624fd874fa25a721)))
(br 124
(u 7 10 0x4542dd3a2aebd448612ea42925722e4b748c9c7b92f8a85c945cea15391454e9125cd864e0af97a47152c22be7327a79f447dee9089d13ac11393ea448e96190ae64e3dd151570fb73898855d5618fc9e8223ef7046abe5f1514a5789f2bca51793947d153ec9e9e8b09fc8e2a2164dcbc2dec24dcde424ec5b8c71dd632d0ab979619fa9e9311626d2e63af4506c29891d48d0ba7abe4efb)
(br 144
(br 146
(u 6 9 0xbf28434869c49595947255438b1359164939a5421267f94c196c2839a465a765958ce447a7e21d7116e5319eaa8b79f996c215f0b34d7e18c8f4fe0eb9)
(u 7 11 0x509825909cd1c83d654256529609a4839392a9a65bae49c939284b12c97211e31af4b323a50e168b44858964b9bc89cab29490250962592e6bab525e9f93f4bcee14ac1524692c2b9047ad54a4750b5ba251624eb1638b0ae497a4e34c679269b9fa257afb))
(br 134
(br 141
(u 6 9 0x1111a44dd2f9f8b59184dbec3cad56349052b15223ec859f4a7936b558ce4b988f14c77a78b75fae44588b5ac26d7a45d3d6a2ddf6544d342cbbade8289)
(u 5 6 0x91252b123e891259da5e314608ab9fb4c2c4f244a6e3ef7))
(br 99
(u 6 10 0x4548ea46333392e42fe47498a836aac408b0c8ebaa4ac40d7497da9636c542c25ca5b49259889cc954f838b329f2310b27cab9cc1eba2f4948fb9ca849491b25afb9cac47d91b4f8635eae67f27)
(br 94
(u 7 12 0x8ebdc1b6731b24a16b6944841e4a915c87d20e448893dad45c9128b9cc9ca091d23b51236b0c5569448f746c19e678d87fbdaae7d12244a2c26d621aca1136b12c91546d12b59c822e7206a8b0a67da0883c9e4a915ccfc918ab1f6ff8a87d1128b112b57b867912910b17d8d250513570b12c8d3136b744ad63749)
(u 6 8 0x127a2d7448946810914092746eba8b2725ca361fc36902917bc941ed422054a4f86b55ad44882def71ba08f746d6b49)))))))

set_option maxHeartbeats 0 in
private theorem b85 : ClosedState 218 (0x112000040000000000000000000000000, 0x2000000000000000000000401fff410000000000000000000000000) :=
(br 125
(br 147
(br 150
(u 4 6 0xaf2ac2eab1a3b1ca1a6ea7c750b)
(u 6 9 0x638c7b2a1455a54a38c78b8af85a945950a304b4d95754a95d5458a1833d5254b1d17a558c15c8a0af58e24c9f88d47af4a0abec3152ca23692214932ba9895740abd6e4ec8524c3c88146abd4b45))
(br 138
(u 6 10 0x60c34a38a349d867f2316123ede26ebe0868b31c4598e8f16e7f2be9e294ab4354516255afe3097757d5f619fccc2ab3f90a4717)
(u 5 9 0x16e9d4dd1122e1446525e15fb0af66f558e86592fabd568a50d3742e5b21)))
(br 85
(br 153
(br 150
(u 5 7 0x1ac5e98e24d6e9109530a9a8894d4441e86f32e24e2a916ed1)
(u 6 9 0x4463b2712788bdc7a837c75ee9389d2c33f09b40abe2b2323e4f413eb3cde2345938751ac889ea8fa062b410cb2bf024569224f157a827e8b2745622d3))
(u 7 10 0x48c27f2312e40cbd1fa086b13991a062f1516918e699945496242a9a0653eac673558bc8447c8ba791f1227d102a298e34c9b489be82f71374b4fa48c48cb4446ba40a2e9e52c53e8a2167b69042cf527238b89eda4476c242e721274588cdc49c8c42e7288cb5a25848512b2d0e2b08a331c9188c5489893b2a5a2ca3f2269ba9e8d88d144a93a2549d4086b0d79506fb392e6948bd68327))
(br 105
(u 7 11 0x4b93326c435374f3797e242f52671547aa48689d4351245d335cabc22d8209a32b0445429a088accccac5548378fa815783d515b0a750d0a4a6e468888b1f493b4527375ea7c11781a4f6b45848a7c3d51544aa5964844a8917a84ea7cafa2c9c9ba672d85adc24f159987928a8aa341fd365322a3c91aaa9f62e1362fcfc2165a7f24e2168596a7da2b1)
(u 7 11 0x2739552cf52d27a96bd48e95d5467a96c0c13f552967af713d8882bcdf4111e26c614eccec3150b98a93e49c2a4b98aaf4de2a49f1964d9be661eb27688a915e22a895ed045e860a9465936bd378a5112bd45ccc136b193b465a971ee48d1f81831eb6a5c5428ca6d2cd626e938589fca4a0d15374dc0e2e25aa509b5b91d0d72d52c0da2bf))))

set_option maxHeartbeats 0 in
private theorem b86 : ClosedState 218 (0x102000040400000000000000000000000, 0x2000000000000000000000411fff410000000000000000000000000) :=
(br 90
(br 68
(br 142
(u 6 9 0x9b14a4b89361086bd85a868a8da559ba89ea0693da4bdd67128511e868b4d55024347bcdc54c6f120caa52369b0caa9b09c45652a2b375137acd94ca525690b340dac54adc0cd2e4dd66aafd)
(br 160
(br 64
(u 4 6 0x4f5155d424ce4711099391542636fd)
(u 6 9 0x12746c9388f8dd1c3d90d31863a36631367b13857c6c235363da3c972308aa6c974787b6383f868710e6571ec3889b24a36366f08b5488f43415cce39c6d36b7))
(u 7 10 0x425491279692db09249e9695265a851498a9612aaa495389969c484969329214265a2a2a4c552d388293891c8a3217e91b2dcff2942b91a0de570e28dc48e41ca2a96ac415c5b8d9fe6394673651fa4d8713f41d5375306f4dcbcae1392484b38a6d6249c8a91586c8c26e1a295fb210af4d847a6caf699217ec6cf759)))
(br 84
(u 6 8 0x45a8423497559071655bb3d167d12e338a55b8e2830559752e1fd4a9b20e2052e22ccb26cfe134590da65086204da529c4d61954f41d9e8f)
(br 132
(u 5 6 0x4b9fc7506b5592e811274788d0ba7d4dac425c9b5882916440bf49e8ffb2953acc94fea1)
(u 6 10 0x1fc456b29108f1233da6c92b114213e4b4d38895f4cc57a0a44d626c4dd648ac45621fc144fea10de49f423f8399ac9f9fca291091c6e7a4fe5a26e2ab1046cf64fa44d6454fe1a71558d64b339))))
(br 105
(br 138
(u 7 12 0x27c8b9f626ce2267093eac40fa499c8267214feb2a4bfcd21234cdff491263fc5e12a108323c862356936a425041267f2d2848d14b35a3e66a92669da8e27c571fe7304a8fb2969053551179ca86b22744fd1799c6c4693effa6899d2503266b0a743893a2d8e70d2671ba0a248193f5a4da285fa197171415b9896051f3f9995528642b9)
(br 146
(br 92
(u 5 8 0x25c5f13346915566b099a34915584888d99a152eb10b748a66566429d2462bcf62147e9952e93)
(u 6 9 0x12eb1244839214ba84284b13485a4cab1242a1ac8a3a5d231a6833909f4291a3447d1a28d589430911e4446a0fa5d23c35a44595fe1768f214b8b111a6b26e7fa4cdaa9))
(br 122
(u 5 7 0x10313784c8c2aeca576222268327149999396892384c6c4255d1a355ac8d1426cb21)
(br 170
(br 66
(u 5 7 0x182689a44ba662d91d369fab908da2f3d32885cf4506ef0d1494d2d299dc65a89)
(u 6 10 0x12d3eaa491ae41ce1a092299e94d96a24348971ed720deaf0929f44a54908699c9214f4248937ec75720d1968fdb2890cb69b69117a6ce49093986899ce67b59448a6ae32d06d38c755265))
(u 7 11 0x2827111b1d11260cf40cb2144bf454884c85132d27a8688eda4ca17246d2344cf6824e4589a3092d299a1246e9aa0a265a127424fdb49941cd1243453410b99ea34436d23f9232db2a1448c999231b9e851122695c4849134196850983091fab98e93d149424932d56446e7a2246996d345ca121a44ea265a7ed04848fd5cc76ea34486da48492d449fc910e260c86ca95)))))
(br 125
(br 99
(u 5 7 0x44c5425cc6224e327045a9512fd42c0ca6b2251e5589722506a9)
(br 87
(u 6 9 0x10d09b84ac433d164d83a93b3342d0623c4367e9b49aa42367e13f8a94e9e45c24dfb3f328935fae41dc8b8d88ad851b9f8fd8b82dd5d3312fa0bf61a4545a52d32d94194610a6d2a4829acd564289)
(br 75
(br 159
(u 5 8 0x55a3444899d1e129b0a59688d445655062a1b488a633392aa4549473599e49912fd)
(u 6 10 0x25e77090aa59e8b1514d92128f7b54845cdc448a567cbdfb1b28e5f85faa49b52c953f65e7fccc08ba4c56de5265f27))
(br 69
(u 6 8 0x33d529b11e7f8a512132aa59eb704326cab378a1c551f270de478139bd3624d561128f0a52263aff5bccc0a12fa4d9619ea94d87524d573f)
(u 5 8 0x2746b5596f2de6b4d8549faab017ccc6b0cacf54a6ce71b)))))
(br 95
(br 84
(u 5 7 0x35a448d23c44838986661864a2831549612831174246f478afaf715494ba14a30c95171bce29b)
(br 132
(u 6 7 0x12516e951664fa14216164552546ae44f90d4d865b287e9bc614a84dd7d518aa24858937e8734d8fea1)
(u 7 10 0x122692e447d69818b73f636890b2349425c88311a9b44840d6eb91415248ad65368930ccc14e82564a1348fd23485849cfd1a5316e7e9857325292236539c83fce54210b57a4d722bc4dc6c348fdac915a098513170892e6062a28d3f49b7b87ea24468952951349156b9026eaa85254a544ce636d1)))
(br 85
(br 160
(u 6 8 0x68ac4454a69113aa116e7e891a48b19c9a44684922c9d50c2408b8accc8da456e24a8aa448accd1ab909fa44c7a79151d4929952ea9)
(u 7 11 0x22c33916fd12e2a5172723aa7a66052aa6233f4364af7069a486b2c6723f57225ca554c6c28450dd52a535ea2848d2b2a6e3cf592c244e64e5b82cce45a56250c253624a2c453551eaa109fbde4a65548939ee1d493bd9b47ba445792f3346c8c534d224a68a46720853eac4a1848328ea4fc6b070753e858c94ca970719987192a95532d))
(br 80
(u 7 10 0x6f0de1bc3fa2d1f5327665859d1c9745bfcc48839c8a5a4c6c4b91e32d1b41832912cb42d2642452a2516c731616ccb7f8179ee67a6e3624d1b15211315494fecb63c8c1fd3e1ea295129f4183da7c85b1d262256629e5294c6393d5cd3e6514a890911fa5d4fbd5162a445e9e8922eac9215488b9c94d84bd444a9433d5211f5984c953737)
(br 75
(u 7 11 0x224b922aa90892a6926f04b5493e37ccc8688aa36a91527d9fc944d83f937692890d2d33f3283d64f494353fa08f54fd1b09042acd1a0c6b12cd36d1027e595064a91092d19c81fd2a4eb0459442c94cab18484dc944d86a1fc6b8a8ea7d133aa94a0fb6141c9b929955227f1522c6f06fb4895456933309b42b4463847d950a4a90d18f3f8ac25132d)
(u 6 9 0x103084c0ed21b48999a3c5460693cdc4f9eeff08496c67819ee1ed5eb91094d8a09a34922b09ab9494880e689a4a6e671b))))))))

set_option maxHeartbeats 0 in
private theorem b87 : ClosedState 218 (0x102000040010000000000000000000000, 0x2000000000000000000000411fff410400000000000000000000000) :=
(br 104
(br 105
(br 79
(u 4 7 0x8ba3646e7e28c9b919ec3ba5c328ea46d0a89)
(u 6 11 0x1dd1a48d26ab0fe25a870d6a49f6771fc4b50a498858897e7e2ad1b8fa8c8f8893fa6caf83b97c3b90a4948dd16224f9f88528e1fdfc5591c48557658f842cfc8d955909ddfe97))
(br 75
(u 7 10 0x13f4bc4948dbd6460d28f2ca719680cf3fb2c851bbdaa435956468f74dd7c969235667e3d4a3a472d8484dcb5ef4320e296b53ec446ca52cb6d22cb6d1f64f1461c556652b246e8e2ae23419f92f136319568f10242a7e4727)
(u 7 9 0x9e47a6c9b90949e5223e36a3136638c529442a34315279699546fb0a55b8838f652a0d3e40c47dec46d12b720e11f1b91b149fa0e4a4a3c6e4727518b70da444f73f05b47a944a50d2793e28cf516d1f234dad41364699e3624d8e247270fa46b1546ab)))
(br 90
(br 84
(br 77
(u 5 7 0x4445b32c25831a3e4689123047d949b119fa5c1fcca2ca889c51ea5)
(u 6 9 0x14628d3e7d13e0d60e368b727d4a1eaa34ba0c1fd064b8f50e30351a2432a0e1954a25ecaa58358b703236f551883c44f555851ec2653d42056132a948ea82a59f6919032da25968f))
(br 99
(br 133
(u 2 2 0x1ecab)
(u 5 8 0x7b52a3c9703190ea1658893d9fc18d1e558711fd060974793e6b1fcf7270ab0b2849ed3ec5))
(u 7 13 0x18aa32d215f2991a6e9b2366296e112a3698224f650abc468af47aac2264e225a6a38b84a542af1371eb2393a8e06810f24a50b3d64e524f584832d3c34d433d246f526e361021ec9ba483926e19f5d456361dac9e49bc24175252c87524481249110833d874553cca6064f412459418fa530d341909629941e6229b8680e50b09252284af9c966429f)))
(br 125
(br 99
(u 6 8 0xff0a3c9e7e0eec57fa8c1fe7e7fa5c3f86520c44b2d520a9b2b2d49165a3cb64e8f11591a36485158b8c52a67e2628aa05232964eaf)
(u 7 11 0x51a731b065aac84579396162246e931515914848509acd54ca425153c90912657c568228caf34c8496e629a71b4cc426da46d8a1ff414455969cfcef0d0ff8a88d87f2f6a396d943163711062cb636848a79ff7b45e2b41868b0d54aa9379693b1274b32d96424843f8c551cb4434ff3f947150654dc943161296a4a05f0d0eeff274870fe28eee594e6718ad04595618ac467ea9))
(br 62
(u 7 12 0x2cc5195e40cb61fd96a91ea4f4f59288ad2484a4b2196943165429ea8ac9c7a96d8da529b91a8429b5523646a0a1a3153e598b09174fe9e653d496c1c6d2cd5242c49b144886d4faa58eab13fa29214e62a09dd649cd062a4448ad067e778688f8fe9b242408daaf818a30a33b96f1f146ff136af549211213dd34a69121a4893dcfc8d955868a3929399ec8cb98aa408a38dc553ed3)
(br 132
(br 34
(u 6 8 0x1032a4b32364d90b2469b96a5c31d494865a24ecb23694a6e46a113645d0d9992d908a9126c51c58eab22a8689b0daaf818af5493d1158b9dd3ed3)
(u 7 11 0x2cc4dc0c859fe52e469724221525102f59b88127cb331e46a10da18b0d99923908329ea71126c563aac819522432730aa79dc40cf53ed31661b492a04a98189b15f50eb62ce9685cb52e4848d8f627c7aa0537370638c692908a6c55253688d46c7b16dbd89f2ea6d0323508b911aa115263b144f86d25d526399556293150938b9030d0499b55f030cb7faa4494aa628a6a24ea434536ab2132a7da637))
(br 139
(u 7 11 0x40d1b11b85863a4c7b32c9b46e46a106395f15a092746e46ab15e0be815583fa05363149b0a232a24a491b8aa853ed312981a3626c2d8c765937235088a8c7938a18dc8c2a48f1e62b4155823696a09dcc5102b913ea108d6089ba467936a6da645)
(u 6 10 0xa91615a5525c96d94c0c46e7e16988aa65a9710331e6e40e46a106d4b91148d523dc8fc6e1a908c522291aa58eab20e4b8da2a64227c53e7e7786836952af27e06d3)))))))

set_option maxHeartbeats 0 in
private theorem b88 : ClosedState 218 (0x102000040000400000000000000000000, 0x2000000000000000000000411fff410410000000000000000000000) :=
(br 90
(u 7 11 0x35ce41027f509e47e9363f4660af7ea043f8af389fac73d8810859ea42c785a241fcf20e207371204cb030d6cb548a91526506b42b1cb083a8ab55ce9fa8144c7418e409fd4206a6112d858a2c363a712164f9342a31d9190b27d1d9b838c750b0f29f9699553110ca1acb214b7e87b3c9fd424e459688659641ac83489342051e4d87e9ac7f41995521271ace4659039bbf51329)
(br 125
(u 7 10 0x11b25ad10d20b3398d9fac729228549348d12dccaabd13210a2c5e4e0af5962e7b8a9492bca18d86b52432aaa509a43291b5f95e8990d642a662234c718f178a939272691e454e5a46aa63711090a844854260d24d2304f21a2b707130abd12121b4cc4bc917b4d1446d2432921ab9178ad5455cff90cb5531d)
(br 95
(br 104
(br 141
(u 5 7 0x6523a5366e91a342527754877215122931d5652934d54948392746b2269b2d)
(u 6 10 0x54a5c4d8ab5b8359a552a315285b1c8f91faca2294bdc9d91d48d2d0a9b6aa2afcec3fabf4b35896c748d4d91f4de1703))
(u 7 10 0x152948f788c344dc0c55b1c54903486b2055aa65b6d42cfd949844a4d221a533c8909a424e067950894c3521115419370307f4183fc0d362bd565324640e5a196526154c9491a9628c50b1c85abe4231c2858f4b7e8a59ac195270b24609f839ba6e0651c6b42c1aecb234dc578a630d563717))
(u 7 10 0x2cc8f89b19622a911193a36d11822244dc9566a1022d8eaf99a4a3442a64aaf090a2cca275a2c14b8c7116910909bc61999214464aa90b24a4d25b49154b45572d11d90a062ae1a0a99f98eab3092913646aa4585528d94d0d12950c0e4a594b28f64fa840d71b9ea2a8d8b8102a35b8a359a344b64e8daada323))))

set_option maxHeartbeats 0 in
private theorem b89 : ClosedState 218 (0x102000040000000000000000000000000, 0x2000000000000000000000411fff410410400000000000000000000) :=
(br 136
(br 85
(br 84
(u 7 10 0x5f4194d662d344fccb1d0651669535859a54654980cb3f8a90c6d629a41356a2831512e650ae8593eb5358654981967f4141c5a9b58a5d0b34983456a6d25cb335a3449ed24c5f62cc979b87aa2b652669fc7646434598b54bcfe5a45c21c1639cfc63a5c9f9722375d35ace8275)
(u 7 12 0x4a9a58e931392c92940845cfcd2525294e62ec52521eeb331d262d50d0b54b9252d5eeb3216c73594152486aba434ca4a88143495b48479364d25692791279b9659190d96ca4ea9128228cd311a9324e8a9d44a88ace445d4502c58b834cea62c6cfd86ae44e4b234849994755c862c6c91c9d2a08da4e3f16d022e4699e51a6b1d56ad1))
(br 79
(br 90
(br 64
(u 5 7 0xf225ccf548cf27f155cd0446d666783d8d71b9fcdc698d31ee67c6cb656d1b358c51fcf723)
(u 6 9 0x912a4b90a1072a4a46520ff5d2843fb44f2505720fa50a2c9b5497414426d25693c84d1241143dc349a7948886cdc86d05721365d28d5275))
(u 7 12 0xc12a43464e54840e764dcdc81ca456cd665ae42b951359ee45cd199c6d1b2303055261998b92a64a0c14dc0ca0a671b8b8f70ea3052362c6da2bf08d60860add221a232a4c608dac50da4b883609d552d318a2a4b9498fe22c4dd16c132c46e2e7b3485fc94cf2ba369528a9ea9308722d52c52e86f25263a372317e59cdc5fb4d02a1))
(u 7 10 0x8e85fa8e827509b22a043ed16692822056a24aa10ea08b4140ad67eb31137b84bae42d4eaa98dc349182a677255f8549d4815ac0c1e5225c860b4c46d9efb19eb5548a314630552d30d15191554becd240c26ca3a0c6c34636fb12254b4c33d52b5408c109560c0c60834b0546d11a63f8d612b65173150689d5a67dd1582a914691acd1ab7)))
(br 142
(br 64
(u 7 11 0xb30cb549422cd1b2334c40e4a0b75f42cba42afc18a7e8ba99c0caf5c87b1fd42b50fd11b699f6a98a8b92f8bf5984dafc15e9515e65aa91b5368a45e2afb19657ad512b711727a83cfd7241d521fa25c6d54abc62a86e6284aa89a1362a5a98aa9a49333dd2715293a2a7ecfe3eab)
(br 70
(u 7 10 0xff24ccf2ac44adc8d9097f9561732511b91c24b59facc60860b4d2634c6997469a4ed67f8549276b22a8dbfd562cca909569b047da256f1712610951c6e462fcb50c1b59bc5fa4c0b5b096d72424b58dc8d3e4a491ae44aa2467966448bf23723b3aa56f0325a3fc46d4723348ff3b8c14992d1ff1f12e59a4d561099197cb315228d2a5aa2448c4aae6ae7f89569b056ed1)
(br 52
(br 91
(u 5 8 0x51c6c0ca895193a22ac133d52fb0955c952ab04a97d7213fbaa43155489d21582d3)
(u 6 9 0x892e4a916640cff3d8ff49a8449ca9918fd314a95f84b982a9698a945454a2e46e07252540aac154b15429f18a2ca8fa557224c8d98ec5508975ac369664bbfc36966344654bc8d52ab))
(u 7 10 0x2549d13e4e83ca7c3cadd2ac103cadc59aad0a34c51892b7182393152ab916a4f851bec51ad56e892464992d0bfaba2a305a7555b8d33f4576d2c10c15be24724b4b52d650dfeab25a12ac169ade5245d3f0ba38acc919fe970d14b9129f27e59881afcb544adc2ddfa2fcb538b3e82a9))))
(br 148
(br 70
(br 91
(u 6 10 0x1464587ec7d0946d533f123938af3d637170f54b6121097a86b61113393064e5052d1897ac8e36d109d893ada6c47e831b26f0b5f8c1015a0e1665a25a628e67c6c4f952cb11260a6e4703)
(br 85
(u 5 7 0x2d4458b324a6d54cfc246f58d9399387b2cdfb171ea1eb3993891bd6361754d2a69fce65ad1)
(u 6 9 0x46c3f56a42491c6e7eb32d22d7255f927918a35ac0c5c96a1acff24c5aa05460af81c8cd365891ae4505ea92acc4d96b48c62344b6345eab52e93d254379261965b5531469d15829f)))
(br 64
(u 7 11 0x246a110392a12bf0f61ec40c927e856fa3f48a2cd032ead45489eae4b324b23508c51032ec2d7e146bf1463dabda65f43f4f6451d40c606509ea5d5aa7c26c9bc2e06554a2a4b418d82bd050b27d6a17d07106358b5658b545a25a6b71fa16acb12a16d6b1f05d48952f5358953d53a194690bb0b25e858f5a0915262a47a92454974fd3a8f5514a2c9c3dbf58aab)
(u 7 9 0x2a454cb418666137038b9a2bf117608c15495ed30de7faea4b4ba7ead426c9ba2f0b8186f3463612a510d22a617070832553ec108b5195246d3e896982ec1c895aadc4a93a1757229a5b6ea491721c9743d66ea0bf5224b4968d43c96a6d0c73f4f247ccb5aacc2d4ce196b52ea5d52ab)))
(br 104
(u 5 7 0xb91449722451acc4e4a246d23599392372d44adc2cc9793a362a65aab)
(u 7 11 0x35c8c328eeab19632d6e89116cf14645844a8c8b41845c56be236cf578ff0917baac96a2a7ec6e92b328a454b3be85f2cc89b587bc6e46126bf102b5054a8e3723678b92a4408b54a825c6d0b23e8ab2d52895bc0c599262cc89409157f93746e460be3d96681102103152f8813d967471338abfc5992a244b940953235584f902204955c97ca4acc408b54a8a6c54fd54a256f17)))))

set_option maxHeartbeats 0 in
private theorem b90 : ClosedState 218 (0x1002000040050000000000000000000000, 0x2000000000000000000000101fff400000000000000000000000000) :=
(br 104
(u 7 11 0x5b388fa4191eab1272fa0e4f4859a7113da7c2054d4490d4a60e4bc9f11249cbe8f9193726e3b46c8da1afb2ac4a60e369126b11151d8a7b9fa8c369474441fe8e88cfc4f91f233d81ce7e4f1fc8f44a6c27e890c68f518715587f222a941838a3d3697)
(br 134
(u 5 9 0x1526523c4c87aa7d061d51ec513e7d1020cb59257413a8818e9c451a241d5524f94748d7a9b)
(br 122
(br 99
(u 5 8 0xab12e7b093d352524f11a49079088dd34a3c944cdf68dc467e83)
(u 6 8 0x10a3c8fb49143210ba1cca3a3e6e14244a6e3615e7d55af44fc9e1f53e5553f195293f87141c972251ea911e508834f9151eccf2254611e41aa52e81))
(u 7 11 0x204c7136bd0da408bd20440cdc699371b1f623d96c7a4823e8ebd13e6388f5ec4469bfc858cb3f89f69a067aa1046e57494f86d0ab7d87b95d258e2231508f38cb552c5095b1e92548838cf41c237911e2caa92e2bd32902410a94788d23c9f40d24fa0fa81156c704dd35658888f26e06a9388810da4086d2065690a7c41d06c713e4b8654daf54325))))

set_option maxHeartbeats 0 in
private theorem b91 : ClosedState 218 (0x1402000040010000000000000000000000, 0x2000000000000000000000101fff400040000000000000000000000) :=
(br 104
(u 7 11 0x42c8485cb52925aa8a164b68efb25a94c4c5e491a167b8a31fe8f6d969214a6aa444f70ad908b325e2347a4cac888a331e8e444ff51c509461fd3620cab499b67e234639e48528c3de6e7f598126ffb49b462b1ca3918b4bdc96a861fd27474bc94494b748c949ef113390bc294744490aaf371113fca68654c46b1d379685c98f7d2b67ba8e85cdc4091a4fd2f36ca52731)
(br 99
(u 7 10 0x123129659f73712b8a9231272ba381046592d3cf5a8a344fe6226ef59487b14492cb4929f493a3c9c55946293153e4967f836a624ae2b49888512932d24a4ae927d919311dc98d3cf50531f4db2b49b14568ce3e99209f2f2be8e25e7724af5282a3cad270b)
(br 144
(u 6 8 0x5cc9d5b24a98a6f511434ddeb29262929251a749959492b7314947c92734d7b2bd1949126a1cc5251bd1c51e4a54e630b)
(br 81
(u 6 8 0xc525c94b4c93a92114419f67eb311562d72a992b948933d66ef92524fd274de6233c9fca64a28438a365703)
(br 63
(u 6 9 0x3d9373f131496a64de92bd2a64c51394a6ef9065ca5379889b9b49ba047fded6992c0c496ba26ef79c9534de4e24c73143039f95318aff4a6d249cfb1eeffbd9370b6a053e3d5317cca6af2b)
(u 7 11 0x4552456a0440840cc53f0315a1264bae4c62e4a3d4c7aa63293b92b4c53ef91eabd014d3f2b2623fe4b0340892ae57a2e44b6576f1eb297c8a1ada811434094c9ca62a49142bcd326e92bd1314fc0c5c895ae6de27e6e262811dc56a7e52f9ab96c4a58a2072998881ab4819c64a0f792bfc4ae924fe4b1b24a3e55398955292790e33f95aaef61427cd5446cab95d2415af994cc6ae6d))))))

set_option maxHeartbeats 0 in
private theorem b92 : ClosedState 218 (0x1002000040010000000000000000000000, 0x2000000000000000000000501fff400040000000000000000000000) :=
(br 122
(br 99
(u 6 8 0x22aaf27c3ccbc16d124b92f10b88a7d573721611b4715e93558b5a8e5d13e934bcb450ab61035f928af905339b8971f4a123ce22ad1b41b243f89d0f68d578aca233329241d1d1efb)
(br 63
(u 6 9 0x54bec137337dd4c09b3b952716488accd2b13f54c8df70d12e0a9a5a568d286464948364ca4278765e8fb182c925d520afcce7efb0e228d5a266714db2410d46a140840a853f37)
(br 81
(br 155
(u 5 6 0x17c3b13c2791e67a044fc9e2bf3347aa449d569f)
(u 6 9 0x4a49712db69524ce3649ca124a8d94c8c9489b86a3646d29434c22041c5370d4a491c6c8ac92b24bd5248d2f86bec34491a7d8a11ed127e4e25a9f07199a3d52ab))
(br 153
(br 75
(u 5 7 0x85a7c4fa0c256713baac9087709a3898ece26f5f2bc9bb3e563ec33edaaf8dc4b6daa19267e9b)
(u 6 8 0x27c4f09f509920beab8d9cc50838a6c7c83716d52836484daf48daa426ea686a05f605b38aa49f05117e62770862fa0556af))
(br 144
(u 5 9 0x19e32abc2bd36a10a91c55eab01b867db55f24cfd36549294de4e97)
(u 6 8 0x9d8d99c26e367310b9799e970ee18c859ddf25eabc2bc0ddf268a5e4e40c42e4e6788319f4997a5c2a49f959f2246cf86abeae5b))))))
(br 146
(br 100
(u 6 9 0x19446b1c32aa4599524ac97d7d2363a4c63a8428d66548552e24563cb4638329c553110b3508b32bd262cb3f0dc9fa3695a9645518af1fd3703)
(br 150
(u 7 10 0x7f5ea8499a42ab14225d1e28f214cd57531664ad520caa15ecdc2b6221525d2f6b212b549c4a1b2bfc0718aa8d21ac9710cb55b2c3425c4ba3ea625e1a34c99a5e6e0714bccc1eea69ba8d56d1065478629e4a49f4499c55618b59534328e251e4e62d95421653895454a4e2b616654b95d13a2a4cb6553451d4d68dc51ac7)
(br 145
(u 7 11 0x3fd372861ef3f7f881bde6e346524351b22a7bbfef66d1ee58e7e252a1236064fd2920737b4af67f256a489ba3606207291364a50d95849ca5a3659fa8c5084daa67e1e4b2d561a32c9b23606136a12349faac9fa5da33307d89395a847dd0cfe1e555548288f2ab29268a858a1ec6541c558933db444995d7b93fa3cad1ac7)
(br 105
(u 6 9 0x266795542bcdb03086ccd21579077faa4235723e8ff1fd42bd26228e0e4bcff4bb44888a1534344cb694b8a18a894a4cb7446629f)
(u 7 10 0x23411ab9b4e3c63b2c1c6d24ad3f3c8a8ad33f46c442291dc78204ff3facd961369f24f5348499cac4aea33f88888cfc4a67ea69ec7fa9aacace06a10999e48ed54ee1444ae667923465548234faaf24228666975e94d1036b26e83d649b85791f6f9fc44223335192eff14207db2cfe5656d1d8efb)))))
(br 98
(br 134
(u 6 10 0x1414b44b54612d506aea32bd266512679112429234d9593fd234f89b8e23706d1dcf24534526d3126659234dc27d0b7d329331b4c73c89f1dc49b1e820a22fccc54a8c3ab1e5aab)
(u 7 11 0x4c42faab18e8d95c8c46cb94a656d32369595514246d258e31df2fb14369848e9268a843e66eab2aaa4b4e563e4a4b1c7f8fed17dc744fccf95836863a4d117ccdd560daab13746d46d10995581dd647d51b1df615e6d17224cda3bbe47ca62d127da73d0ae91450957494f8d30a2ab54898cdd2905f28e7b51aada21a2a10ff51bec152689c4a21a28d2f8d13daad8f2d))
(br 138
(br 134
(br 105
(u 5 6 0x97a4c4ac9bbd9fc5794b0ef7b96a8c2bf022827196aca5069333)
(u 6 10 0x246fb0a0b05393282e8d4be959504ba554c9b29947538aa4418499c592b70648fb3266265225062acb6879a4becad875b6b24e29b))
(u 7 11 0x40c1c15af9a88819ccac969964ad723332b22695a0543551a6234a6af4c77d83fe5b0712e1c4b6954938d58efb23a48e232b509131a72b56d248b9a65265a3e6260f95cb245bd428d972d3958893e44fd4950b1df73d22251d11a089598ea130a445025eae6fa282671f6a90d3a0c5e3615ac922e81b4e5331))
(br 170
(br 66
(u 6 10 0x9f1570fea164acc8ba42f93447d8524a630ab47c966b913e59a86571d29290921599377c9532b2a6cdda32d097195f6146835b92b1473d07e4992e0fcc14fccda70d)
(u 7 11 0xc75589f69b2c2e67a2661aaf0fa1f3314351218f214344da16f956cb446921a6aca44c63a435759542092c7578ab3ecd36583445dba84dd27570c2cb56cacab95e65bee3a02b7d1751d59434d124e4e2152c1b28d3123418e29bababc34ef238b2e1a26f31071909f2ad14d90a84af9521dca927da70d07f2eab61dc86a4ce220f5951d234194729a939bb465a65))
(u 7 10 0x569379884e6233768cb449d1769a5a49d1b988d17d89ba842a91aab3ec7cb24978b9579374fb4e573d13d1237c9518eccda70d0c79684ca24b9222d19e94932c96aba7125a99868275a32d11a5b91b2e4ab9391b12b36ae5a73d0657d8795b851cf44992e2253f3369c350b65))))))

set_option maxHeartbeats 0 in
private theorem b93 : ClosedState 218 (0x10020000c0000000000000000000000000, 0x2000000000000000000000101fff400010000000000000000000000) :=
(br 92
(br 69
(u 7 11 0x8ea4a9acac49e6a8ea4a4d6560b64bcae824466eb52ae99a423f61a57d372074b92819d2c49cdc2f93a11b4b57d425b1262d4fa9795b24486c2a7893d5c4fbf49bc866227c9712e4e9424fd5c5ba172113eb595c144c95208f5eaa6662f6ab8de2fccd26224a8a6a85cad2e0ae8da674f192134fd9acbc14e3646d5f998c595cfd5efb)
(u 7 12 0x2069f13e081184b52ea7cb74b09f93857af499c0e4a30a512fe630b3ec12b82c0d3e0814fc144eb245ebed5e10557be488a7c2693abd4b9ec4f81ee065b08d3dabc54a4e6750acc48e0640cf63f5211fa7b16649d3e8189f2cc99c0e4a24e9f8996e96054cce7e630a99fabdf62bc9712f3312f2120a11a1dd5e465f9ee5bc93cdd2e55c46c14fb0e2c912f7d8ec17d922052155e0b6f5796e5693))
(br 80
(br 94
(br 146
(u 5 9 0x1946d0b64b8275365d06d4da3d173313ab2845d959321152b513a7f9323d89326d1e7f)
(u 6 8 0x112b522626d3595c147f9138dc5454d373f91b8a91b9acc41b66e1fe8dd25138a90b1fd6b3d2b62750649c9708f93a2e6ef5))
(br 84
(u 6 9 0x27c931498a88724e4a146870c595a4a938e9a49aa2a0d22ba1c9392b244d66e28e2617ea392a3428311a48ad16b5508a5ad266a13b3514b81ca427f299bc464a81)
(br 89
(u 7 10 0x6d09d92c848d9fe4ecd47f91d2ba90c164e859a41965210a7b21e367fb2446d29276baa491b11b95bfc3f9469d9aa345195e5663628d4d243050b651a3489a469b88d959fea24a52f54c4551a949eb419392b20a97c8616414ff12737907533120f74ba994b85ca4a4a628985b4ae4b1b0b6459465246d3fcde6a81)
(u 7 11 0x13526c40abc95a6a2064e18c714b88157ad44095e93a164d8af08f8285d889027b17e931112056a8b9589b22d1b23c4a51b57a066a9f15e102b511b3789d41abcf61927f07f16e56bf4988ecac57846e6b412357e5aa054620c8d902af106a5881578834fad51703))))
(br 84
(u 7 11 0x1350c93a8bf0711d662c99a9135262a11195a8d6aad052622a35a89995e937db143065a5f87126e0caaf38a2c9f9371f27199a4df6071a0aca751413acd489c55920e3032f56b0d25a7d9554b57e2064ae22a305ea04fa38a2d6a194ad10340a227d1332a6a381937889c592149b8929b0a051b25)
(br 96
(u 6 9 0x20a8911622d3a1f664a2d36b71ea31652316360bd4d932fb132c986abc25c4ddf2c94d881afc4fa5cc949ab427d2e1129f11140cf59aa057e10340ab5922068912b81b151aa3)
(br 76
(u 6 10 0x57a5c0e28b46d6e0f30d57bec08b530ea7ad061a1f55e1dd03568f52bd7ac916e1fc971ed5a19228a046291a9f51afc4f8bd0af56912813d888af47aa05061297aa0cc5020a0e42408f538a2516b5)
(u 7 8 0x18abf15efb0ad9b8ad948f5139584a3314ec14242f557857bd60a5f84d9bcfb0fe4ae0651afd5a81040d6a719283da6cb50af4d87d5ba761a2bc579468d059a0546b57a87115e810939ed270322222b0d388a315e9b21a9ba4d02f910e25aa324a38abd3621a7f07b40a1aaf49acd5ac9))))))

set_option maxHeartbeats 0 in
private theorem b94 : ClosedState 218 (0x100a000040000000000000000000000000, 0x2000000000000000000000101fff480010000000000000000000000) :=
(br 85
(br 80
(u 7 12 0x12913d4a67e6d17eb32269a9139f86d2fc8f95c5483aa61b44460ebd2ce92325134c47e88d63c967e12546ca4468d31d24abd22ac90db059590720f494f44c91b312d27ea664dd2363c966a610b33392b2d9079989a944b363a744c8829742da6636cd53e445520a31524707222829b58ec5)
(br 92
(u 6 9 0x17a215f23e4e35127a868b595d04498f9308af21a7ca4ca33110a6597a1f2fd3093d43495d85414c4ea082da5579596c579667cbf526811072ce9211a7eaf44966ea99f9f311)
(u 7 12 0x5067a98d5c922d9fa9510a3a93a49ab48687ec4c499c55a4547549c49b4c9e92d98c2d2ac918a4c52a071b0a8298a5656254ad2667eb15f21f465ab44c4ea30a54658eec56389b28250662fd28298a0e7cb161a99222111338e24cb1c4dceafd988186229523a889c64a2aa651c438d4415d927ccc43a8c23f4ca1452a3e51538d061a144991413893565be441e6a505f24b5379fc458aa9)))
(br 79
(br 136
(u 5 8 0x12325b13216adcc450d3f96a0a26e47251f24b61656e625ac9ac2c9aa7e1363de250b81d6e4b37)
(br 80
(u 7 9 0x2532d48c9a9271363dc8e0a55d0b94cc42f6829489bc2c9ba2c7b9ac4c91ab24fe3a184c58289fd94498ff03949293fc26e07379ac943f68213149a3449606456ae8194881102204378724a3fe9249cfd9b9a5538e8b7aaf292ceff54cad8368e655316d3379a83d936611fa4dcb9aba4c269fc3db160b2b)
(u 7 10 0x4346115b3115a81086d05312e88156aa44155a0b5869468215f2315a57cd66216b032bd02990c546886af48eab5a655c4761b4905baba67035f84dd5b3182b0424685ab840a34f9416923e5059693749d1348c4293b255eb441272b46895a16935f9035a8919273108d252fd49cae0ab9)))
(br 100
(u 7 12 0x48eb67b26a25b55569724d67b13166126bf2bc2a53530894cdcfeb30934a95e5e85f24c2f92a7f59cf54226b551820beb350cf55a252fd454a09433d5ccac5f8bf598a918e94accfe4e83d92945abc40acc23cf642d16c756885415155c856952c7106256a149afc4a4fe1fd16b34acc444ca5cbe2a94845db45abf4d3282988af60cd6570d)
(br 94
(br 80
(u 6 9 0xb511da4c55352464f54996c4c456c26888b26c82a24135027f9fc1566a82a2a93a484ca04ff1699aa2a939ecac4d93a2cd1526f3f137234989d116c73fc859618ecdcff25)
(u 5 7 0x18244cf454c942057e0dda62056b0d13627442a5d66d111a2757e699414960ab9))
(br 90
(u 5 6 0xa124741196a92464f60e41d2392c0c494f645b1c4a5374088925e830d)
(u 6 9 0x31c69885a0c9b5faa42fcf218f1196840cac658bf8198f3182ab44b8638970b21a9b24a429ed7e2468198f31056cc4b97c98f2b82abc5f857ccc57912499b454d295797e7f818cb22d8ea1))))))

set_option maxHeartbeats 0 in
private theorem b95 : ClosedState 218 (0x3002000040000000000000000000000000, 0x2000000000000000000000109fff480010000000000000000000000) :=
(br 155
(br 99
(u 6 9 0x932627caac2f516498b315a992f6de7f1564b5253d4de3d6362fa64c4eaf2f1665582da673922526bf142226b62847b2269a55c2e95af57c854e4f8f10249a6a2d15388a1e629f)
(br 129
(u 6 9 0x6f1661f2b70c992acede0b53da6ebe7f05d226d29996abf1ea98a4a182732e4811b92b494b4a6731aa9254c4f20a19ed5d6f494205f2f52d299cc6529f)
(br 79
(u 7 10 0x1a6b724a69a3735127499319ae3c3fa66305254c5a6cb24e5a85362f3199cb41f36f948b58d8ab16c5592efd2d4219fe4e2047cdad5999bd416c971f28b9387cb4c5366a4cd6b7cc9c5366b1b7a84b850b04f945c9c0a1949cd82d395d5ca8ade1832bab8a12d462b4c3d4ea971427f93862cd6363452b3e66711)
(u 6 10 0x22e4e1353e64e99a2e9e6f09769855bd6372f12b4b89369afc2fcb52b4257774cadda610cb31176f57e4e0f5609557ccae667f))))
(br 99
(u 7 11 0x2674344c968af649435fcc44e533af941b7cac3789326292aac658ad2f516499febe54c37d5c7c92b5cc4b98d7d5e226ab0f91ed564bcb489a5698c153f271164985f1ad56494bd264459275f3f86496c4c5926f262ab5782bd327b0662cd3aab0c9388ba4c532935fd1c4e9261a3134965a1259ad4492a63470b92ad274d8297b0adb08a19ec4c95bd49387a8b487b1cc6832f)
(br 87
(br 152
(br 187
(u 5 9 0x99ca5f24ce06252f940c8240ce74f2425593340ec24b6a7470936999317)
(u 6 11 0x15f20a9a921a5890a6b4bbf8326faa992b5f55311ae464926abafc9c93a365a4c0c86972f2061137fa9849b2481a436154d73470a9a76be242c9978a9ae6d33262e09369ae68e4b))
(br 146
(u 4 5 0x1214ea5c3252995c549493a2e526b3)
(u 7 10 0x4a5f32709532ee646eb71722f4322e8da520f2ab46c205f3291692f4a6ef4f25e22e4efb27a4d4a9a533d8b8b52c29ecbeae3e4225f290882be55b6126b550c95c94b94cf64f131120a1aa8fb7adbc3e4b64bd853a2af2f0f969d3e521431504aa4c757a98af9558c51f61cda641515559d412c7b4c93e5ba247ea4245c67d034f51e661f2d329e97bec7c98305aba4d732b)))
(br 63
(u 6 10 0x24f6f09f93d7c49cde7d9a74f133a784ae0a7dd3c5ed7e4e53ea60d1959ea92ccc346567a9152ce4b27b7a74a1a62999a614b89a637f5be4e2cd314cc95b4e9f29)
(br 79
(br 147
(u 5 10 0x16c5a94f095a4d735f2274b82875315568b282112512567d12b5ca4e0a96a5c94a3631556d3)
(u 6 9 0x11b263030cb95b4c8d892d2d2e46c95ca5a72f1051ce361721b925b789ebf2622e657058191b09532e532b49411216e1c6e27cc5a74f))
(u 7 11 0xc92421dc8b93a2eab0b36484590cb35b91b14d93a668b1ead355d3c4d80b32fa4d2eb91164ba757a12eb327425d6693648b9344f50e63252e5f08bb24b37a9bc16eae9089799a749886f7cb142cd2b4b88b1669734cde24e99a2c4596695a5cbe9355cbc274932668dd1d2e172936984ed3e06bf))))))

set_option maxHeartbeats 0 in
private theorem b96 : ClosedState 218 (0x1002000044000000000000000000000000, 0x2000000000000000000002109fff480010000000000000000000000) :=
(br 76
(br 99
(br 80
(u 4 6 0x55c88a6b4112a9a8bf232c638c1ca4a6a89)
(u 6 9 0x40ccb091a4b5b8290520a5a91b35a89c448ce210d38d24ee02ac8d5651498ad415974117e32c9355cc417e95946461c60e2acfb7c8414ad21dbc7f24c569565ad1cf711))
(br 124
(u 5 8 0x459a6fd098d04fb45898aada73317e54893c14bf3ed6e7f17e2acbf288832acbf8287aaad1aa3)
(br 79
(u 6 11 0x16a60dbc4f488ca42d6067ae0d466b0d35a91b04e91a227b0f6ab156570c19a827c0e463d49fcde226b51d6c0771b08920d7e559ad46224c14581ae46512465f304e7330d6829a65a844ab5427f)
(u 7 12 0x1470534c60afc4c4c15fc345a8ab0f683ad62e05f98a0eab2d61a8b0bf51a0e1379aa5aa39891b051a096a0e34196a8e1a1470707f509ecc114617ea32d68e999c45b8a14456a87222448d3918a160cde560b5c79145a9c454c8d9488d54e6b3781a543f85463a714c4a9a3b118386f34c51afd82a9))))
(br 85
(br 104
(u 7 11 0x1c8d25f0727b24a510839a4398da2c86d34a851b2915b25b33918a183c7450925368a1988a10fa8d1ec509b6470502f9851a4ac8ed264651c4f92d46cce0e152509747520e254f64dcda690a22d4a32f8a33d93d36a367f111268893a0f2934452a4e424e927a9c4999379ec451af9)
(u 7 11 0x4cd1a8b11146a543e91146a7c1452a428511c499c451af90388ea518e8289c46d20e752465062a4b60e69889411fb310cb91896144de0d698ccd26710b2cc57d32935a0c45f2a904ae2ac70218ae6d4f86d6386d54c44ba22ac72464ae2a56e0f1d22e95a4612b2b4d60e0daa910ec705e8b9fc44d21461ec6d95a5436a7c20f35288a38bc572f93315c9336b1d1aa1))
(br 79
(br 80
(u 6 8 0x1b415c93948c7ad846e66852464ce6e6d8897491a0e0bb1b07665ab65644d252b72b828932b67b15acb20a8b13721843ada671b889a426ce622d723042b9755e8d)
(u 7 9 0x14117e468c22bca3311f234c3a8da28ad622a905b498234a33111b1182891c456ab920a6982e889348399ad1aa35f8889a4348f61eb3328c8c8e92d88c1d6ad10e65c95e16c4a65a6b518398b7031f20c26b46a8d7e2a44aceaad6992b2261728d95ca434d5a0ba891268d51d6e0ac1))
(u 6 8 0x2891b052824ebec81afc7d8f982ae4435f641881a6c4aa8d7e28d031dc8b094bfd469546b040de47a2c2251e5fc0d3608d1a56b3f25615e528684fcae8d8dafd46d1))))

set_option maxHeartbeats 0 in
private theorem b97 : ClosedState 218 (0x1002000040000000000000000000000000, 0x2000000000000000000002109fff484010000000000000000000000) :=
(br 138
(br 63
(u 7 11 0x611c47a95a4aa044352a2fd3ac12564456a5f8ff1f30d7daa4222b554895d5d3348c7fb4c56c158226a692348131cff50a7c30889434f5548f53fc69c358240c63c8a2dcaca0cfc49d032673fb0a744ac8f4590524b2365b1cff50af49ea4a15a505654acc481c9427f5b81a2e12a8d95bd652495fe152f51669512b3dab47d88d95a858e1177cacac1133a38f73126229e955fc5a95a4cd535b38d061ac9)
(br 73
(br 99
(u 6 9 0x284658bd0deab05ab92ac9c26aa1255927101c55ef52559217f2b12b289fe5faad4222c1ed932b5ca345092b91816d1f2b64830a547f8dea12269f9c556a9)
(br 81
(u 6 9 0xff2347d85ccfe56bf1025484bab48911a30a558206b4ad6ebf5ca7c5852a549420a2f9152751412285bcfdf2815caac2047ce2d7245d030d397cae5215a712dcd32a61ac9)
(br 153
(u 7 11 0x1495ba041c5565b90d56b242756e16e9ac355e34cc956b042b47f91eb72f5a60ef0d648951924ad5e715589fabc4fd5e8f3fdf6a917e6495632c4edbc9f93a34d1f613fd7aa127e81845d7b7d4a6622ceadd061a1fe07140abe9e8b4fdf615efb0794797e0814795a5b1c55ed332656b9)
(u 7 10 0x2b44366238b24408ff5ea842051a102715781176f97cada68191d4d4f92df4993ae417d561925f938548e63719e0621a7faa47fe1c7f8a9cfd2c285566769898b242fe062f5a6a1b49b413f5fcace61cc4f8e246d2d2e20486b242bdf6a908b55a84da234a904fd3e5703226545434d47cd1e5626b2b97abc27d2e3e4b7ac32b57c9cb757))))
(br 68
(u 7 10 0x11ac1284939424acf546c8c4086b46afc2865698c142fd693695b5193525686ca4f999b4c4085f92d4150646a8d822828104b8d9f635a3552205570d6a3a8c505f7337cadc4f4f543444d0db0986821749cae6620baa9408352929ece45067a7ad341f692094359ed854225ca38d65b0af7d89769ccd82bd)
(u 7 11 0x166574696eaf262959f24ac7abe467458958876f51d5f270ce51c6b4b8af1925596e57c59a56af17d1c25e4e8da066b2dd5c27c712345ea6d2e2dc49d7a4fa5c418c94dabc3b9968b1b856a6c468a14daf45491750aac2ad5e818c945adc2fd529f2dccc2855617ec12e56e0958d8af86a6c4aadc8d64a8c5c8bd509923884d55623d7aa14684f992831064e525338ba38aad52c7))))
(br 148
(br 73
(br 122
(br 159
(u 5 7 0xad344a928448d1a5fadc25d5e1ed7e990fda5ab626efd5b656c9)
(u 6 10 0x4cd04f957cac13f631474b4ce474f13e5be562fe07371636395b81a662fcafa5c5c156c7b1941998d3192fda5cbc5b506316ab0aba7dad4b4a96f26b4f9b99727))
(br 146
(u 6 9 0x12f16f67b2b44b2c3408db2d3e473504fd6c5fd2e6f0326ea5ad252d6626f0352e472b1922cb2b2d251c0e0a2851113f039b8266ca691ec285029f2962bc6d95a36473f)
(br 152
(u 6 10 0x97d054b434fd21b6524f550c9143893d9f21d43a8b53e284890d53d29e3ad542d727a7a7e168969546cd49587ca6b4f9187cd5e261655b67f6b1f29ad2e4f05)
(u 7 11 0x34555127aa9274acf42e42b6aed17cc140cb11d8d27b69273dcd434e7a0fda5cf434e7b654a9430f912ac169c76aa2462aeaac8f369f247653e66a0f9ab9210be65bf6c2ad1fa4d6aa55d1127f21b6ae455d3e2b4b95bb460b2b1320ad699d6aa192c11a7552da34d83654a84f969556a2810ead10c94ab066b0d))))
(u 7 10 0x105166829fc5faa45c9a27aa3415b052fcfe2fd522e51a9921a5687fa8ca091abf8183f91aa326d421027b2349b2a55ec905f1bd4231dea05fa05ead118ea146897a5c4cd02af4d865ccc4cc842866a48e4a7ab1d52ab046b244aafd058184aaad5e65890aa455a65eab7))
(br 146
(u 6 9 0x5342f51a5b93f9a91d0a9b2b24b69ff3511a4d8febd28c8c2dc6892750d35595e8a6c0c136bd254a3656492313290942fb2cac99ac1c8e846cd5321432d648a108a284caa926c68a357a97)
(br 122
(u 5 8 0x24e8692740a642ad1a12e44d04c14ccd40e2af55be49b97d51d357d9394d6462347f26e82bd)
(u 7 12 0x8b94193af4c912364931345f32d4742a4710e299868326427c8b95e9a33d0ab2fd6f0d4287d956f910a3ed82bd05142982c94ad9407586a66824849512b2d2830d6485bc844b89560cac5496f0d8ed543e44ca267a14497226aa3442cb217dcf44f8d146d560e3042855a5053260cf4838bf60d54d1958266ab5125ad117e64b041f8811c4e6324bf60d061b35)))))

set_option maxHeartbeats 0 in
private theorem b98 : ClosedState 218 (0x32000040000000000000000000000000, 0x2000000000000000000001101fff400000000000000000000000000) :=
(br 138
(br 159
(br 92
(u 6 10 0xcb2c23269a38af4b0a93112422bab657c579999eaf0a4ccd211c93329895db490d56fa11a64d2460d568a4cd35868918934509767ccc32c8455a8ec293)
(u 7 10 0x31493bd444e7262899ac5ea0e25891140b15577d1337aa7a314f516264ab58e524ad266c555dbc15e8160a224467a2bc44502ab2958a102af07164aa5eb4508f588a3ac458ccc2428f58c8dea08d52b1c9d0e224d6215e7140aad8a2ad1332d5b6125a161a39c4959587f1474715e31535545469391856867ab6ff4128e58e829ad86670d))
(br 147
(br 87
(u 6 8 0x1264495b610f54a8b0a25732b18a7a96b23d734f18256cf4584aa2c4148af6f24ee64b8713050349)
(u 5 8 0x1490b72ad1663d3c5b8499eb6f4e98e7f1615ca7a2e6924f4162c7bfd0c5598f4f16158d25ea8f))
(br 167
(br 99
(u 3 4 0x48c1fd162055f33)
(u 6 9 0x16e634ac4d96e32c9b21a5cade8e61cc14085bb266f56a2c4b62e2dc7f2fe56204c11fc8f99b4c4b62e24c5bdbcb4a8b4b0ad255492e5275795860ab411eb9526562e54945a0666af))
(br 139
(u 5 6 0x5bc8f2fc3f8b95fb4c91adea5b1c1036f959494852d16d9ccae96af)
(u 6 9 0x18ebf48c05fb6a4ede192632957e25aa3a582dcb9b7a3c5cafda72b2aab089532d49312bda868fb789b1064a9fc9d9ea8faf8932569b286970b954a2d9f33)))))
(br 147
(u 6 9 0x1eb2112d44c89c168e1076d5251744e7ab10af898a8c5e3a0af89a3b5182b141ea8ba7811d3953d16ab97849a9eb731cfe44c1dec29d1ea62aac44d163db1c24ed61136189ae55f0b)
(br 144
(u 6 9 0x1fd5f22eaf1ea12ec7a193669cfc9e89f995ea286f51357aa760f3320e4fd1620a88cfd2e20a89cfcaac1d5ecf1a6a189eabe6626296a7aaf50c2be7b4b8b93120a268c615795916afaaae65f0b)
(u 4 6 0x434214a52233386ac42762e4ac57c5e1b0b))))

set_option maxHeartbeats 0 in
private theorem b99 : ClosedState 218 (0x12000140000000000000000000000000, 0x2000000000000000000001121fff400000000000000000000000000) :=
(br 123
(br 130
(u 5 8 0x2075198ca496a5610a9f0932153fa398c8c546769694b5149bcb6570d1164ad661227ecdd371f)
(u 6 9 0x27d670705b4fc4c27e8b1113589a221370d96a5c0f6b18690d4d8445624ad7b0d4fb4c598c12462565abd2e53e444aa91146cf4227691e91146cd44a4cb0d2162661a27a7f88cb54abf))
(br 129
(br 95
(u 5 7 0xa522e9325626e9b5b888cc52b52b1414a5bca66e8bc2c28c9395a164a49d12dadcdd371f)
(u 6 9 0x4d98e1c5474558a3c28e564a5371f25611eb1316464c5298580e69b9b9728d1366f8fc141fd622c56ed3))
(br 147
(u 7 11 0x35a764da8c89a5a9704fcae2e316222520b69320e6e9f85b4c6287aac489a4e5207ecdcb94fa2c1966e5bd4f949fc45926c785885ca426b5113f5d408b5a2ccb37045a4d2eb98fc144e8932273d223335888bbd445c444fcbe37838a8d1e9362848a5e4fb1c534de2b53e8b858b12829689382a8c4e8389bd2659488ce49f5050562a2e3eab)
(br 126
(u 5 7 0x26546bf11345d262673788aac222ab6391713e55cada70b13f498a36297e09798cfe0b1f)
(u 6 8 0x14b0d17e29486af6669d122434fe13786af53e558bf07f9ba7d6f0b22e2247d958ab839050e2a526e41a165455513f7199a161ab1)))))

set_option maxHeartbeats 0 in
private theorem b100 : ClosedState 218 (0x10000000012000040000000000000000000000000, 0x2000000000000000000001121fff500000000000000000000000000) :=
(br 134
(br 123
(u 7 10 0xc928aab20a698b32bd920ea62a3c0a5728512b179c5568b0c95788aaf44ab255234cbf4f87eaa4c510ab90b6489fa9507753c7eae9c5566f10534c3dafd3e41495afcd35e8b326aaf2aa9a92aa964838d84a98ef3923f111522fd22fd559f42be0a42c931ec9b5f89131c95bf55699)
(u 7 13 0x3052942c2bd174ac4bceaab1376395ebf040a555ed38599e1469934c5795a11675548638bd334caad8afd07ecbca28ff4b0c92ad0238d5d5e4bd8e1fb2f699230a99da16bf13a15e8124526ab0bd27e5ed33e842c9355885d545cd3d932f27f1f45842d8e57b249caac5ce5ed38b91f48c2f65ed32b67e883255821366f11f38a2d5ac90b3ab72fb18717aaae6715))
(br 122
(br 138
(u 6 10 0xbd102b746c8c4e89498e7d1bd221469f2dd02bf09d5e88913a815bb4c2bcad63b24126953881f52a933141d47dada750229e7152522ab)
(u 7 11 0x4eaae2e1272b33c9fc7e0b2107116da9a52834de3e2964e98aab8b8ab33c26556c58889d31c5b4e247d4f418b79bc140afb5cd50263b2427499a055ed312224481948955fd373caae17270ad2dc990bf8ba4e52678adcdc5fca48285ea6d7e9d8f82bd3a4b53164a0b2713a9bc7c2656e699375fca61703))
(br 152
(br 98
(u 5 8 0x55c4c264b9a2c440f2ab9ea0a4f6ba222aba2c9c9da4e2b4bf132ab898286399d5524caae22fd)
(u 7 11 0x2272758493ca481aeb3522285a0644cb2c45ef45216276a63dd1742e8b2d088aae16fd23e1bc995f99219242e6a2531382dd4a9cb64e20b0b7eab496a0a415453f45fbde264b62e0c793dd493bf48196540e4f45127a298f2d85a2447e6a47e0a22f0ba2889a1642e6a1232982dd485d164e5d50522285d15eeb9))
(br 137
(u 7 11 0x1439a89fdfd5b552961570babcf425ec75699e27f2b62bf44a6962e54932224c8f9f66b3d6491f2168fae48faf2c582822e3e93172173659ec2c1028ba693d3eb15572712f52c24e5e8fd5d5e216bdcbd8e20a64d2d0b2ae4e234569615cc143da16bf12631d8aab3e8b0ae4ad0ad5cb242af8b8faad171515e0fd55cf52a24e91c55722fc5fa7a95aad8af7)
(u 7 11 0x45d119ea54416526785fc0cb0c9e16ad14548434ed735858cf888b5ac32710bb6c860ab902ad5f278584a556fd8b8fd88b1485a068a91512e2db035f89d649273dd573d4a93d16155c542fc9ab26db031378289d6488b55c9d5a1375b60b2702da055715628aac8418aab93927858b0b244cafe07351578181cdb4abd864e24e9fdb64305037dbe766583ecfcc53dd5662d6115ac90772b6d6ab45c55731f)))))

set_option maxHeartbeats 0 in
private theorem b101 : ClosedState 218 (0x12000040000000000000000000000000, 0x2000000000000010000001121fff500000000000000000000000000) :=
(br 139
(br 105
(u 7 10 0x2567b2109d2567b2d22a1035125ab109327582959e8526faaabf42ae931562862bf45351157c55732b1534a67a10bafc9c132c5aac0e8a26e9d14585a565b310a52be160c1529e58a5442e989388cb9cac4a2a9ec18a9371832917360c544ce626093148c2c1c53644899d5435d15153eac65b0d)
(br 100
(br 138
(u 6 8 0x15645ae4569732b0932c6de17cad881a49c43048a45a568a1c55b5258ef513926771489594e549589391164dd25830d)
(u 5 7 0x359034d855c9e7a1eb2740e66b11fa4b6071f1ea28b55819fa5153d909030af98c9e5b0b))
(br 95
(u 7 9 0x3f4c54548f8556b71f908f58acfc45521aa9314565a1329b2ae7e21721a5abc13d44e970b908f58ab1c7a83153ea314663a4d4b35894bd5311378fa629385898d14a48a2d6d2d263554aca4262c5ad87f85cdd3703)
(br 85
(u 6 8 0x274b111f4993d0cb1162bf45893f31c1c4aa1c502af8a93d27b313d64f2327a256622c5ea244b18a858bd485cc64f2d)
(u 5 7 0x2c5eb291eb2d1519ea5a18acb2fea7d6e8b311297ac9c163750af88d15eb15)))))
(br 153
(br 105
(u 7 12 0x15657bd64f314ac6283291ac598847b15eb1112a5c855b14a4ae4c24f4aab1453eaab93e8a92bc4eaf4485115494f40aadeb1511152d239393d2fab4bd6422ad2996c1c53e562923ec8caa955b389da06b72f0f5608d62936140d3e2a127290a9afa9e13ea794f4fd36a92d24feaa93308b945c748ea9f2b7b8a917a5ba44858ae8d63b0fa4949852964714eb0420cca3895d0fe6b3eac65b0d)
(br 100
(br 69
(u 5 8 0x13548498a430b2be27b1f4c4b2bd66f1123e7ac5485a6a2ab1f7e85c52aa4b062b0d)
(u 6 8 0x23e90a2ab913788a06304c78abd4498c18a8a37ec3442d5e1526b42d26244bd21b154d8af18e932744b6228fbdd566f15e42c7ec35262b4f543536126589ef11435567d))
(u 7 11 0x98c342760e4c617211ea292c186c544d89f3e8a59accb4c84d8a2a6def0723e7a8932a4a7a3e610d6659369998c0c2f43eac5eb1546c8c9e8a2bde627a87ba7cc783a1a53c13a57a7cfaf513e9fc7e2a4c52918a85ad67ec340f3654754593822e3e93315fa28b312ca27d8b1f7bc466e41d0b1318884d9534f09188cc61af712258c565aab)))
(br 76
(br 181
(br 150
(u 5 8 0x11f1eb0510b41926bf21620aad2566247d0b7ac9c9e8972fcab86bdc989ead3)
(br 147
(u 6 7 0x47d1109b469134455723051b16222bc9f85b4c585722a37923f61629394a5ea1571f42c4495762a94859518f92e6305)
(u 7 10 0x44c868d362a172b26e2635709398cfe0b1f18a8f91f11f35a168311f9185cc7eaa935f862c75a625323474274b99a89d2e6622452b17e42cf55bd5e531f82c0c7e83f6231f86a2658c8ed2d7e4a52b6984de931d2933520e8993788cf6462771d0af15e465263b2b2921fab9948c59ac7c9493526b518f93995c360af7)))
(br 167
(br 105
(u 4 4 0x10517241d8b1d1727e8915164f0b)
(u 6 9 0x23e62c0c44486cb5eeab10d42dee42c35a169326e06bf05cabe3e1731f81885cdc2adea832c298ae64e2632903da5731bec74a498a4a553989731f0de4197e4c55155c35ef05))
(br 130
(u 5 7 0x2c2838ab5fc7c93a2655c9a9039493e3ec525255e3f0d24262a1640d2d4863ef5)
(u 6 9 0xd32fa939fa1eeab918c518af70914dc0d7e314f5699e43f503075a2bdd72247272470362a3425c858f783aad5a42dea2961b2d))))
(br 69
(br 167
(u 7 12 0x37c2c23c6f86bdc48cb486820d3f2785855bd45ba8e40cae2ad3145988f786893c2c4b662f7889035552d8f8545115ccaca298ef51830d8ab243891f98830d4493885ce551148bd30cc51207157b1493ab42ad393f58a56d444de4f3140865a6ec523ef54358226286cdc8ad2522205312448fc0c2ae9f8fbf447ec21268fa4663272c25243f503611a6c195c557305)
(u 6 9 0x122ab2623dcc58392f86b4c42e6286b245ca267a8f786c148e87ac9e1686849aae2737127b5a1a858ab96885c0c7bc359224e96a42f50a5b090349d82c50ca25290996c283ae60b1f))
(u 7 10 0x21b556492982c7c9182e593358fc0c43652414326aa15f8182c3656156436aac94163ef709ab24d3859238887aca47ace60b271038fa222c551444d386cb4919035f94569882ae44152d7b95eab8f8bf246d38695740c46c1407e47c15ee16d4557aac24cbd102ab7b8a2aad5ebf123173554168a7eb4e5715)))))

set_option maxHeartbeats 0 in
private theorem b102 : ClosedState 218 (0x42000040000000000000000000000000, 0x2000000000000000000001111fff400000000000000000000000000) :=
(br 100
(br 160
(br 138
(u 7 10 0x14926a909554f5422374956c4c56d0256d7a49cb2856a0491baca692f504152502568ff388bd508ad20671678ad28a639c4a149c944889120848de448904ca20417e92899d55a154b51669112fb9824c7eb3a7aa419455b2a6a4bceaad3892f4cc51a0c308af3795919d175ad6c49c4c8da529088b9a45799d25130d)
(u 7 11 0x897aa4b170917ac3426aa18992b1666507716b3f4b849a4566609f43055e8986bdc435ea3d47aa4a97089869ea28450a4e4ab3b48f528e486be24e5e971267b9033f84b9d49357acc4d67a4a5ea2cd3d13257d5e1a89adc2c16713569117a91324e81c2c40cfa56c6e4a11206289196aa0ce895ac84205eb290399fc9426ce22a4fa2cd5a2bc4d8a6bd44c6e1acf))
(br 144
(u 7 11 0xa110db29a4435f6929ec8994786863cf4ad28f0d18e86c94ff0b04cd25b29a48bcbe3e292ad125b2a5ea10ca48892cbd02b98a90d10d56d849498ea1169929662062ab985a4c9b8af7d845a6e7da94ca30eb521b3310a4150325152fb5684ba0491116995cb3c42d2b47d7242c85d65298690b1534beaa9bc7c2ab2f42efa4dc3a8cb55b2c36660b9459362e6171f8b88b165348f71517286c2df689)
(br 136
(br 134
(u 5 8 0xd31f08b15c69af96554e6ef711f4a6cacf13d4e52baf899979abcf5395166f0b)
(u 6 10 0x8fbdc348f646a4c2ccfe1b431d4b3549cf4308ea5949fab6759aa522275f0c71b70a9acde7a22b2b02d6cab32bc7e92ad08bacc8b88b959f7154999eb903eed33518e7f858fb217374999ef5))
(br 148
(u 6 11 0x4947aa4b03434a4828692b38f881b3e4b05115a489fd3d7f2168bd6c8ad25ea455611ee56d1549b02b0a44a4b061a5846791749d464b4b27e8188b25e938b85ca4ca147c40ea3253d6163061b37)
(br 80
(u 5 8 0x63c2c63c542a3178f8a513d45ace1608b5997ab924ac78aa4c216c757917599553d57a89)
(u 6 10 0x47d0d067ad6268ba2a7a831cbd85a4ccf92d44a497224a718a889b0889a2e45cfb8aae48abd442d2667c96a28122e868a89c47d1c8933dc44ee2cf268b8c34a5bd424ea2b98a85a94ab0c351291))))))
(br 136
(br 125
(u 6 10 0x2dc2a66a908a99f89fae6568ba4c95a6e10d3a92b49abe9f0b27e8e8d1436662674f5bc4a94fa4afcaf4fe56c5045c866626c2aeb726e6e8b8d93112e998979bc84bd92e153414d8b93dc6e7ecf)
(br 160
(u 7 10 0x29268895d24ab509a498ab212abfa48455025e9fc5ea4d421353d27a932d2751314fbdda2790bd18a9f03ac6cfacf5f867a574919f0d5a89712aa4a7f1555aa4ad9824f49315e5f9d6623450d13d5fcc5ee4352b1a65597e27eab2fcbf310ff5fb058a27a8dc341eca38dafd9e99)
(br 130
(u 6 9 0x47d2667ae44ad72252a4a84938c59589f2f63eb945d3ca49ee6284fb14cf5cad42f5317b8810f61ed4b4962a641d53e49d3fb2931133496282e5494fc7deed1)
(br 155
(br 98
(u 6 10 0x19468894a62991a36928852aa4cabf0a9344ca346d2ab0f61a2651b41ee7e3458269262814f88b528d12627b2942c9a24ab0532a113e2e47ba7c61c4ade656999f80f69f4cc359eb5)
(u 7 11 0x16b9fccc2ad162d6cdaae7ed10ab999a717057b2895a869e12b753d5659993f2acd3133959eaa18bca49a89f2fe562fe062a4254f24696a99055d64f24c952d13a824e573334ca98f595a6aa112e52966b53fc2c8fa1aa78328bf3cc36660b3a4c7d0d5a8509263aa641829b8fa369f68bdc2376b4c88dcfc8da7e662b4f50ad4fc3486aa48986986ae56acf))
(u 6 8 0x5248ba72a10859ec979cb44bca924193138a645598a0ee45a2f1f22b2b49ae424c52ad517509313d53204dad8c5a4c7da369)))))
(br 104
(br 98
(u 6 8 0xf73f0a189a37310bf86b04524d24085aa256e1ed564fcc10772857e69cc5331d23a0ab4ccfc4cb0424d6e89a08638770baa1a98930baa19ba666305)
(br 123
(u 5 8 0x11311b44d1b352368fc14a0a0a99059c163e89a4a44d2513e5ac368224a8fafe72bd)
(br 133
(u 6 10 0x60d04416b2548bf2ad3331166263374356e13f31167395e8c14c9fc40cc759839a1b41608416d2ac9e4a91039ba641ba4e63ae662930bf4d9321a63fd3d1f206bf5b8bf0b945a370511b5eb4d3e89)
(br 68
(u 6 8 0x8da5451ae41cd362f542136bd5acdc13f594d57ad31379f8a692fadc6e6a25c9b2dc2dcae5ca649b88b5ca7e425149dcdc5190eabae66305)
(u 5 6 0xa340c4fd573717a9a8c14e5318eb4c4c9655c8992e66227e6d2cc69951173659fa5e9305)))))
(br 96
(br 148
(u 6 11 0x4aa64a517d234a1a4a622661a2851f22f039b8990de4ccc50da0afc8189f09fa4c5c4fa2c4a972999588b45c24eba4ca2f698f856a7c1e6fa45ed2a586b4c4c827d7361266561352ce9e8b2666305)
(u 7 11 0x2fcd3414aa8d38ba2489a1a5cc545ca1b0b0a0a657e434a4c6c49854a5d0252cfc5652f377db3c46d125485eb4cbf0a55f9a66f999410933c97244b4c2051226e8915940ae69f054591d29420512bd14a2257b0b242868792a455d5e895eb3df64d42f6368692143616fb1454dcb9859598db4ca085052a50cd4ae5061a4d572bf159315025cc153331))
(br 92
(br 152
(br 130
(u 5 8 0x49c7ba171d47c142bd2889f40c5447cbd44885a269e991262261667bec33ef242d3f9498b25)
(u 6 8 0x34c7dcd46986524df71d0fb8a9124de5222cfb9aa34999f61164adf70b0a16991d7dc55261162255efb67af4ac937948bca5244a54c58e90b21650a4c7db3e6a99))
(u 7 11 0x204bd17a4cc2c2aab54c8d35ea0b1f0d35e9258284bbed0585882a0440af62a9301ed54657d822e6a995a82bd16fb82b3c4488d22e815593224cd309f62ad42acb540c3450823a06c22d6a325a5816a61a88b59094299125499428d156161b4c94c55088933d6a819b859d852113f4f89313f4f45862a7d6a485332b256126b333ec22cd034889350c960b29))
(br 103
(u 5 5 0xaaa831b11b51916b513f57926224950895ec3516fb)
(u 6 11 0x21a50cdc22ca122e5aa266f1f04fcce2951628c9f99c0cc839fa2cfeb5a585ec368250457c75f71524a5557e43525a0843526434ea44abdf70b)))))))

set_option maxHeartbeats 0 in
private theorem b103 : ClosedState 218 (0x402000140000000000000000000000000, 0x2000000000000000000001151fff400000000000000000000000000) :=
(br 123
(br 148
(br 76
(u 4 6 0xad0e626cfe4bac4b910b5284d9fd42bf)
(u 6 9 0x48acc3fab4508920fe7b34ad493a16b920e057750c1aeaa26d9b84dad434a0e40cdabf1263face4a27c85afc858f62eacc4dc92c141a943d98e2b47b4f83d9fd66544891023a87f3692536b1))
(u 7 11 0xac9731b237251668d89995c344f8ff564f22b3374489f5c8c125d331f18a4954a2f44b6b61feb192da4f210796de486a3e18eb192da53223f455cc445995b4956217ea52d2b14489708946a7d721ec5fa9463ab431ed2b12e533310b3509362b5321fe5cc7c16c6b469a64d8ad2d58b23151468894d98b1b4f9110d3959371f46c4698a6988d91e794dc8d6349))
(br 148
(br 141
(u 6 8 0x27c69adc998fa248f848d6d3fba84924444eaec1ae9253d6a2c524a28d66504449f48fcb6b647d251064bbd67e49646b1)
(br 147
(br 73
(u 5 7 0xa7a0d3727e2af694fd731f2471309faac8bb5a962cf515a61731)
(u 6 9 0x2dc9b4ec528575051d5b93b4f841cfaa322d56c5083a0e7647c834d8ba95a8148c4c53fcd91f4fed71155ac4b494f4ee0e566630b))
(u 7 10 0x14b2f868445633f8384497e3f5b15b8fd242e5a65449fa6cb720e95a3ed35894b31c959365bcfc4be1a2af2f2fa136db3f9589fae4626cb5b8fb4d2620e2e63ed385c84568c551846a3a9317ec517e8fc2d4a26c8e89b46b141a6992b91a931378fc2d6e4dc8f16e59bfc5186734d371f16e0db5b2d4419fd365b55151cfd6303)))
(br 133
(u 6 9 0x1130d24a304b38fc0c5b94d11a7ada5664dcb960c9c928c12ce3f1b11f819375a48915663a6431ed2b993cc4638c74f95634c8fc6d12434ab07552a0ec74c844a6445a7c69a4d7321)
(br 143
(br 141
(u 6 9 0x2835914b4914d0fb3fa4ac43697f4c8b915cc50b49b9724713f7fa0834c97bf89f30d6d3f16e282b723d369289)
(u 7 11 0x113491130d09318a69a4aac545624ad124d455adc8b0fe4da5e7e156991824bae41570725d32b10ffada921464c8e445d5d728969c84698a0ded5f0b2d053149ae4409fe1a6935cd265645838a24adcdc4de622269281089a0c353703276282892a76926f59408c524aac9e458a65560814baac485168914d4fcc5aaf69a095713fa0962399092b98a4d7327))
(u 7 10 0x56d310e242c8425e4283897c8662992060f31193889131399135b90da48d931939272dc4bb4e42b9123819430ab2ad4463cb45bcfc7fb4e424fc88a427d11f2d8dd244955609996c46064464e09960d045892f5067e91d2636132ab25a8e88912d91a6662266230313218299226824949add492e04a78f597cb6931bad82c48908a9ba66630309998c9c285124d52f4fd23a4c6ea2c5)))))

set_option maxHeartbeats 0 in
private theorem b104 : ClosedState 218 (0x402000040000000000000000000000000, 0x2000000000000000000001151fff500000000000000000000000000) :=
(br 92
(br 144
(br 133
(br 146
(u 5 6 0x14b093a5cc44ed64325475898c0ca95abd6225cb340c93b3d3b55)
(u 6 7 0x287071131f2530d23e5153583a1b792aa1a65355f6d8f8c28d340cbc56eab4786d04578af958af34c69af455d5e69a2e5e08b57d564efb))
(u 7 12 0xaea6463907309072ccfb250934c96a1a72ba0ca4584c70b74489fc9d268b7dc5416f55a09554fe4a13ea696660a2c2cecb250c15f89756869a5e5741498b34944ba65621a4991a61a765a484c8e557aa822d325b8e6db4144c7c818972bd1646c4088fa2e5e49682719a8a595d5065612f2b318508a0a4c814bcace28b9384ea2d6ecf))
(br 138
(br 160
(u 5 7 0x26aa4c7c55d4531e6a7d9032f5490adb0cd51731)
(u 6 12 0x8f89128d652be571113594a3e13ec11619aa93291872d9571195895a06111b0caf0a8114506aaad86565167ebd524a29821152230cd6628b1610cf95d2622b51921c458c457afb))
(br 123
(u 6 8 0x13260ce4162bd4363e18b3f92c4492ae2a4a4e435a64ac51657712969cc36172921a6385b244c7458869028b21a99a0881a1a9131e4b31)
(br 129
(br 152
(u 5 7 0x42ca7a4e9f9848f85b67a4a47d0ba7a2c4fca7d1d8a4965228c4ad47575163e5161699)
(u 6 9 0x4c9256285acac5ac959f11088d751626b5d4c8c533d6a1834116b35302a2d242e93222d835d8f85fa644cad61a4dc5a96d2fc5ad84c696b811276948cfe4b29))
(br 147
(u 6 10 0x4c48fc448f9795754f94cd41176567a522235d8f822ecacf2630b2bb1f9590b08b98c7c5aca66ab30b18885b23e85a4662bd1114c562126accc6164c485c1e52c7)
(u 5 6 0x10d858c560ce42dd9e4acc72730d62c442d448c966a42d355998f29))))))
(br 100
(br 146
(u 7 10 0x2d59e94c6c2cabd679352f4c785a222f485b1e63270a9c7c938c79bc2e6250ca1c7ca8cdca98f658cfe53030b33e9650d386a744fe1a4087d59ac63e2dc59902ad2caa1678bd31ca3857ac72e6315a41cfa18f6540c5998e4d18e6350d545753a2c853568b150a961721)
(u 7 10 0x29e8b2529914f45863bdd3218f157dd242d69253ca4ad652524fb90ab433d1b88859d3c81ad652f5216456929b82f64e47e070b18e81d3d322570b0b12b58f15042c528b44c85f73111613242d6b298186795b4de17398d81fea697d3c54e22b51491c556d32530b7b9494dc264b2106adc2cfb5d12f85bee430d))
(br 96
(br 76
(u 6 10 0x27c93a42bd2a694a6f03044c863e98a84207310566aa89a0c863e49d3985bd4ae8a39a847ebb291033181b1426890c2c5fbdcb22169716e51a0cbf449393dc53e6294c0d8b0d)
(u 7 10 0x253211214fab4c5044c7e42f51159a8894a607310799c8ad94855d3e5d13e8123ebd44c3426e899893132c93cde72113352cd0d9486790d62ce49694226f0362ca6ba18a509a417b2740e6e7904e974815b886a425d2b2a1926814f847dea86c841430b93a2b315ea26828b08910b908cf8dce61a21a4851598a257afb))
(br 88
(br 144
(u 7 10 0xa49a469a244368e20cd34fd1218f474b8f51ea94c8eba990fe27d3613e690c74c9c44c96440a261a2644cca5eab52162657a63bec69897d448d83ea7da71f0c7af8c7c3d1cb242c41c593ed1e7220e3fd2f1f12e34d395e57a15a9763d1d3325)
(br 148
(u 7 10 0x15d4e4ad0ad63a1b4f1ea62858656c53d60620ec53d58e062926c288c0e1ab5044d24a49b60618b496390b2465a8b5d45070386a645a5666390b217518687a87d62a16c78d8ff47c13ec7a8891d86bb37122092612671ab492b3d49b5acfe0725)
(u 6 9 0x17a717bc948392d988c71b4bdb4a6426e1eeb71b86ce45a8c77d8992d5314ac67c960613f869671f07fda67ea8c95ee13ec534c3d56a3b19c69846d3cb21b45ec8d323c9f63749)))
(br 76
(u 6 9 0x4ba832118e81ca456a622f4948b59bc0c9ab1e4a4952947ca9a833513e3da6e1af713141e6a47c2d6a29194b1b868b51374fc8ca517f3181923098ca66b27123a3c6c83a6292bdd8ec5)
(br 148
(u 5 8 0x62b1e9e8b00fe7b34b153e0b3b29a47b27d9eb50c7a895d5460725)
(u 6 9 0x12724a7f18e81b14495ee679e48aaa2ae9f69283fc544fbdc908fecf2a216b2b8ab14d2125a8bdca1c54f3490fe7b87fa374967846cd2b515652b1d8b39)))))))

set_option maxHeartbeats 0 in
private theorem b105 : ClosedState 218 (0x2000040000000000000000000000000, 0x2000000000000000000001551fff400000000000000000000000000) :=
(br 122
(br 100
(br 138
(br 160
(u 7 11 0x93b1c63af4408409bcb5ad93f2f49f8a37fa064a47d85267670e2b51fe8b4ac0c4cd02156bd206b60ba911668d2f4498fb2848615caf59a064a0a3228de45a4c35ade89312358b315d33b79fd2b1722e948205f7276392d16743206b734dff490e2162774192a47c81e257b5b8ad0e29512a5947556a4c12671bfa921bcb5ada25a620ca3a2e1bcb597d6c1e4e260a56170d)
(u 7 10 0x91a9b891836516a7dcfc31e1642df72b040ad6e30d10b8b87db1271638fb0955c62f0ba288bc2e3615fb2ccc2166f21645afc5c5895b25616fb86cc44a8569844192a8b999392b56a09b5b254a4974979634d05f58ab62e2072352e4b292be31df62d45164a2c56b5f0b1549652c58efb9f849a3454ac62e18e348c73d85990420a551a7f12a348f64a4c746a4c389662d4fb63ac69311))
(br 129
(u 7 10 0x2563eff31c33e3e85c9491860a4c5ba16cf2c49692dc4aae898fc342051b8f9454359e1bc5150226e371f33c45c39a89173aafc4c90622e6f0fe99ada4aaf85cc4468ae15ba0c5c116824951b1f4982351695c7d0d678af23eb31458fcc48fb3e165253714d5aa0cb8a9254c956329)
(br 141
(u 5 8 0x9ba2c86a6517988adca44c8af8bcc5130b1f694a22b1)
(u 6 11 0x113418fc3486c2c252cf838ab2cb291496392b26cab54ac447b3e2219f2524b3918f1122f290579d5566382a517a2a04c7258999354ad17a2a04588eaab25ec716cc61727))))
(br 136
(br 138
(u 7 10 0x204ff46c0febd1a631556679a6b21f72b12aadcfe7213f4fc8e52a10f21433cd6424e79a288ba34b58dd24525662cca4c5d032991846d8e3cd645e8469658f497dac44a656af840a7ca289fa7e527f13f92a2e930f24691b25d6ab191849a3410c974785a8cb32d645a91b499fac5f6a9)
(br 141
(u 6 8 0x4d4608348c154a7c60a666e3448b89fd153999a7e46c526250854a5d6a18a7b30451d52977d8c4aa4b6d6441ca4167754685f5ad2646b1)
(u 7 10 0x13f6927f370d2142c14cd049b93f91ca47d9394a542284b511e2dd359fd0532cf095a5e6e55c54ccd3f9193d0fe4d865086b554ccdf6b1166a28cf478b1638b30eb0b3145a4f24cac5564ac8fa5293149505694fb15a628b4729252517a2857ac5573313e53d266785ad25632991929153989830b0b72ada2549391a32926436982a94fb14608f60fd5f27d2eb1045a656a27c8b50b3e6f27)))
(br 104
(br 148
(u 6 9 0x2a5a6b72ac2d56e12362a171b55a0483a1624e8dc2d5649d1b0890baa362927035ba3441d562ac4990785b4d6e217032171b5fa642ad2383a4e23ea30a39ba840aaa326e7e96ad6064b47fc8e36b1)
(u 7 9 0x5b9571b10b9390b8d90b40e828d10b93862ce5318d91f90881afc699126293130616b7a0a644e5564f84cc0c9ca741a70398886b4e42898f84491b4ccc48dce616bd14d96903a090b07f23d430329a42eb31b98838a2438aa42894299189449334120641d2e12f378f9031530799d6642b1))
(br 96
(u 7 12 0x10d99b4e2abd040e6ea10276172745516d323615e892a62afb5e88684ba24795e96554bed6210742d3b2717e50c0d1b4ccc48f99e554aac7ccf10d8f99f414c93326ea109f24c86a751599b4c2262a67bed7a112548aaa7f0d4184daf4a94bbed6321)
(br 88
(u 7 11 0xaf6395218eb5a0883d250d0aba4c5e5a1533f45d0d91c5416d9fa2f237fc6c3fe92495025b5521149ba05421234dcb286841976929f296918899ba04196438aa0e44aa56b0310d08354cb53212981a6c418e32312981cdd422b291c1c4cbfd56152991c491a5a8d8992255f03027d332394c1c5b899494b29c552ff5a826d7a6390d14938c55536527e4493341054c1e66123b0cfcaf8ad65f721)
(u 6 8 0x9f05183a64aa883a75331f20627e0e226ca24707ac8d34de3e13e97d64144e3658aaf427d5a3a85124d3329))))))
(br 123
(u 7 11 0x58acc0ba7594a2207541aa5320899cacd7a2976925242e6e65085996535513e13242a4c9ea0e162444a4fe15194f72d52afc4c4959361b47f3da5d622b49b0d220e163dafd4a0bdaca6b3917b4114a295824cd632921656e3e1853199c453ed31622257a1d4b109240e4aa594854a94216fe309293da7e22b5)
(br 129
(u 6 8 0xc52f41fe16a516e0632d46d464fd36b10949fcadc7d622b51f42c2526d22526b15bb4c9497a216830675ba6c62a8d32129629a51d29e081bba63299bc2d4abf)
(br 141
(br 98
(u 5 7 0xb6a54d65b39054c8c5aa25622acae982bf4cd049c88f548ab2fd3311)
(u 6 9 0x1412769697a2837f8fa7425b315f95616a5facd313a85ea7c4d662bf14ab544c2c2a5561135b0a35b9533f48d6a5444468e8faa52e05f99cfc4bcbcb7ab699a169f1419fc7da6b1))
(br 144
(u 7 11 0x1414740eea596855ceb5509bafda6a549ca4528b7283519f94199852a4c2d57a52a25a71f055aa58e194ab25a2dca99fad5464b444a6c3296d2db2d25b51218ce1d53aa94b81d6aa5a9372ab5b52ca492aaa5e529b2ccc4ee7e226b71f69ac4106bf41cfe2ac52ad4a3a0ebf6385e95719d272f2c69dc7da70b)
(u 6 8 0x42a7cb544af42a6224451f059226b30b9c83489b5b25e8304962a6641cde52a509728d5714aae8d6b59c8832744ba2652b1))))))

set_option maxHeartbeats 0 in
private theorem b106 : ClosedState 218 (0x242000001000040000000000000000000, 0x2000000000000000000000001fff440000000000000000000000000) :=
(br 95
(br 73
(u 5 9 0x11f1159fa6e12eabccd172dd2c56cb69b16fa7a6f0b129999a24ce832b)
(u 6 9 0xb62e4a535a1c9f05b4facc0ef1f958778d82ba649f35a8c2556e1b54a9b14a6484fa949b9ae964d84fcaf6f14a64d6d1f8d91f2634f1f22f929becde1683))
(br 130
(br 140
(u 5 7 0x22b4f115a7a7c94bfc46c4bb2e4ecf159a1986564c32b2a7bc9431f33db58bd3e69f1f)
(u 6 9 0x3e5214a42b36b53e7a9085a987610f9bc963566d73d94c7c1164dcff53d6512294a72b25663ac35c94130e5226e7fa2447e6a90ae53331))
(br 140
(br 81
(u 5 8 0x7f83f4b09f07d6a295922951b3716f13d6a0e489469925b0a5a2c19e9f3b679592045aa953e83)
(u 6 11 0x14b4f14b1f2b29f29e7f94f6787cc7c7cd3e7a294b51fed31729719e2053e83aca1c1864fd654a0a9906aa8ad64267592e8d7655e87b30d174cd920fb5913ea5455f227cff24e43b3e8321))
(u 7 12 0x254548bd4ad2d3d28e21a98ccdfe345338fc848f9fe378f96197a3e44aaf66ea11323e54a40498a0286ca498a035929e4a67f3d439293e52a27cff2aa1324f96c7e42d30b956602080d657a890f541880d65129914ab9909412022773f29aff86d2c9e94a5b90b4ad3f3794ad49b894c369614ba0c348fc05462b4618ff9988abfe830d0acc5d338fc0642c9))))

set_option maxHeartbeats 0 in
private theorem b107 : ClosedState 218 (0x42000001000048000000000000000000, 0x2000000000000000000000201fff440000000000000000000000000) :=
(br 153
(br 79
(u 6 10 0xfb1260772ea0e367d8ac2f50643a2c2fd2614a872fc1f8528e44e5d4196c5290e4ab2c569721750617a5d29596056490a28c8d446915266b)
(u 7 12 0x811526928467b2c8e9214a61a8a852a6cfb0bd2a59ecb13cfc4083f8d643c84f72fd5254c449acf75e8bd4acac698bd2953633d961965d1acbf499dc4657a7c8838684997c868f98c8a726c717ab3c405366f908cb17247c80cbd366f358bd4a865b3cff25a8cc7d0e8b))
(br 143
(u 7 11 0x6b1662b20a8b07cc9d1b458c90f6999588ccac7bbe6d6a726a8c90d94845d947b42caf93241a7e424f50d466d621b191332914a2a7275e93f21bcad422b216983e91b2ec84b0a7b1321c95968a10f99e94395ae60a4ad1b13b90e1c3e60a7bdae32c3041ba8f9af8f925b354ca3ad1)
(br 159
(br 137
(u 5 7 0xc33ec86a63410fe294c9358fb49c0432ee632676f703dd6e5a296b53ec8ad0676cf)
(u 6 10 0xada0a2b72f86c851d46c4c63a1332b86bdc4ad867d9f220afb98931a0c54b0a7a5853d958209071546d1d98897a0c499929986ca4bc893689271931b84852ca5f701))
(br 147
(u 7 10 0x8c886c707c8aeea4ccac4ca3a6f04352d8e599159588b14c45acc6b0c38a89ec149585cacdf5f0ee4655f2331d264de17ab32f8f51534d602bd27cbc658fb1972926b013f8449ea5d0be95859ee2d69a9742e4f6459bca53587d9740be3a12453159ad269f14b17b530f62621d47b8caf5077b278cb16a7b4f93120a24ccb90c6516cf)
(br 141
(u 6 8 0x33c348eea5142c919ebd0fb9790133e6f1d05ecdd3e2947aa7c4f87ebd97a0c4065a0cf97a8f2d3b87bc34d14057a405ea99)
(br 123
(u 7 12 0x10d4d52b0f995a76659195ed14594e6c38959544913c659419d8acb29cf265942492b2a89e256bd32ca0cec5632c95d94e793b4895af4cb10da0ceef64ec1be565513ca0dec2832bb29cc5e9969d96edf212764c616435199791d4c62617ca121247632bd32e574b)
(br 165
(u 7 12 0xaf97f2124298c4c4c915af97f2b25642d7e07f24df72909394a3b0b4f9131f30b67cdc2433b8a92b94bfc202bd8c9f29a884c04aba773125a26e833eeca808ff5062b191418a99ef590915277298695f4a6572f)
(u 7 13 0x6b2a89f2f12b9b8bd979373f89f451414ee5e4a66e42e8f2112ba392d9b9794265e4dd2f1974512b42e8e42e5e9bc8726430958ac95d7c83a3885a7e6e4ed2b42e5e5b085cb4466f220e831597dec2de7f2fc27e17373fd2f20294a179304b1ee5f7b218ff4bc7f9247f8e2434592f10b20d7c8326f1d2dd5c57e2a486167f90b9b8a0c548adbc85d5e5ed3))))))))

set_option maxHeartbeats 0 in
private theorem b108 : ClosedState 218 (0x42000001000040000000000000000000, 0x2000000000000000000000201fff440000008000000000000000000) :=
(br 105
(br 138
(u 6 10 0x2e4c7254810a72e5164aadc1732145890ae462ca51963a94448cb949218ca7c3ed46435020d30d458b2a84539073b63b24565126484ceff218caf49da322f4a7cee56f9)
(br 165
(br 39
(u 5 8 0x10143477129252c5404d32d0d14cbd429d3ecb09f8589aa7e02bd)
(u 6 10 0x7ca530d0a7aba7e63c6c2f9fe3e52b37c744bdf31901fb78cb63a7f172627c8cb948938ca7c9f8763b92f4fd163dd2995a2e0d32d2f53e73))
(u 7 10 0x4348ec0412696cae1af90950694fab6c246e7a80846ad5352961b2921a688a120a937cc648fa2e47c9e20a4fbd8bf23e4f23e47f3ef7a284fc7d1722e8f93c5f90b47c9f7b9690d2571d0a7bde571921a68c7eae4bd052fc8f8a79693c2f60a7f21a6897b578d87ca0495344bd05ecadf21f72d2571f9491b14f2b8ca7ede73)))
(br 95
(br 73
(u 5 8 0x95a8cc70ea5191742d8f4b16f2573f12d3d67f4b5192b7b9cc27d467b8a5c5d8f15)
(u 6 9 0x9927c14aa91ce367ba6c1d55246cb60eb1b8f88da95ea8325a7aa3e13f3313f1b16e3d53f6f3982dc9f3985b18e4f9a49f2d04f4cbd69616a8bc7e2aa3))
(br 125
(br 81
(u 5 8 0x3253f2963464e1acc328e6495c939f97c3989dc35178a87ac5e4e7f115328ee2965a7a9269f)
(u 7 11 0x979360ad3e22e31f1797a9c2f50637902235269f939cc399527a942254548a99fc866609582cad172de9f89de4d3f4fc864e7f19e5396e2f53e435210a9979ac9599854a6c2a54a9f9f84bcde9b12197a9c5ea9e3fadc278832e824e437d06990adcd69f93a2c2f4f651c3dc5c0572193d7cfe14f3787f1bc57270fe2f54f37c551620294a0cbe9bc7aa042e4cb35a953ec7))
(br 100
(br 128
(u 6 10 0xa5a8c8f8196e31586813e8e61c9d1590a2c267213f9ee4841bd372f45aa422d4e1165d0cb214daf45cd420568b5e9272a65ac7)
(br 140
(u 6 12 0x6f06b9090e7f0f967a5e1944f1f3053f89093c51cc3329425d41517270fe2844d94ebd45c6c4ad4ef722a8b87786865285f2a314b949ee20e2ac7)
(u 7 10 0x2534a2d6b2112b47e42414771468b226c79ea842a4fe486aa26caf9fe7a55415cf626153213e63ead2969694b4b4b2166d252ec2053af4cb4507d196f22a54b2ccd6124dc65d2e5210927d2ca915599c5642302731333286b9a8bd5ad2ca928a16489604d248c56830d)))
(br 130
(br 140
(u 6 10 0x11f93af4a58cb3dcbcc7e4e5062b2112f639ee264a109ba2ed6a59419d9bc05f45c7ed6a78b5a4559a0a0e4ef90b91345e9951a22abd5087cae42ab275ea9cdf2b)
(u 7 11 0x49e7af9037a7c94b144a55f3793eb9b0aaa282f929652d372be6f93c267b2b0ad24f3d9aa562e555908939275389a994ad61d84186f78a9791325354f6b53e4f3d7cc7c47513172379064f1ce9656495ca49a94e1a586b98a8b9212a5a6ea11099098e5e8cb4fa0c12a939a90b90847e5aa723eb9959be4f31))
(br 90
(br 165
(br 94
(u 6 9 0x4c9151cc7a93d13210b34cc041287f15893a2cf72790b4cd0139c24566a6359654547322a6b24e4f909014562627def19)
(u 5 10 0xc722e530d10d4587318e13e2b2dd464f2dcb4a10b34194a5a5594663af5093a2d86cb))
(u 7 10 0x4d52d0c79bca5411a319007d166727a7f998afa6f2126e16d1f99a8c13f9b418bd1ea5ea7e6f1bb79cc44a524a50d2b25ec8633151134f6120bf2ba0881282bd8c92f2544c90995d042f46b978bd7ba4319379094a5410bda9a2e039acaf4a590c65064fd1f116cf09095d161f07e67a0c7b815cee426f0d27a9195ea7e6f27))
(br 80
(u 6 8 0x54a52751099a8ea8d3e42a51a455f3191293a91a23ea37cadc4252a25e909749abdc959b83fc7cc7e423e541979748a91daabde32bd)
(u 7 11 0x650e232d54599723a89b8df272a43b9965ed2ccb45091868b97cc545ca9407ac5d3f1d409414690d22f1d1eb414c854ccd4d08dd969b0d45d4a14b530e68a953939748d93b25f4b93899d9427c727324f152e8b2c9c9f2122b135e83f99f331ee2f5177b24f6b26625e5d1aca393cec969335e8f749d2df283))))))))

set_option maxHeartbeats 0 in
private theorem b109 : ClosedState 218 (0x42000005000000000000000000000000, 0x2000000000000000000000001fff440000040000000000000000000) :=
(br 82
(br 140
(u 7 12 0xd3136bf0c7ac90d31ca921a8ba690d1987724c8b2f0ae952b910e818ba0621c3c8fa9324e8b63c74185158689e9e4a329f058183ea4c8b2658e7b07f9646548841aa4ea18e931a6870c293a068b2061661a83368fb10ed322e81a0d029f0bf228931264d897b4d162f116c6253174ccb625f5d25e95d3ca5c5c185a73343826e2e5b0ca63a844fb2c9323e4999631c6550a2e6ef9)
(br 124
(u 5 9 0x4a49bafc32c7986b4c5863a127b0c7e5214f130b9a785651737204b9aec7e7b05)
(br 148
(u 7 10 0x9581cdc8190396828e3686a644fc5e96bf12b13e962862a29d1781b4c27b5d4c60653c4f54e19c8a9729345d76570508b6390b14632c286e696d3cf3179385267e9f29317142c74362a196650cb694b452d164aed2969e552fb)
(u 6 10 0x18ebf0c78ebec9b831e3a995f80f35d63a071d0a781d65a62e42e606a712b40d2a9982cc47d8c7508c717e50d24d249c2fe6f034c89ba849ec15725a52d12bb490196bed5311))))
(br 76
(br 95
(u 6 10 0x3d44f98e7c831d43413e6ba611260f7373e43bca54631cf9308773d49f4b09b936675b96a293793d44d8d73751c0c09a7d0927f4d84b1bc4c53685967124758dc4506a9)
(br 105
(u 6 8 0x954d89b20c954fad4278f931cc2236d13e4349421bd272b3986f27e06a71f23fc4fae86113e96a3)
(br 80
(u 7 11 0x13f3fc9f18e4a9f20c78ed24953e69646cc7ae98445a520fed127e3628c8b5c8a322d8f27094cdd2a09b33917378285f51c0c2c9058180ed248ca3a88a0a596393746ca70fea36892946428305574ba2acddf20d14ae6ea30419e93768a56a727d2a73)
(u 7 11 0x5d24c28c7b8a951c450326927373d44984752d375186924d4e2dc207372693626f03216c749a9cde31c81c2c1a493689f24653181cdd070502a6226924e6e21aa37a85bcb4969dcf506939953113283fa8c93adc3f99ea93c845c348bc9c53b1cdefb08b28e2222ca39489f282888c5ea28c9b31c207113d9069f24e81a2c9a1119ba6cb714994a229f07345b1cd2b5))))
(br 79
(br 130
(br 64
(u 5 8 0x1114c4d359262b93e4575a22e5f217315958a72d607192327c8aec5455cde5a9ce565760729)
(u 6 10 0x2e65691212951093685aae455d1195c252a40cd1449740179ce57094a91925709ae909225a2750d1ac9294c5fe30a592126d34622690b94a81ccba932dd42f9))
(br 124
(u 5 8 0xc25d099d644390d02a91722ba5d9ba84d30935092abf)
(br 136
(br 64
(u 5 7 0xa912a89bec7bb4c94839dbd0349e324dc81c6572b5)
(u 6 10 0x2fe5a5256a9117e891032a57ea104de36830e6bf172b54a854becd3152bf44822c522adcc7fa6f311064588717e41a54e71b5097449da215a7327b0349e922fd2a28489bec41afd5275))
(u 6 10 0x8a464b54886950d743492740d13491429517ea90957d9a62bd035aa04448398b2689525d508930b268a92a111668a24424e6952b22eaa4ea5645d3ecd3292948bbd0d178cad5031d))))
(u 7 11 0xbf1fe3a8b5888a728e0ad116a4bdf6102b79cca988c3429ca35a97e29cb527b1908153cc60b03024cdead23e958297ef922e42e062d502344950a1689a47d96a818e90317e112d15a8399fe8db454269206222531d5040e72728e6e8db444c63a4c617038285c97e9506d39873948835ca85f2b7))))

set_option maxHeartbeats 0 in
private theorem b110 : ClosedState 218 (0x40042000001000000000000000000000000, 0x2000000000000000000000001fff444000040000000000000000000) :=
(br 140
(br 124
(u 6 9 0x4999365173051d486af44a64e9782bd9eb915e5b9f69e1223ecbc3ec9e824f443946cf14697a4e668d032b0d333f83ed3d3349895d7d2912bb798f472572f2d647e662e53da7ced4ea5)
(br 94
(u 6 9 0x2b305312469336193318f2bb2d1ca294595d3418f2b8290d3fe433b2662b31b0f590b1e4f4114b4ad5d6388329e1b2f)
(br 82
(u 6 9 0x1274bc5b44f93d24253434085920549639532b2523fcb24094d54929a4c0c1f4b2996b24edfe116a71fc9363c841219dd26ca4ad332cb2f948af8a757cac6792653cbe9b0d)
(u 7 10 0x9f3a828903218290511221a3d154e36525690a067564ab4a48ff13eaf4087513e818295911210ea340bd4196a721aaf459669164ad4435224ed4da2881a060a13b41c344aeba86b2c24e568192f86ae44cd7e53e967bd26521fc9318f49293032369988397c36828d))))
(br 125
(br 148
(u 6 9 0x14a468a94855b6125631caca96a99fcc45799653e770d142434509f54a21abf46813e795074a1f0f217e7f24d1b712563b8935fa852b49)
(br 144
(u 5 8 0x64d354113b475114089352ae41cc8b08baf9fc5288964abc2f6b21fd4a9f93864a24529fe7ec7)
(u 6 9 0x63c9c09ea369b0d998c92f51d93c042925ecfe66254a727b4914ea4b1c49ae65711149a0863d24446925ccad0da7882cad0da38a9414639598dc4488ab2a520aacaf67f31)))
(br 130
(u 6 9 0x172f927a9a852ae64214b5914e45d85f31f09329d722bab990811f52a9ec2b97c8af29e15f4f5cd86532b00f31d4abfeb20a740ab4aba7e30d0629d5e95948a525452a9c2554a46b0d7331)
(br 100
(u 7 11 0x99a5ea4c340b3715261b2128a0e2a586ca48d94508b32a961a292a563c04408f57f890d24f524e56e5f016392f14b3d5245151a179459954b010915a83c9646552c861b5f1ea408f5449421a4f55a9652227c9d55a10d80954065b8906034546d545082362dacd255a1c419c93aba2426b3d44b2a48ad41a4913884bd33c09a54544a34128999568a34ab61a13d5a95b0d49c63829cce8bad4ad86cbdeb41)
(br 105
(u 7 10 0x43427e3a5ec043ca6a524b98e87fd25595ecc45c849a961af9117514c7d3e922948d988b51728d126a586ca422479ac9912d4959fea12628da48908a71169398a957217b0d7cd7c0ad4f9a6925c8989e43cd242d6b2895e844d6434913492e62213b95a5f0d7cd5411a69948a2a55f2292951039483ba7e928d2f66208963d647fd25eb41)
(br 95
(u 6 9 0x11b2348bc44f92b2a4931948a4a6286ca51a45df21ec819ea8309f998c78ba4d4b4b152469f21ea752628d5b81be627a9d498a353f41)
(u 5 7 0x49d592b286d244094ab905156692295730114fa490332e1b290c77a8534d21f49146ca61b41)))))))

set_option maxHeartbeats 0 in
private theorem b111 : ClosedState 218 (0x142000001000000000000000000000000, 0x2000000000000000000040001fff444000040000000000000000000) :=
(br 82
(br 99
(u 6 10 0x4a8fe53a32c308b5394f4983f94e8b9b88b8ca8425cf60d615c9c9745ad430c8b24cfa25c9322d4ec91173d926bf12a4592e538970de4fa2cd612a7b22cfefb)
(br 92
(u 5 6 0x35a2c49afc458a7508935fcdc4352e19516fb01f73bb2d664319)
(br 50
(br 148
(u 6 9 0x3ee4227efb86a5c8ba43270fe2852a25f0d45d160c24bccc4b89e834fd2c3ecc36784dd2e833a8a31f6973583ea0c9b30cfe46490a7efb45aa490a7a8c8a79b841a669f33e9703)
(br 134
(u 4 5 0x25b11135bca64445f6a914554a06c9)
(u 6 9 0x1273dc4fa5c4b9ec49ca93fa6c27c6954a8c54917a5864cd64e8b0f620d165385656b791594fccc8cd3cd70323244e5a9fa2e14f9ecdc9ec652d818a6e14f5137acaf28b8aca5ca97dd96431b)))
(u 4 6 0x538c92fcc34b129a787726d925faa46497f03))))
(br 94
(br 134
(u 4 4 0x4d48493548ad4449324d61295)
(br 99
(u 6 10 0x1069724c53a64989211927dd54ea554659a9217a8a70d6975aa2413f211172f2ea84143373ec32cb6124c857bec37ad51295)
(u 7 10 0x9f07f25d4e7b13e2d49f4ba0c2554e2dca7208b2c84d28b25e7b844d66429b09b1423ed365d14e449366b9089ac9e264d5ee28450a9c4ca7d2a7316d1a89a1123523244934e632889112490a7449cc266b25666265aa8a9c64113598c89f69c85ea25e266425d23a264899087325e5e6b1598ca3af75a8f50652d6b28905bc769234cb5aca648ec252b1b)))
(br 70
(br 154
(u 6 10 0x52c54cb4aa8d13e9179e92a2dc84a8c45aa4cb370f720693cf44aa7a73212659b90b13e2fce632c5e97290a2c7d9260509aa96f25ca940e6e44e5a45c619314fca6970d17e25d039b9a6b9)
(br 74
(u 6 10 0x1324fb596e2dc925f44cdace62ae69adc0e6aa5c68a935cc742e4a4a9b37c29474b4a4bee8a4b44ccdeab112c22bd03ca854cfc8ec5c9b8b94c51da5c0f0a4fc7dc5e8b29)
(u 7 12 0xa9122652ba122b31ce921cc6554c6c45c5fa7b03ae8911ce92195532915234c446921f552491a2738d81ad731132d542229f869660735197311688a9064d756668952292b32a652571128b9a2733a88bca48691743552c917e17ea98ba1a1536968c44cb4509f2ce5246e92172b322896c446485326d164453f29869030b94fc45a2b5)))
(br 90
(u 7 12 0x172c3035ae52a093292e52211439aba93b44f29f0b75663663868adc524d13ca7e222dc20c9126921244ca1e5429f949d48d8951fc2a8ca8903db1d12755790d1ea48d247d8566bb374b63e11495436222441ae6f5981ca49a12b292aa2ca424ac7484a3a5ccd542991324d85395e362247d868990827aa24579f5160f6891ea44a5c57a658ec9)
(u 7 13 0x2846926f110d34463699296142c79e8b30d6a997b245f83992e9f7d9591595b9241cab273109145594fb1c9691b5f848a7df711065858ae34cfb61896c2d4b22efb1f696d144265b354fca4ea0cb7d4b44b4de1dcf31d444206799baaa9697d4b6529a91b144639e52d8eafcbea5a1de6a144794b63ad3292949558e8d34b4bc9164c4f7379aa853295)))))

set_option maxHeartbeats 0 in
private theorem b112 : ClosedState 218 (0x10000042000001000000000000000000000000, 0x2000000000000000000040101fff444000040000000000000000000) :=
(br 74
(br 134
(u 7 11 0x930ab4cfb030a4da67da3497a7b2d2fa0f69a4c8a3ae50946889264848fa225728dcaad40bad37c94b13ea5ad2d34084512696a96bf152a5bed324b49fbec40c931085ba24cf17e931e95b371274b46dd49f88d2fcb5a588d09346afc33d1a4cad66e216bf52e5b35)
(br 152
(u 6 10 0x4d465085a6509a589927e82bf18e1335d25d4152e5681b4c42e56fb052e4eb39f85993f279a89714149d2e56224a72b2c35060705)
(br 125
(u 6 10 0x24c9689324e678a5538a45399641bc852e56a724d42484a2c5d133d0cf8d89f4bcaf24e39aeaa2a4e2e2572f2971753c615124dc9e1749)
(br 143
(u 7 9 0x40c529736120640e2f3d0b52e6c228440932b5a4885ad56b575179ecdc3a8a9ab3039e8565218d9245711a3a93273a4cb481a8aae8b5206c316a61ae6c21575395754d87791277c861d66076b1f34f256b097240e6e2fc93b9d767b05)
(br 164
(u 5 9 0x29f1730b1d126bf2d442eeb41126818935f84ca9cb088ba36ba934d488dd5422656b37)
(u 6 8 0x4dcaec144744de3b814f82bd4f055282097e69a0a935cd8440cda285034c909a5884dd68242c85db41b53e0e6a14cc266e444abc2e0b3d))))))
(br 82
(br 134
(br 165
(u 5 7 0x693dc65a06a706a34834984973e83b13e4931ce24648d06a419e57293)
(u 6 9 0x4643f8d265cdc568b665856a7cc74989be548c8cb24e6f65ae9847d8831ee7d1c592a91f68c92d5c4979743e8cb21b69fe25b212ae4994f2f3de769712613f374f54f03))
(br 140
(u 7 9 0x2a4574c2c714257996f91462e96a4f9274cd96cf065a934b8b8cb1f4716388b10322d2445aa43091738be57293296079aea2c194f2818b84089336d74978f3496381e53e22d244f9b465a06061035ccac82a5f3b32df2a7)
(u 7 12 0x52d1f7f94b3ed8e29c23e8b5399426f5db68458faa77db1e7a4d453c0c7b94353926c798a849ba2e6385d4c35d0ca63a5d4b95849116652063e0539b4ca40c7c36902fb9e8539273747e9252c24cd44154ec70bf4fc0e62ad25635822e0b1f3ed9e25c18c0c22e0a6913e21d16a15388bcac45a96d317e27c8b50cdc1dcc74c94f45c1425d3e54bed26b9)))
(br 90
(br 134
(u 6 9 0x8b27c25c489ec65a1d66112911f516c908b44a64448a327d9e11fca922b30ffca9229f7ba3409e6b09f5c8fa617b884ab48cae4519f59e2bc45b3cb722e9f538a58c94b99d1719e5b9f51281)
(u 7 10 0x29ccf27c27d4f1727a53b1c4be929e85797223a6150a7dee0af56b241a5721165d50a7d4f2b1354f9054dd0213ead09f56cb692204244694fa8413379909664dd02899e822d324fcdc48481b68819ec15731f03eb3e064f8c929d6629c8a174752062e53e2e566638c42b56645a4812f495998ef72b2a18facf19633c9f81a9d0319))
(br 86
(u 7 10 0x3fc909f21b67aa49693e6329f090db4aa484a93eb248c91931d9223446a04ca1178c92da4a7c8c8bbc6692c93ad143a84fafc4261ac9a5949029d465f916eb0d9680bea3699095f88750a7c5663e4261ac99bcd440d4e31df610bb0cae123e59e3dc63a9d8647d3d0eb310da01c441d6167b94e6f3fc3a84fe57614653122a4c1b54ea09318492b7da053f05)
(u 7 10 0x8936cf47bc641b4812e67a3ecb9988a49f42cdeeb90fa525127519633451724c45fc36962970d9683ed242dea184a3f3d0cb311462a89132c366f350ca1fcf724c40a6a891124988b8fae67a27a6d16681a244f90224e6ab99885ccac30d9e49c0c33d164cbe63305)))))

set_option maxHeartbeats 0 in
private theorem b113 : ClosedState 218 (0x42000081000000000000000000000000, 0x2000000000000000010040101fff444000040000000000000000000) :=
(br 129
(u 7 11 0x12a46cf60ab97c92d26b0590c7c8f8957f91b5f84763eff11ab982cc45f9924f456e8e8fc865b0d0f62969da0d1649c43ccd9613da7cee1a32d312433b7f846c14b513ba8a7aa55c8234eb55090d96769ead42e51662d86a51279ec163719)
(br 134
(br 75
(br 141
(u 5 7 0xfa2f4cb450774697b351513193e45ad4952a230853a2e7aa5)
(u 6 8 0x11f08990a332f23228264cee42f715b4ee428f8649ec5ab2c24bec28d12a8cee273f27a8f85bd12b517a9527aa5908a2994f52d488a963333))
(u 7 11 0x174a514a5bc672fe7a390f946aca2367a4d146464fa498f728d7e232a30fe445471bb79844f51a28a8d329ea4a9115a95725ef71352a92b1b05b4d4aa7a8a35a92b33c084fe2697abc8cbdc112b590a333309f5a9114ac6ede7317a32c4d225654692a1854aa9))
(br 140
(u 7 13 0x1ea4d15a750f7a29ea5aa24514e67f899a5e9b9ccffb2832a5c418e6a22b44ba0cea26c54a5e27e0a8b44d4c82849d048fc151a165544cb452caa8c14755e85b0ea40c442054ebd5ab441029f11f82848a25928b5a8890106b365328a9b2d4b39cdcff0ea5aa0a2b439a26cb1b5e811627d2c971cd453d1028d9862051b4f9d54b2105cc1489a4f454689bc155af9)
(br 141
(u 7 10 0x68a5c256425e89f16a97689ec16b210eaa95689ec452a16b1168a8c4d65a13e9aa7f3706d68c1622564bf2a49ba0a2b49596a5e431f0ad5e88eaf4a4cb44fe6f1168949296548a4af5114bcfc4453e27d362f5173790beca49a29089ed754b14b594b448666a97d8d12557f31)
(br 92
(u 5 8 0xf6d14b9218fcdc44d1f4bafc7c89ebe493c863e48456b4663051a22664467e972be42fb)
(br 127
(u 4 5 0x13110598af48fb44346264166225deb21)
(u 7 11 0x21682c851f282648d1829f7131f649d1f8291d263270bd4487dcc52a0eaa91f6bd569274b5a31320b1f39d1425e42649114856a4c49529693ab493a3e7ca12d1829091ea4c60b210345172782c7c7b8bd1eccb4b93b51c4c54890ccc485f73f4b890bd53193c44ca121ac9f31f09fa66fb908f593c244c4f593c2c4b8979f9ee42c53b2e4f13090d9e66325052d64e2d55b23f6b12efb9fc44e737)))))))

set_option maxHeartbeats 0 in
private theorem b114 : ClosedState 218 (0x4a000001000000000000000000000000, 0x2000000000000000010040101fff4c4000040000000000000000000) :=
(br 140
(br 149
(br 82
(u 5 8 0x63c75693e68aa6d9427c4fa58b7be4c22f499be52f51)
(u 6 10 0x11d41482953bb9f2c920a15e59d159255449d15054fa342bca14c857acd92b51262d410232d152e25a89050551952f4516b5113626cfe5392765268a2a830512eb54488ed547fd94344a74bd14eabd))
(u 7 12 0x25e9f9b81cd3f37a189f99899c34ffbd9332cea4849869f337b5a6c508a7c9d2f5e8596baa4a4c99838db4a75265e29cb39baf4d64dc4fccc2cd7a14a9f49cbcb74b059ad59214e25d6b374cd7a18ea72a73352b2c648a092757623451a305468444af5998ec9264b797e446b29f5a854c8412f3d186230d528755053329253cbc4f89f1fd66544894dcdd7b1b))
(br 134
(br 100
(u 5 8 0x309414486111b5d52ccb450894690956cd41474130844a052eb511f9e86188a42a5)
(u 6 8 0x47c56a7c19444a553ebd1f2a511f23711468af19535282954c89952afc88909a58b7a3f1130844d3b88cdd4b0894cd052eb5))
(br 152
(u 6 8 0x34e6a424849a4446128182a7c3a884c150241586296bf34ca5c153295111849114d488c15a261975514254655fcd4a197f054ca34296995f9a629c63b0e0aa5)
(br 149
(u 6 10 0x9bc6c415a34105fcde268e8a7c760af90aec766e2aa952d6822e44cb460b210a19e8b523a1ff75a0a56921558ed5c1d66a1d51a2fd2a5ad253e3445a850c75a7495e93d0f99eab59309)
(u 7 10 0x295551494f89f7ca7f3503daf425d2788a7e6e13f3d1494fb4682b50af938ad90b244466a8e89bc6e42bf09aa7b057c93709f9bc6c2257215a5ed65a305908d113e64d7c4f97a5f91b64d5430eaa2ce7a5149dae5a30514e49c975aa662644da369f68cde231f)))))

set_option maxHeartbeats 0 in
private theorem b115 : ClosedState 218 (0x42000001000000000000000000000000, 0x2000000000000000010040109fff4c4000040000000000000000000) :=
(br 133
(br 130
(u 7 10 0x49e570926a90be484a42b923a90896a8327898a0889b08c72e6f327959218fb4431c5a6bf2b0aeb1e5e31d2b4d64f1384809f49d5e4f130aec9e6e127275cc7df33d2c62f6d34b921a589518e7f24c4ad266118e7509315f6163a8b3d0934a8a29cc815ea264e24ec724f3713d4989544ae60731)
(br 58
(br 155
(u 7 11 0x889595863a23f799ab442fe22f50c92d3358489740e22254ad0ca63a95f33d1ea2483cb4cc92d5021969712a44d2f5e992a72dc4a9a228495a684ab47267ca7ce644d5f2272f2fc889a222711b488ec2489c47267ca7d8f491497d8f5226a5cd5421671b31d7f31)
(br 99
(u 6 9 0x2972d4ac95898c844c6427faf95e095529ec935fd1c898326c33d12a7faf97357c4c516fb5785092f2d2d2a6a62fb4fc9c4b6267aa632f)
(u 5 7 0xa55b93ed32d44ad177d9a64acfb14e56b4cc939d14a49212f32d8f88fcb6631b)))
(br 68
(u 7 10 0x2d51120444cbf9a9414452a8d0fb2052a222951a73546a7c11d2a8cb35468af4451d26ad3206bf4a84ae93414d49aa3b210954353d1ea3b115aa6411398d14ca10d7dcbdea4244fb4c31d3e57bed2a4dc4be82f52430d0909cd6e88884a5503495aaf456e6a4f45ae4c1e56b69868bf4f62214186ad642c9)
(br 63
(u 7 11 0x3d44362690ad44c97a7c89749e22952962a57e908bf4849b6509a3d696134e631c95dbcbf2265fcdd1f4bd442673731c7ac6c4c94b794a94f0a5989e449d17bca569626f272dec789899c3459c6c4d62e9bb1d7e6111a1a68d9a9350c99aab4ca265ea213112647aa1ac95a8812128d3e418682a593593a652a1f26152c2bf119ba3e9749d4b3d)
(br 73
(u 6 10 0x192ad15a234ad2acd4134a1649325685e4ba3ccbd7af5029d16979e8f9309031d89b9f69734d7214e9f27a6f2fd8ea52065c98e1a6bd3985ca1ad331c8697263de4c231c7318f4b17f0349e7a95)
(u 7 11 0xf50909a53e6497ab51f22227b1e57a1e5329529697a424849b6516a1a7314854a1ea5e93c90c0c8f8472d65e9712864ad49b5104f9e696898b528e435924c66abd2965e3e47d9a73110e294bd3c917794a9846495a0692053f113256a1a6f90b59aa049aa652a1f3271a70325e2063e57a5c5364221b2d7c8e446eb240e22324d37c9854b3d))))))
(br 143
(br 68
(u 7 11 0x2628cc743a840916b5348689cd272a51b112224452a2633511930a2e68c451a9f23212a5ac8446cc66a12a34ce76f2332710d3451a5aa5e22991a6978b54b6264d43d6b2b5073096654bcb42d6b2244f5b2c640d44b81b4e42bd0ca15c65103aca063245c54e064bad642c91a28c857af4e6242b523a4cb452e28ad114595c649b899a9cc468c864e17ad127a9bc649b91d12a997fcc60705)
(br 73
(u 7 11 0x12a731217f899bfc4ccea734bcb440dfe3e61a255724365a26e6ebf26a40e6217a9ac0e4217e732ba4de6668a5e22d313d14af94861ac908112b81bfcea1327d25ebd7a8308ec81bfc3089f22ea20f230a2e7ab952c644b919398d109b689ce6e1a2d32624ae33037f8309c424e9f68a34132f99ea94308f99ea557305)
(br 130
(u 5 8 0x2e4d310227c909f28b9b8a55cc9c95a3225e431b13d8c8a1a5dfe3e5475342f5a3599b97303)
(u 7 11 0x1ed32950f590af445a944d64227c792e622b52423fc90c6d42113989f21d642bd065909f2a54bcb44d50398881a964213f3d48622d30a58683092f3d888409fe8dab50d90b244c9922ca3ab255a075aa9eb215e82373d88a7c2ceca97b2490af56a40c30cbc32839a88eb211034087f4f8652bca145cf54b19))))
(br 158
(br 82
(u 6 10 0x96c6d0d12b46d374b9378194f27cc3110d212e7faf87d9ed5e4fc848b9025c90589864a6e9786be4378fe49d035798631e5e0cb3746ca68e488a0a614f88b13745dac93a073b09f32b2df319)
(u 7 11 0x16640a644ae1a84a22c90d30ea0f33740c153e4d5051167c88b639d592ad0d22330526646e9e04d23669b79cd039bc453e4348d94d86a2c8d94d86a043e91644b1d92b502367384a7e22435f224e8dc244fc44f93a8c316a1cda69f4084ac763dcdc2de7388bec4d636d322655d038892d8dc153295))
(u 7 11 0x8b40c485fe9ba84d31fe8d87f116ff2429f9bbd49b8af12eff59d460a384c5c84c76965bc4466f5f05ac74c95193757e22ff90cac2369528e5628288cdc1eb4997c6e42fb14190a5e0f9529849769890d054705edf6432f7d8812944252abd5a82f49b6518422cbda0a25930d0fe4dd3e29f4b4387f2bd46504af0fe4fdbd5f908a08a5b2c34326835ec6e5f19))))

set_option maxHeartbeats 0 in
private theorem b116 : ClosedState 218 (0x52000010000000000000000000000000, 0x2000000000000000000000001fff441000000000000000000000000) :=
(br 98
(br 81
(u 7 12 0x51623174bc285494ee7e1eeab10a5ca2e4f1322e524434b999cee5e302312a4a4a8261938a73449799e8b9bc64186821e49d6884e8ab6d2e50950c94186a243461a093b44c53a2644cab815b447ae542276c09a434db545689472673749c529733f888b2a8450abcb0a7a286731184cacac89cc44d1869390d2a13453a1ec18aa2564c28b5c86107743b0c38a2217d428b345571f)
(u 7 10 0x28516a708b8fb0c4f54150aac4cc565572f8c8d12864a29461ae447aac3dd1e2865ea795b4c1ce4e818b090f4b2832f10a2b67f134594d08f9c62247ec2425433909b9a47d8c88b1164395d05eea912b47c11f2582d8489a1b413891947cbf24f1388834a74378f6b910936916ab50844e728ce048f84f8cd44465ee46493a7a50c960b61095c65ee55d3d89d0502af))
(br 78
(br 146
(br 104
(u 4 4 0x12f85b4c8f91942666a3)
(u 6 9 0x8c85e8ef5f41572910ca3e90246523412ca2667311f596c3393e8730c55a0ba399845967a34eb2315cc8423e5720c54ccd0e4245cb4cc70f64dabcba2cb1547c3bccd4615c3babd7ea1))
(br 140
(br 153
(u 5 9 0xa52763de8b7f01dab4c0ab285296caa2cdc3a859edf595162a52a9ca893b9ea8ab9)
(u 6 9 0x28a82b3c53e5624250a9c51627419385c94f4f22653d065f15068c9d4620aa757c7c50d1305757e4f6b45893a5f4155861c9d2fa594529e68d34b28afa2d0656f7))
(u 7 12 0x1518a921b0ae44093715ea74482fd6c1466db7a9c82cdd422847722d733d3445066a485722765055e8912245e42b9105538b98a8971f5eea19e9391429dcd5a31309ad857249d3316182bdc284ee40abe7a4d5a31f2569a9592e5714885795535454455129112ba2a6a8a9868225745099a4e568fcd5a30d)))
(br 99
(u 7 10 0x444af1169da3445e428884598542a5024d1653cbe3245c93a5ea70a590a82939288b13f92a4c97a9e27150ab1a2a0d2e3248626f709bc465a97857c8527212688ad1d455a2442a4e832f8994352c52943473172713dafcdc2b6822caad909a22fd427525e57a9c828d64f4d13c8a55fa4e4b0b)
(br 87
(u 7 11 0x1111c411c4d9bd5a1128da2a04928f78c895ccc95a4b0b3dec249412f27929d48914189a32f7a9a3c285ee4947d4980c6671944aac1b5054488a9b45552655569354947b97f154688c94693222909228942ae43a8ad0f28da08750ea8ad0428b15a0a3502154a50569cc97208e27588875283150ea2e62a8d295230d)
(br 81
(u 7 9 0x67a3e811130d1095090286acc4562e256f768a12bf1375b8a4a05662255647c1163d8fa4c24d1e22b5924e3ef75ca145c9174485ca4c27b5f8ba262a0615c8b999a2cc37ba9423d2f998d14259e1571924f131a284cadee2deb94362a29cf743434a04448da1169342ae422d2644aae3ead)
(u 7 10 0xab08742ae47f11795a244bc855590d2432552c2c5e90d1164bae4c35282e6b6a2e5f1925f2b55bdc95972116ab116b952a9c8a895bde268f8268811cceb370eb61568752e2b0881c2e837921624f0b4795765141a2c564a19f2d0cf3aa2a8b03ad966e21556f78c91508b67cfd3322a2b4ea0eb1152bde1aa9))))))

set_option maxHeartbeats 0 in
private theorem b117 : ClosedState 218 (0x42000090000000000000000000000000, 0x2000000000000000000000011fff441000000000000000000000000) :=
(br 81
(br 104
(u 7 10 0x11999a8e4967f030f54b612436424cca9d2e332f05b9d9094d841d4d450d33745c9c9f892cfcf624d2da593f9dc4c40c3dcfe1a2b4b5409194ec7c2055a2645f9ed8a08934d65095a834cb4a4a331f065a28a7d064b03469490d64ec5f3dc4c328f6a0c04468f640d49a0c950b1b)
(br 69
(br 134
(u 5 7 0xb2a822cebe406e65b27e456660db3f2cea7cee068313918aa93492737)
(u 6 8 0x1958b3f1013d67e15c42a0692b3034ad67616a658085ac650144c840ce96236b32d81b12c4664e8f95c9fd2c274818cced0703))
(u 7 12 0x14e4eabc30ab48d95313d3f9dad44c87b53841abc1ea3b5650141912b50b6ad40c0c8986916a5b9d886a268fcfc8fc0c2b67f3b1139fa074b358818ca8cb14308819ad32bf0539a67692909282693aab636212ad2364267ec54daa41c501469412341c51a3b7f87a835bd53246d4e84a343da36b52b88cca44d93f9dc34495732d97ea5c6c88cdcca2b42b8f6b516f1d95280a3502b3)))
(br 87
(br 144
(u 6 9 0x1529d0835a94a2d49d294cb0d0a586a370121a43497c666613d5ac3413d6b19a093f7da24264918c8b31328b5a8819dc1ee32bd4e8894f50ab904348226d03873784990479af8414b9f6ad)
(u 7 11 0x3dc24e273f17393a361047917502122b52157210492c14f79a92f414af907139facc5c4ba1168dc65ee4949792f49ea7198291b1722ce373504ba04913dd4c424f67dcfe26bd0915c9278c8b8a049192c0c46d1f408552744542362a71a089728315809e65e1671b0fb80a222a496c26833f89854d04b08459c4899eccba0a0499a371111b97c05ef0d))
(br 84
(br 69
(u 6 9 0x4863ed1236a5a5e90c94a08cb4ddee20471282d197857ec265346430d10334903a58a4dc5413465e236274ba359964224e23e66cb7bc6493a3643834d4d0b9088f46dee2d44d926c50e232af65f01)
(br 77
(u 5 9 0x2424fd7f1b2361665067f1b5f82b6a69fccc2f4bfa39664dcfb9fc6e427f17a4855a97)
(u 6 8 0xa70739388ccdc319bdee8f2025a83a9cd5a97067819ee1ee8d3facc25e267b8599165e206c510e40cd6ad349133dd1a93)))
(u 7 11 0x344909a3190d1569730d027a7e9765839a9c9781881a9c2751e5392ecb14e3d4894ba0d7a13b2d8d69710318c2e6924193d2e7b6883fc6c93a7e2d8ff03065a0d4a1ed32f759890a02b317a112bd1728559a6449490b2d6e9d21a32c3389e699083ee96bd8d85e8d2d10d32193a06a720a2257a0fa8711924a12f7868b90d21964f9985648319a0a26420f646e5e5b214a48812e65e6968a5d16b5))))

set_option maxHeartbeats 0 in
private theorem b118 : ClosedState 218 (0x40042000010000000000000000000000000, 0x2000000000000000000000011fff4c1000000000000000000000000) :=
(br 160
(br 134
(br 72
(u 6 9 0x4686562aa44592e5fcc246865a2e7ab513a1dd8aa32268da662272fb99474fd4f2172fb1865908812cede1e4712245a93a4699676af)
(br 78
(u 6 10 0x5e98444a042b4871ec93309554f503590ee308bd4085d2a83babca91f645a046120d14b3a4a9ea7651d3f89a9e22453a26814870225eaf95ecacd4c0d54208c36513b97cf6b269)
(u 7 12 0x2bc0a722ee211693ab9555e18512bd07916661518c0a041c68a7a9e55e8d08b35829a7b593c84b916616389e985460e2565027957ab4404f21851240881a8c9b0bd4490297208576776f45c9792fb7a2f810bd4493d1ee8928c9740d64d22fb4b11740ccc0bf5b4488118e459c54f2f7aad45692e1848ca92811c44592e690b325ce240906b20864b8b4469068aa9)))
(br 122
(u 6 9 0x1ff3f2f4459492cc44a05462f4815bc97d152957c5c929fe49451a0451d2653031022ea61a48ada971792a4e204bd4fc53d765ec7)
(br 146
(u 6 8 0x2069d22e81c6c81827ab6923fc53e071b348ad4ec1d55b4913b0320d6445d3f07159d3e074520610aa92f4e211aa95098a91)
(u 7 10 0x4855b5512962d241031b8b95963cf451521aa8c718f219e91ba4c4c93849d8e5511b93d6491a49338192f16640d3b6f15a277813484e99416ab6b2c7056a9e76ff90c6449e360893150abd09b8d95622c972065ec6c82b51555e96f9aa76b211232a34beaaa4d420aa4ca9d3168b01))))
(br 128
(br 151
(br 165
(u 5 7 0x1ea294f55ead459a1aa314a7aa8aa9050dccf58b8f55964a434a8cd69ec7)
(u 6 9 0x13b5453326692933908a2a34bcae2aca742f6b2b5868408d6c5aac2ad5e63d6c536e6102a32d4a97ac6e2f5507bad85cc847b87957c36764d5250bf6395f174cd575f))
(br 97
(u 6 9 0xa90f23d502b514e5a94654a3422d46434ab5488b24e8f63a9409b8fc35214598e47e2e5353b4d6069d)
(u 7 9 0x10ac72f68f2710a5acd445e429295f52e6618eb91eebd14e49df692a96ca6924e51d4d9f893bee6a494fb9d89dc96ee1255ca14929f621afb5792763a9431d4a22572b5b29ec2ab0d7b89eced17928a3a233f147179393d0afc367aa5ddcc8a7b8999832d150d0af8991f7b97eb2d7c86a8a5cd2e6a8d)))
(br 144
(br 92
(u 7 10 0x6113b574d6b514a214c2c3085a5e815a8c75282f516790bd45a055aa7095a32554095a1e54a1f662c6248902af24ac742a4c528795e9462f55e4be2e4fc5788b31e7f6542df614e7b2cc810453c947204ca0343d34a2d6a8912545cee1f7554957a0d3654bd0b0d220d0ac30fb3488230cfb494c27b6392f0be9318697a1c619bc929f67b2be1a71f4bf165661a19d177f9a5169d)
(br 86
(br 172
(u 5 8 0x10d23e9dc943eeb64eca529765929647da1a8914a4cc63cecd3190ea43482528c715d9dc34d349)
(u 6 8 0x28f55524574fb63a1a691333ed25b28b2b1cd36d0da34cc7308c70c220c35192ca94d26ba1fe0fe8563d964aa5))
(u 7 12 0xa714a7b16a0a269564914e86952d949989313b3b92cbc2b2b52967d89dd7722a52084bebaa52d6321a45355934a7423c835498e3ecc33b8b513d4eb0caf45a94b30d1fe595f62ae660639a69b7742e7a3127b42c0f74d89beca496d4186724d4f3386a24489550c363db491428186aa46525b6954267554f5955b6de44d3d4656d7f9a492a453a1568b2bc526da30e7a92b1d4aa1)))
(br 136
(u 6 9 0x11ba4acc3dd1abd45c5e98e4d62efb18a2e6aa316ea0fb57db57e5b5550c35c91fb68af31e9f498296d9ecac528aa8c77dd251a22495a9ece4a5335f8524a795b1e7af5)
(br 140
(br 168
(u 6 12 0x29ea78d94fa5cbc9493b5e98f49057d3e52979651732f5e94f30c05a9c461b78968e1ef47a7d94b8aba9297b24a77a7cbd8f2b094a9d25bb8488a330a9d25b288fa8d8703)
(br 184
(u 7 11 0x2574d2662a6574723ea7cec4e53b2de49caeee7b3024edea8d30a1ea61ac9593d552c305654f4f05553adb33868f55b6572f25e1869227699ddcc38182951a14f53b1cd37715214a8d1a58f6530c53a4b2f95a841c5660f794a36a9958ff2569dc6e06035a2d0e4bdeeb518629e5ea3276bbaca2d4a797abe1a91)
(u 6 8 0x11a61acc5a851d5f455ecac5791b51c0c28e7653c9ed665f0d25e4e4b28c382d56564a6064acc34a692a1)))
(br 148
(br 80
(u 5 6 0x14920b6d15129f71a5bd43d451d4697250f55490b1465fa358efb)
(u 6 11 0x1252b30d13952696f51f6051c5c51cac5ad25ea2d45ba8e1b4b0c554a1afbb8a44958fb206a4d2e4a0a363bec38ae227f9111b8522f75a4d2deb51))
(br 168
(u 6 8 0x2f42cc30af6deab3fc295424bdeac724a17b7d22e81d7e3e2cb8b18e4957a9adbc2768129e3caf6aa64481b6df656b9)
(u 7 11 0x5398af5145629ea4118b4921a7aa4a8590d3d65e712561732b3d47b93330d470daf9f60520a6962af5f0b545d2ef22d4e30d296f5095d2cfba282fd5e51d7c51d2e1ac5b8a449585cd56fa30c95cbe9a9a8bd17abeaac82aca9a8bdb7afab93fc53cbccbe56c7c089ea267a8bd4edbc5393aff1255292b7ab1ee2a1))))))))

set_option maxHeartbeats 0 in
private theorem b119 : ClosedState 218 (0x42000010020000000000000000000000, 0x2000000000000000000040011fff4c1000000000000000000000000) :=
(br 123
(br 90
(u 7 11 0x8717c90bfcaf2268d91b97c043fe6e05f2ee4f9fcb6262be362f4af97c345250a5e87f3fd496589757cac4ddfe5465e2832b05cd250a5e95f2fbb8af9fc95a6eff24eaf17a5790b2fa6c6428cb632c44d6c9ea6b1b4181f196839b843cbc7fa3432e32c34b849027986deae8994bd445ec9e7508927a2d571f)
(u 7 12 0xc2a104fa5a72284c28d2961e4509b672444c2a50a4c6e56282ff89897ddd4d8ca1426a488b71f0ea32c441566aa14694a21c31914958d18d9168d0ca4658e409ed0aa326a4243b9427d3a8426aa651553e80ca6b86d95227546880cd4345223ed950a4447d1c494c650152aa48f8a6c9d962332f153bdad71f44d1644e164bc2bae65b21215d32bf10221572979594122c2fc973aa644ba9e36af))
(br 133
(br 87
(u 6 10 0x2fd5fbdcbc242969bc89d7e3e2837b1260f98e8b97d5c12982d0e3ea7c0c13bb4ab66f8f8ad9d44ba265e4169f1b044a0626829012e64210631d1b37dccaba5c5cd7e7b27)
(u 7 10 0x86cbc45c9c4a52d3fa424b57f0314e0cf2f2b6bf3a8a7afcff1b08d99c1fa5e3e225031698188942a2ca488597841afa5cde25b031032720a8f905a7c6cfeb520a909214dc5d52d3cc9ca5a6e939febe2969314a51509468894e50b375f827880a16d21dc1bcd697ad9d4a70a4b46f222e2e0ab5ba0a241ac52f0aad9e4de5fa4e5ec7))
(br 128
(br 90
(br 151
(u 5 7 0x1a24dd6d1f22e05f5b2de57a0a24c297a25d5ea712e52d463d58e5bc2b26e366b)
(u 6 9 0x49c566069391b52e2e49ebe7f051d064eaf2b62b84f4488dbd44f3592745ca0c6cff3f1468985caeea99ec4db0e431f))
(br 87
(u 5 7 0x24e7b14646d7e4251789a3489a2e93d042b8506f6794991b539132f)
(u 6 8 0x1f4ea46c817aa3455a14a507b24b2f5286b24c35a821ac93979147b42b1c1727b428b78d6868a29543d94ef58d95c3fa051aa3)))
(br 143
(br 68
(u 6 9 0x2a72740c1bd32485061722bd9437d4c4bcbe931b11a5364e16a579f88d1ec578da8c86a3629e7b5c8b54082a903630df2740caeaf)
(u 5 8 0x2e490aaaafc34f24357eaf14d40c4192fa4c6d6a2368d5186f165379ec89a348dcbd5ea7))
(u 7 10 0x46d22a125a49e2ef50a152828d426d2128d9847a9e51ac714a25f3925ca6c9d1aaf236435172231b7a99612e8157ad43fa5e12f3da942fce28d638469e44ba06bf57897aa43feee61a5e57a949793d0bb2f6392f5793551450c944bd064b92fa5bd5468d0627a9961fe9e0af037f95e50491204b992eaf97ad54f29)))))

set_option maxHeartbeats 0 in
private theorem b120 : ClosedState 218 (0x8000000042000010000000000000000000000000, 0x2000000000000000000040011fff4c1020000000000000000000000) :=
(br 128
(br 84
(u 7 10 0x2fc47b2c57a4c1a58aa30d21dcbf3465eab08d11a9d1365f9164a504451a4bd234ea26d6a4bdea97171928ab458a69f44951e25c6b259575324a4d5f7653484f55c654688b0ee5faad4b4b4ab97a32bee5ea5)
(br 75
(u 6 10 0x18ea303da8d0a528d34eae4077249d4a507940a761aaf0d326d3a52aac6992f44d8e44cbf57af4319562274721c45a082bcbd559145e8ce5e344bd4688b3d49b29241b44f6b5)
(br 82
(u 6 8 0x2f44d8ab45ad48183dae4ab45a8c5e8bd93a06af16f429212da5e8f68525e3d9869654d2f1ee4ec7)
(br 61
(u 6 10 0x47d56d3156c712d47d3a0f546b457e05665154c5017d95350db4d68a1572a30424995edbce62f4c742889af64e81abc2bd3a1a2b908b479f5561128b05ed15188540c90af536b5)
(br 68
(u 6 8 0x16e21556d308555b1c8988540d7e3cabc9a94d4d4ca1726918e4593d6895d0a16ed146a8c40eae2ca5722f2f1a28d9e81039ad04662ba050eb5)
(u 5 6 0xab17e2f556c712f55a7415eca2fd1a2152797abc55aca34832a745ca165e2fd1aa3))))))
(br 98
(br 61
(u 6 9 0x8b24481089a2e7311146579020b51bd1cf745d042be0a143292571151c0c445a63ec56d230957af42ada62369b5a87f2fc2791b2f91b5fd9c7a89d216122f0915f86955d3546d1)
(u 7 10 0x4a51110d948d12f6222f488b46ca571619c8a4a1a8b346226913968cbc4e6225e8872862e1dc8b55c9ca968786d045e8e223d0d489424bc54b0e522a44595269152c388a94445a6594458ae4448b534bd5e32c34a5eab15643b0d52214634cc30ce288c341a51610d48ca51161c0c585224a542184450fb43b0e22a912f96a1225f6705d618af4d9c8b295c43b0c6988b45466d))
(br 123
(u 7 11 0x16565425e43091a2344a988c7c4857961854d544f66aad2e612556820a342d9545146890bf519ec61a5da31315aae8ad2744853a6d224aed14ca2b44455a5523e659a8ab0e64dc6daea963452ead03ed54688ad39957654baa4ea0c338ca464cb0aa6672126e96c454a14aa593caea96612a42f434a2d5665a5d6b0d)
(br 143
(u 7 10 0x8b2ac4b9375289ba96ca692268d1720d142ae546579ec9ea0a0dad10dabf4f4b2987139c854d4cc30a9868c35ca944ccd22a586971a27b90a7482939909172ee4cecaa9a2c07b9eae50a46b454622290a64a9c5d5e484bd26615765a4b449e844c9f3940cf620a908e44ce433db291124f21a9a2d6a89)
(br 148
(u 6 8 0x13d4ac52e0632e128bc942bcee408af1f661a9440ad64232ab5496830d0928daa984840eee7b2362228cbf5047dcbe2e1465fa343d8bf46c4452c843da4a7ad061a93)
(u 5 7 0x21a891254bc244352e344579a3654eede11b4264a9714d86a955321))))))

set_option maxHeartbeats 0 in
private theorem b121 : ClosedState 218 (0x42000010000400000000000000000000, 0x2000000000000008000040011fff4c1020000000000000000000000) :=
(br 187
(br 144
(br 128
(u 5 6 0x7716a57af44788f328ab26cfaa9125a3a2e9b8a5c965ec7)
(br 146
(u 5 7 0x27aa70af538549f4b94ec7c4f5161f55217f470bfb18bfa5cbd8e4f55f0b)
(u 7 12 0xc722e527bcac2646d4cd171f12e094906eaafb1c7f93925e3e8b5cd845798e256a714663a257259494a3e472668956d2422d4e17c4eae418516a78f8a931caea668b7bc645351229c2e6667da749ca0689c284114e4e9645353ab91f629e6689ca8a3a77871492f97215e8b31d4f5d3ec116d35c857a2d4f33b2c343fc53d74fb45d8e22eafa3c44dee53bfc8b8afae6662d4d3aec7c11e9753abd173d)))
(br 128
(u 6 10 0x52d2e26e367b95e252754962ea912e54dee57af45f8b91526551c0c46e5246e5a24c5f9ee6e17ea792d92c348d893a5c5e5ec7)
(br 136
(u 6 10 0x4de673d0611a657ce49745c341731962895b160a5fc0c7b8c63de1634caf3daf43de1a44c57afcf762aa49c92b46d2e4acc20613ca0aa794a16435eec7)
(br 148
(u 6 10 0x1470306d8caba46692c7093524af6395221692857a9c938cb1ea271296041629ef190e317548715847709e309528b86849274328e262dc43b8db5181a44164859b58ea1)
(u 7 10 0x31d0324b1710d594c244847aa58a2f485b1ea2710c55ea0613a47b162e23f4d5656113a62a5aa5dc61a9115e3dc89a4b0b63a8469862a8e06638f71ef51388539947b9c40ab45e061a3dd7a8917a1dd524349d1948f45b15222bc3692b7bb1d4319)))))
(br 173
(br 99
(u 6 9 0x24aa89430b1ea2bc9342c4be17513890b50ca46187d9ecc3949ee434fb09e93b85a3a5f2585c843488ba4e16129a7c6cf623d862971725aa5c965f01)
(u 7 10 0x30d2fa5a8c4ec4f9c92eaf15330932122c56195f57921242af13261a8cdb032022430d3d425d564dc056a4447ba164963f21698910f63de171115b2120642c055ebd10b9487b984c50c362ca5223d425a45a98fb85986c588832c829d082328b30d9087726c3b84f2c84f3ea7499946579eeab206519ee3ed5e6527692a3c81ace194ea53d4592c6e02a9))
(br 180
(br 128
(br 139
(u 5 6 0x297370a3a9a3431eb22966b94c2c52e5231e7ac3116519496395f2f)
(u 6 9 0x495492264b46d8d92d8892d44692c717242d8f0313d44e5a29a7b1521ed8f6517a81d4c5498f0b9b94b24a9709488bc99ae9e92aa65f0d18616b2f7d93b4be4b21))
(u 7 10 0x30c44efa82c2c57830c2d8ea126a3d52540c21a6d639536138885b1d432917e31d49569ea0c785afd131139694f9bbde1a206af206a32a58b1110b95882a2e3e42caeab6c2156ad2e45cc2e922175d45c29d0b7db1e7a09ca25855ae1cfb0b913794966b35d8689788b538b94ec7c27463a9d720bac750c2e4b21))
(br 128
(u 6 8 0xbd2062e54b40d16a3206af26ea987da9f1b3d98622f4b97b1c21a8dcbd16234afcbe664cc8d1172f8b88198f57232a599586a9)
(u 7 11 0x1532918a7a91740e522f6335118a4ad1f0c5a5dc61a45c4dc3b9174bc0c365212f0d2a43daf44e8ff2070d62dc5518ca445798ea110d7b9032a58a4350331eca31c2d5ef533d82fd654994f2918e89468a71035192d54b15871123e575337b91923f5d3ec9e95f86cceca23e7b94f5d3ecf623f49464949f699c365e1f4b929c19641464fa5ca758721)))))

set_option maxHeartbeats 0 in
private theorem b122 : ClosedState 218 (0x42000010000000000000000000000000, 0x2000000000000008000040011fff4c1020400000000000000000000) :=
(br 75
(br 180
(br 143
(u 6 9 0x80af4aca0b030a2bde2218675494b580c344e88095a5cad70e2e4852025cad434ab6ba5b480d645393ab992c842148d518bd10d499eead69851d7c0d2a75cd256a03a906b25cc8422ebe36c053ad1)
(br 128
(u 6 9 0xb59d890c2d1b96a53472be42c46adf1b478d15fcdc9086d524a3dbd1e1ee7f23ebe57c9c2d61a28b0da08851a2b58497b49c86d2e4b2f)
(u 7 10 0x2d50d0c240942c70f55ab444692f1ec3dab481a1a8d53897c353b290b5908b5688d10b97fa8b1b1a31317a1046d68c265613b81424b39174513a5e8d1569d48d88b978cb2be56b586bdc2e64263842a849489d214b590ae656514a297a4e9d4486b22bd2f89ad61a2fc54d5e2753d1732bafc9c3884ec85720ba9d2f5432f9293d2fdeb0b)))
(br 166
(br 90
(u 6 9 0x998cc5c9564bd026923411f45906422250268a749788d4852f999495dc7b2352f8f81a6428b31c7a8d2d19ea9c409121a572548915e8a909e31a56810968da2e1a28da2f7)
(br 78
(u 5 8 0x10520c841d61a812668fa8444d099a8909f5450fb353a890ccd0b0111e3d82cae50ad1)
(u 6 9 0xa12a4a29017a87b87780cbc691eceabd057c061a435019a82447186abca93a82f5530125e30d46a77aa3455912345ee11235ae60285)))
(br 143
(br 104
(u 5 8 0x5697255b4c12644ae50a46a8c4d91b55ad492a6a1f4b910e36d664240e729d)
(u 6 8 0x2664dd4d2b266486aa969dca98ee18cab9de6a959252b4b590aa4508f74162218c7724a99d4e021735d25e34ccca98ef2590af49c935c8ab28289d2a76d03ea6cbf92d664303))
(br 151
(u 7 12 0xaf2a47bb4446d4e859a61eaa90ab3091a5caf47ba02d1bd880af6a64f1ea5792642cf75497a3dda32b216216a9a5896c942bd3a80c3666485ee772268d8a129c9394838d4429deb41157a090250cf4bd925a59dcb985889a377950486c9427b2db7941abc2602c7)
(u 7 11 0xafcad1b4a45052d2bc2798ebf8dc0413d559092dcf92b20b2d18e868fe80c86be31d7f0b2164aeee3786390b3790f2b3f84f6233321637c0ebe13aa9216c75fcdc4360613b90c36664ad03266a90f594b1d4eff01debf3386a2613c6898e36345091a3412370115a2f4acab6ca13c635ac36422aa56972bd3447f94157c3656f7)))))
(br 68
(br 173
(br 99
(u 6 9 0x505392828d896d0626f716f9a913227350e230c36829cc2c10352ea3358b92f2072d8dc0440e360a1b7bd62e5050186ca440d3a3a87dae5599a87dc2d014289d23c3da9d6b21)
(br 87
(u 6 9 0x13914148702484279476f8b85ac841f49f419ca0450636487021575f9ef112df214291144d0d9caf447d7e47e4303)
(u 7 10 0x156bd3448b8a78183fc04390d22ad22809eb575e88d8f6a715721e069b2ada2b515a4e8f55a8ee47d112969cc857a09eb52dc5aa9cab847ad49d27aada20bd5aa6cb71218fa9e06d3061b78f5a58f547c316725052fa59de1a22e2fd32539b48fa06060c55b8f51a56a7f1565c96a8f28a4293a2571362afc8b861339ee16b010f555b149f2f05e998c61b4a142a0629b039cc7da2a3)))
(br 90
(u 7 10 0xc6429d0e2a70818c6929a8911234127311868cb4cc5793d34a9cf7206c391b99c7e428b14e4863e0ab48c65eebd0f616f0d4643e8899962534cf53a1179cd44439ef410671eeee0d33da0a5f215391740c1ce1a3d51f8bcf546811460cf0d1eb3d53834a8d8a7b8458f6a70872ba6cab1725252134a8e3ed1)
(br 87
(br 144
(u 5 8 0x1227520204f6397b5532a0a9d22e7d8571a66685)
(u 6 9 0x1dc8b31297cd47d9175318142a4e9ccac4ae3229e268db1c8d88dd3c2aa032fc09111ef419cc341f57e82c0c6297e31462a3e57a98bf44d3da0853a8cbf44d1a1556f20285253270aa40ce65f17))
(br 81
(u 6 8 0xc70a4a71429386927a06121bbae50a10b4940d0d62a2c4e836adc49c9793cdaab6287b2e48f8b934add0ad1)
(u 5 9 0xa7116ab1720d645a756e1173308fa749f1727239b455608b5ba748d53b4c50842a75562f54ec7)))))
(u 7 10 0x62aac1ee8d53b1c2e6023ec3dda2bf4681cd22d162a8c234ea7b88520663a3480af52624e81a354e113408fb48af58aaf15651809ed310b1b4d88551b458a0f218c441e47d459c440cf2d1081ca51a1cd0345a054eb50fa809425c9194058e3143990b015e90120a51a43198192f0c5488b53149f390f75e8cb459cc51a430386842c048ca36c514ef71ee2790a81c7da29d)))

set_option maxHeartbeats 0 in
private theorem b123 : ClosedState 218 (0x42000180000000000000000000000000, 0x2000000000000000000000001fff451000000000000000000000000) :=
(br 90
(br 69
(u 7 10 0x14724607190b64285ca1503350752d8652e51b2dc4bbfcd31d0a4c950a466062e51917256637498fc144e85d4f94b20c8d89516e7993cdd4e0ce429a52ebd1f614f3347e1a7f84f9a4815c854dcc6f2e6973ee3627f39146202794fc9c524fb34a5c3dcea34aa66f11)
(br 81
(u 6 9 0x26e8d8536770d16f1b34c443d91e0ae7b8dc14a0a6a5ad1d4d4ba0731dc6d6e8d1ea47e0a9a8a0cee2281)
(u 7 11 0x81c2ca700fcbb372d9011d496c961649cfe2233b2230b7ba7c2053b2d8753589f10f334fdf69702dd2c27d7a88c2dee13a7f8189f13a2453e7f8dacc27cfe11d4d5112e9029f398b310246e229f7b816cf29d29e0618d3b01cc74267d88e90c5b9dcfc4b677032422f63227e4f27e261bcff8ed2c8e89527c1c90263a4c6d2e7b)))
(u 7 11 0x8b5ca5d7b19166236b35eafc0eb4b8e8b7a088cb0d2e1262e51733062a6a994765a88c6df6222f710b81a1c8da5c8d90e234feb30f713295092852367588a6d7ea91520b762a0c1968a2de4a8d8c91b236b707959ab446cf2c5828399ec89d2c1ee3e99a6c2562212534a560a2224d111629a435a153224a5d076b746c6d7ea3))

set_option maxHeartbeats 0 in
private theorem b124 : ClosedState 218 (0x42000100000000000000000000000000, 0x2000000000000000000000001fff4d1000000000000000000000000) :=
(br 124
(br 105
(br 98
(u 5 7 0x930639e532a113a4f8a2cac51656274ca9c1e51e4e87ba14379269d4faf49f89f8b89ca4e5eab)
(u 6 10 0x2568bb0c12b6f95adc42ae45b9722f53b331195ea5e0b98ca1abd95bdc8b90d446560ea2e67a8d0ea16e8f2acb99ea5427ca1b2af44c57a11b4b5ca764b0b))
(br 99
(u 6 9 0x2b4c30f69913e97aac8c91989bdc928b39b8852b497c4c4689f56c960a5f8ad275570b14e5f8a72fd3e2841cd7e9344556c5)
(u 7 9 0x494928bd8590d4bcb49c8bda5849c36568f90b4ae26bf093598599734d4f8a147d861225cc9449a8e5f8594bd157b1911e2de4e276662fc4ad7e9f30dee16f3720a5fae44a9725f85b97e9544aac40d7e9d8f9050b79ba841cd0d5b88f2249d4f90d27532bf095c7d6e0a24acd26d23e794989ccfd2788aad8aa3)))
(br 94
(br 105
(br 75
(u 6 10 0x3593e992a22fc9a2f97226512172992427b4ec7c2acd623eab27d2a24c9f5fc044fd163d87b0694be42184459d66f694fd5a1ed3e1ac8ca7572f7)
(u 7 13 0x3093b1f23e97c2c274ac9e5564fb14a4a0242c81a742fd4255b16626d0ea4e9ee1e49bc658a27e0211d3d4919c9246913e792e63e42c85861978798fb166256c90a7449a22c53dc444934fc067e7b18a2ac8da7e167b91b4860246c88ade8540c5cce63e284b70ae379429b0611ce563b92f47c9eabad8c53dc45d3990c0436882c46de81a731f9f888a36c529e97c2c9c95981c7e6289))
(br 90
(u 7 12 0x2370b10af7109809ef3f0308bf39dbd4b8d88313a9b8189b7b8a7121479035fc2c2ad1b968792229ca54bf9bc7c445274dbde9a2028f9277ba6c24f1f45aae7e891394e891448338ff1b2730385845c9c3fc6d038085513e4d88359232a4a449390b097bacca693a19c7b27426cce898f89c86744a135b0de88903691352061212cab44cfe022048510a2351e9b11219cd28b2bea49edee97)
(u 6 8 0x4d4959bc17d26b31329f2124266ea107fa3566264a9a5f852ca08275acda4af8db4d4bc644b95924c9ba72ff13284cd566bf)))
(br 76
(br 89
(br 78
(u 5 7 0x42d1f2728088b7b863cb55631ca325af75fcd480a162fc93126214935fcb5ef41)
(u 6 10 0x3abdc2ad1a42c040eb0b3dd1a0df1b12c3c9ed01049c165e5fc2c8287b5fbdd0ac710111f2aa248fa9d1a2248fa9d0aa3))
(br 152
(br 98
(u 6 8 0xaab71464eaac22c1e54288aad8e2fc0e7413caad465f03baad8e07626ab439aada651c93445467b)
(u 7 11 0x698ab58c42b1eb19152163cf417e891128d14e2fd12855184ba9c5f8855ca25a71f06d16e5ca25a61fc3c9d45494e3a9128d0939e86d3a8ab44a545fa158f0b152147055c89505ccf48951a157e22282a549a91b88a345c9525fa158ef7085618f742d7e0ff24d7f330f55fc7e3a1eac31a6b92fe6a9d))
(br 159
(br 75
(u 4 6 0x4d2ad3ac313ab91014682fa4d0a2a53abf)
(u 6 10 0x564935fc051141427cab23e55b0c42afcb9698ab638c5202b91ee216022731162afd467b042a3eb72e5a62ad8e2021f63eb720ab90559c89d8181ecbe5bcf4a142afd4689))
(br 75
(u 5 8 0xea9aa0ac71731f172f70ab20a4b4f655a9d8623a88b4c8f9ef055c821547013dc54a757f5b)
(u 6 8 0x6b5b93a10b8da3eb742b4c13c5f5c8399fc559a71f5b82ace5030ae855fa8c28d7e558bf2ae6a3163ac7)))))
(br 91
(u 7 12 0x8d2163ea714e62a8c62882cf5a6548a93167e6d011b5f9fe160febf80a3552b3095474ea19c7f17e734684d8fe2ace71b0bf17e4f4dc0c0f273938559ce360469e4e69b818429d4811a5174d136558812360226cab8fcfd6a1022acb52a51b012365591b1cc652ae222ac5182b144765a1833294f119b89f474a4a360b1f51851a548d8a32d66a8d08d2154228c8fab6a75ac448fc15a689)
(br 85
(br 136
(u 7 10 0x2e4c512a53434cfe0212744a6295858a3cc439a4e9ccfd8ac7044a5602061449743989fa264e6962a8c5398a272c59f845a9d6611a47cd2a74b8ada3cff116829a71f07e3491d808a9a3a5f8fcfd12b5216174b39168d17e758092d0d33f08b2ea258aa9)
(br 130
(u 6 9 0x12f698b363c2c5190914731368f628d12c50731675d25e364664e31412ba4cfede93a25460449ce936f0f75d0895ca5da71f)
(u 7 10 0x2d45a98e99a9c7a92701166bea8f0b0b96990142d8e1a56a29c9fc042fcb93d83db1d120a997b1d670b0a99b8a9969a71f46cd43d4bf2d53a2cc2fd8f3749e160c74a9274926a498d32d112a6966f58081e5a6811a4ac9fe7b18e2d4d240a258a22c9712ea90ca95a4e4de7ea30690d295ac93197b4e3f1d)))
(br 97
(u 7 11 0x10556bdc82a9c13ec55692f47d4ed311a414444c28d7b86962a8c29d022e5355051a9d11f4e8d33162210b53b1ca3828c52767e6d0a3628a320aad29dee2e44158e51a9e9a146c5088b4d5af79f9ec468859eea16388c84e9fd7e8d54acc4a8ea20a611d5ee06982a546997254a354e47c8111f8e8a99aa353a97)
(br 89
(u 6 9 0x25a9aa344242e856309e6364b88d1fe47d03050f284973117bad42048d80840cac8285f88c6deea3)
(u 7 13 0x9bc2c88a0af73144eae451afc858a76297e5c8bf2e44e90b47e3a0fe539347f9d4c582939236a747c8dc2c18a6942bde22b5a6834a12c52fc80ae44063a424f782834c7c474f25cc04f788ad67e7b18a5c821622a318e2668f9ef1151cc4475052e92605f428c523672a32a6233f5fa2412aa35f82067f0126a4ee220bf0921255111419a6d21030507534c469af75a91f404256a382bdd7297))))))))

set_option maxHeartbeats 0 in
private theorem b125 : ClosedState 218 (0x52000004000000000000000000000000, 0x2000000000000000000000001fff551000000000000000000000000) :=
(br 105
(br 80
(u 7 12 0x117061da555c09172974fb0c544e6db11081a5c744e4734993988c2461836d742fd325549897c54584ab0b26e30e97175285fc2c5fa9e186db1717a17493c0c268f2507bd3e5629f4b8b9475045555d208612ee065f191338c903888a797f2512fa5ca61731)
(u 7 11 0xaf15ea52624c53e52af44ae121ad3199888954379ae2eab20a2964a4550d0a7274de1971952986a21445e95620719529866229455a1622b922e1bca58c91728e85c94c08c319a0885c951d0a240cc31998881c645f8b95067b2b88a6494a5e2071d9882169265a22ab22222229a088532a0a23a9898498cf4f2a722e9ea5e82abe5625eab2bc267179ea0a4adee08ea169257a775197a9e3281))
(br 80
(br 99
(u 6 10 0x111475270659419e904ad9b90927a56c2e0a42cab5fc94979312b449cf60a4c498a24a49472a662ad4f66e42cab5fc4c8ba7649c93cecc7a8f4b4589bc4d176592f14e49c9d5719)
(u 7 12 0x3d974495366f037a2e325fb0cbe86f40aac5387ba3c7ba9c2226f7ba6e6e5f8f72fc4589b09a2ea2def374f85cbdcbf618950874086fa5a268b2fa505022634188bdd56a904fd1ebfa3a224a4b94c89b03b3f94b13b3f5fcad6e1dc4de3e50454917379fc444c9169355a8c21237c156e0aa8ca3d4a11719213051162df2737d0556af))
(br 85
(br 87
(u 6 10 0x2244ce223dd03190e240c14ae89792c3198911093caca373414379272a613314487903185895dbd592a5ee6f22c549f50341)
(u 7 10 0x50499082d863e8123227e8219499c649f89599d05164454b0cb98832cce23370c34ce63190bd32cde409332332788d05eea90bf389410ee6112671a4905077528e3511338ccc63e1533f267190c24c9272633f54d0413e6104a8b44898ccd5213e734ccde22a326224e8222337223170622fd264c52788d05122145fa4c93a63114c8f74fca499688a7ca4cbd02c7))
(br 95
(u 6 7 0x52b1c8494aaf13d8b93952e12a318e1dc3c87a9309d95c0d46992068fa563dcafa085564a61c0e6226c9fcae22a9)
(u 7 10 0x1bc99069aca8aa91526184daa5333114e2255e22499518a3266f754c44638b951888a649f549841b4a76389d2268b196f75481916c9d57a042963e13ab963898ae54611681578612f498c7c529315c849cc532c713a5c895e1ca0dcc2969f031cd02af37827682af232388a3a08c798a64638a757a04f305)))))

set_option maxHeartbeats 0 in
private theorem b126 : ClosedState 218 (0x42000004000000000000000000000000, 0x2000000000000000000000011fff551000000000000000000000000) :=
(br 136
(br 84
(br 95
(u 6 7 0x50aacbd17a51057975562129b20d7a8911b4f83ac6d462370d0f7998758dcfd36cf0fe4c8e212b7dda480861c6d0719b387dda427e371918e7dcb4eaa5)
(u 7 12 0x3ec7d91267ad41d4ce63916ab0895594927e9b225f62ad3719e57beece9514a27e9f09f9f995f633d6a13e9f9d444a2d5628467ad4349154f8a57fa3e4de7eab13e30c7f14a448da9f9fbeeea434ab045a255737116296371918627f334fbeecea30fb9f8a0a62ad91f51e7eab448ab232fb52828e7eb567c4c5361a22abd5084b61acf5a898b1c9b97b491314494b0d04253e899b889a0cfd56f7))
(br 90
(u 7 14 0x1029f156257274fae425542559294244a902a1256828d68fae53e1c4510752153e638268d29f22d240d245122754f88545c3442a04848719ca55333f02e92a695084a9a44fa0573151194084fdbd394c85fc0606cf1560d295206cf18e869024acfd3289)
(br 105
(u 6 10 0x57a7e9893184a442330d2f55620a8b52ae4518bd7b89f16448af57ea120613f172f45edbd3940e7e103a497b310c740e922fd7b3f448bd0bf5ece45fc0d4a99)
(br 99
(br 76
(u 5 7 0xbf117691f61cc4fa155649d4a2ac42afcf73f083828a55082f9cc3da15560be3da157f31)
(u 6 9 0x8288aa7ca57dae41b67e1b6628a884a24952044fdf644e2e4fe126d55827cdb3f2173120b155e8af2ac9322a0a44913e619ca2d4aa1))
(br 81
(u 6 9 0x7d8955fa129113e27d0611936c5d0d55ae43ec86c65060e3030869967e9f137869372ba557e27e95a544fe730d55a643d8692648aa562e17ec326606a1)
(u 5 7 0x255f62f57e84a44559137d848af60ab9055c54a54a8958b882a9606a1))))))
(br 128
(br 82
(u 7 9 0xbf8c9157d90350abc30d7e2530d7d9193ed722530d4ca8c658bd2ac51926bf4c8872ac40cf2931294747a30a2d42c722e0726511db697b2d17aa4a2f195588ba931d12227ea332ca5f65250d40c4393746506464676723a30e9a09eab2f24c996527525ab8a3a1e51994c957ea9)
(u 7 9 0x9b8ab9f9b47b055cfcda4bcf6206b567a04ae92a1ed15409031ec40c55421f68133d531d0ea2fe82114acc750228cb9498a30ab5fb1c639ee6213ebf026ca606b50bf9491b1273fa0aa59e9927e3ec99262464bf8aa858e1f65fa455e0ee4d9ec50c545663ef713250afda65f44c6e22fe9a6d33d52bd))
(br 132
(br 152
(u 6 10 0x4ac1eaab2babf519530d0ee50926c71ea15231e6eab3aca48c97e245a65ac5fccc4996f0b1422268954d1e82bd0da2a7274a8d35e811334ce52736a843da658f05)
(u 7 12 0x142a92571d41463a644891d508af0c2509748ea262be2e6f24e82bd13750896a857a17a3fc9363a860a4a450a0a5ed84434bd5b927511528ea0a31c5aa545ac3532156a9184a12dc935ed0512028cef414c8bb4704fcae0a4b4a14cbfc2f4a348942933dcfc7d82a682998694115257a457acf))
(br 140
(br 84
(u 7 10 0x15681282bd25240899a2d7a2f4db3129697840e63591562453e61a5f7121a14491a4d057b151328183dd36bf5eb3c7b879272658c729b2b7baac3588683b8851afca6a0d2211d99986ab159a987bc35034090328a0e62a5)
(br 80
(br 82
(u 5 7 0x5d45d030bf3caf42fc40c1606af19621d560d2791b526092368ac94a3a3d18516c7)
(u 6 7 0x914745ed454122e8192f2fd7a7b0aea058e206064bcbf141a3b1d7b3112b9781a53ec713e61c0e0a25e4be9aa0b4c5353e5765ea0b1d7b15))
(u 6 8 0x36a1ad3474275862753243431ebb1d414c331045819314c8d30deaf5ea4427cf613f058a99e16a9f2958e08b5ea2eab061458f2a56990517b151058a96c828a8c4cf75ed355e81)))
(u 7 11 0x29427e062958f0513252d442acf2368b5678d3528294f2d326e7d903a5ad4578c73c88aa7d6b05b085aa1ca59e6a2810fb4084c9030382a442067b9f8692567da062a1e4368f2c752a845491d50848b0d1d264868a163845a5606a51265288f509561dc894a8894ae5ebd69861a5461956244a74955ebd22a1272b53a4a4750b4cb1c0f3491429551853a0d5e30c99116a569c0e0b31)))))

set_option maxHeartbeats 0 in
private theorem b127 : ClosedState 218 (0x42000000000000000000000000000000, 0x2000000000000000000000001fff555000000000000000000000000) :=
(br 94
(br 124
(br 105
(u 7 12 0x97c6517024255b6d55424857228f219892b14148c5e1a184509050c2bf49d941845fd95427512220b315c87925436afd429d92c2c0b9a5a2c9925ea7cce324742b3194ecbc9b94f4994a29e5fa868f0b9283892a911538ca1a89049c961225e32a1156495094bae656f721a8c94946431d4b2550897c6450a432524a449514e9171434f49cad7315)
(br 99
(u 6 9 0x4345fc94274af938a71428b97c641434b17337aae322acbf46626f712f50a1a14244e0a24d7f4716389cbc9689382c9e6220aa10f79b8a182d841c94aad0264c2a149afe4b0b)
(br 87
(br 130
(u 5 6 0x9d1564ea4429cabd063215649d2f0b98a249091f42e62b9)
(u 6 9 0x9521a98a244ea1a1ee8955cb442e2e4c84cc2c92c7e5a1330b24b15a0afc274ea14b218f84ee826f2262e6428b29e2a156791722e50655c86660b95ad2e8b26c3797e2452f2b0de45aadef19))
(br 84
(u 7 11 0x86a243aab44e830d948907b9ceaa750f27bc966ea1085c4c449e5162e4894b92521a5864b3711586a4b417baac23f218196547c4e857ec3132c32145c564e0e29d4bc23cba3cac62265a143654ec866644424c6f92a848a94a274ea141aaa4a5124aa132a5c23d164dcafd04deab7bc6430e961371f24b151870b81847aac92a6deebf)
(u 6 10 0x584488a2cad15a0c345c8bf48822cd226e8e5d2c2be89ba39bca3a664ba4d43250b91464220a52c74b915721504e24cd270db1508d5c9cd2251c1234792cb499d054319)))))
(br 128
(br 95
(u 6 9 0x119424b5126c721246e3224b394648dc25a60cf4793b415aa449b85ad2d0b4e823e7e989fc9d8da6451d35368834dc3f93b195288f12541a652ea9)
(u 7 13 0x63c6420682a38466a689acad4508910d64dd9e995a974225522b28909b4c9652b31d44cdd6a16e528892a68f650b544d66322748969832aa41a57154c64089266cb4715b44d669628e9947451cab44d666eb523ed335852d374cad48d93b4d63ed32ec8456537109489325f57544d056a50484a84992368fa25a695))
(br 132
(u 6 8 0x1e5124bd2ea912f4b8a9282979fa629d1a61e6961037d29295d1c49d1b98cd65e22e7f2757f0b04b9232f7d91148490a456acf)
(u 7 12 0x131262aaa6e7da742d365157599bc7c448fe0c34ed2d7e45df7151475062a18f159788aa83214bcf224b155f9214c49884bda531909315fc7c9784e9ac1444e9a68f6506927cc39da5f59908aca757f1554c645a9422727922434c8ea3eb544a648f9157daa64224c992a57f11))))
(u 0 0 0x0))

set_option maxHeartbeats 0 in
private theorem b128 : ClosedState 218 (0x200006000001000000000000000000000000, 0x2000000000000000000000041fff440000000000000000000000000) :=
(br 88
(br 140
(u 7 10 0xa3a9c48d4e1374928ea77d9e426d525256621443a958ec90a69f61a29d7a1ed8e0fe9b4fad463966435034dafc8089b57853d1d014c895a6e66075c38bdb69cc7fa5ec717a81a4a5c2a43ed242faa35d6387d274524a9accb60625a4ed64554a54ed964227d4f266486771f1659991f2fe7696d1c318a59dcbe1a133888af40d444f9d413e793fced7a83)
(br 100
(u 6 8 0x15b3115a1fcfab304b9ec8393a16c714f4fcfe4f53321a8325b498584fcff4916a3ea0e4e952020fe958683fa6cfaa9)
(br 90
(br 144
(u 4 5 0x22485112972ce9daa29b10610a834f92ab7)
(u 6 8 0x13d4750312d81a7c85a4ec70995a67a8aaf451532254bd448a8a66fb48ca8cde931110b256b7a283ed350d24ebda489f4344de1693af4812d6318b72cb279fa567b09))
(u 7 10 0x10114e29d09b6aa429d0980c9caca0290cb4539014c84f5076f84c14a3a662a6ba8a9492d3334dea22aa49d2f490ca41cf61256445d6e93cf4a8cce6212e9b27e26c83b68ffa8aa44d96f3d90bec25d525b85bc24fe22f0b0916393ec53d83c8308fa5b54c5c3fa6427d8a1fc735bc2506222812a4a506154a74549f4549324153f84a5536bf))))
(br 100
(br 83
(u 7 11 0x950b58188f8a98aab54610b3fd3cff12d98a031f4ad6449cf63fd862f52d8084c4f34f85d2c5bd198fa03052a6255861863d90d45e167fa787b20b0b57822ede3ec463f3d10b418b33d8952a5a6256492052e2543daf4e62b4c08f2955181bd5479295161ac25c7e579ec3d9bc37a0d8f2f)
(br 128
(u 6 10 0x990baa125aa51f4bd0b3859a64b5525b88b30d46951664b6062a58e26cc72dc975e9ac3e8b331e7a12fa4b1d039693d5444ac557a890ff4fd664f53f25b530b54b9424ad758e4f62e2549ec157a7f)
(u 7 9 0x82d647d1032bcb43290203eb240d0d96a2e146832ee7b0bdac949a5d945689dd2483a58959eb0cff150f64186f2bd164d5494b89ec7d2f0f2af4490513926b09828599357f810bd2b6625250d9c9e4868c73784931e8e8ba94ff0b)))
(br 130
(br 128
(br 94
(u 5 6 0x242b4a2427f5990a64576431911130ea62d67e16a59142691fe9f8ff90a66bb39)
(u 6 8 0x9f85d14e69ae88b4fd4a57586c7096de56a2aa9d618c32729ba66bb210476b29f3c89f4492d4f4576b25d1b532d1))
(br 133
(u 5 7 0xac89f5fcf497881a1a619b85aca58fda66b1928e4d50d978ac97f034369e27b0d40e6f39)
(u 7 11 0x564a7a5eac893cac5bc36df3916e9a84fb4cb4cd45353eb7b793753eb3090f24c8b7d65121e4990d34ca7440c0faca5a899095905a9877f418a55ae6e9d142269852892f0769fb7844cd6b2a78cc7c86a3a4641076f22d0331d4f39529390bf9cc34d14c8aeaa31926e1a29a9767b0926e5393729e7a5452f53c54ede5fab33fadce53ec5)))
(br 140
(u 7 11 0xb5a3e4be669f0838fb0c436662bb034363e2fd6b18e16991675f85114e81a5853b1c62c365e4bc97ccc90c7c4cd7e12c6197c2e6a2430113e0c32f63c2c42d3ea390ba78a3a6b5d1474d14e249154ecb63f03aca941a6a795862a3f2b20367519010a52661ac55fc4485889077aca74939f6a714e791360e663a0d3e49cfb5392e6b9792f1f6a720629dff1f2aa20c0feb5c3a12ae9746bb2c0642bd)
(br 76
(u 7 12 0x17ea934c9a9a61099396ea116e93bec81b4e7aa725a26229c34d4f5590cd6068689eb4ca788c7c212d310d9889f84afe6a0f250cc486ce63a28c28e1abf10d9ccf622c517e206bf9e87f23a5a66abf2d696194790651e6d2bf0da3fa8488ad66e11f9ace53196c2c2b33912a2d4d73d246425652ab5969c857a2fc27b77596bb234de2217e79137aca8452e92acad42d56e69c844852fa4cb63b01)
(br 94
(br 105
(u 5 7 0x12a7f097a74de484fe9b07f8aa164e53a80a5c0bb01908893c901203711441648980d652a9f)
(u 6 10 0x42d21111566129521679084a6eda40479a8880cf64e13f3d4be162dc1e4ff0ba5ad43988ea54fe2dc80c9d6a29c93c54979522552f93c052f230898a8a945497cf54efb))
(br 82
(br 84
(u 5 8 0x4065e90ab32d18a4853ad307f8a91162bec1a64ba747f4d9461d46f1f46291d4eb4506bf)
(u 7 12 0x434d290a031d44429e062fe1628cbf88a0223ea74064206d6998b030b4d3e068bc2d1148463c04f3592026283157e3d20262d5425d0d638d124cb453ad4d22171d2175948463c048094f113cd24968accb4a16291d2b32d05b8ead53a31c4f98e3ec4e83ec354eb59e9ac2aa5aa6d3a22caa96a6b13d4f2113a62a8c26d3abf348859fc52cfe939374b616204c769a9c5361a63b14f339))
(br 136
(br 79
(u 6 9 0x6d0c59bab46514e17f6962c344f62a448b553856afd8a8105acf4fe4853d2426924e7953885255121475916a50cf442afd8a5d0bf9b8c5918852b5a6315f675)
(u 5 7 0x47d4f5511f4494f3713d8abec508a13e90a5a8be995551465554eb5408bf0a93ea84eab7))
(u 7 11 0x84a7c91afa6504254ec3076425529f6989f5fd541fea925e5a7d8809e480aa5a62169baaad33ed020569e4a9a4944345124c521548d342cf359242404a742842afc5fa858a2b32d5553a0f3395a9a41e66290868a6e4deb25fad672814f8a915239143591395aa04aa84eafe5a1f49d50831a7f395a9a56f1d)))))))))

set_option maxHeartbeats 0 in
private theorem b129 : ClosedState 218 (0x206000001000000000000000000000000, 0x2000000000000000000200041fff440000000000000000000000000) :=
(br 99
(u 7 12 0x80c843bc54808c73504f9fe97969156486b5faa48297e2fd624153ec5242131a7ceca7cae2ad3095a4d4f37841562cb5787b32d3f2726e2fe6651c4b69f15020d7f4f35cce7651d1529f3395890a0a9f106b165c64324a54b880a95261bc37c5c37c9d5e0d39e93182c9c82882df5593c92745c82c654b374f89314149c5d7f0b)
(br 127
(br 144
(u 6 8 0x132970bd50677151960e3192de762baa0c6656cf2a654d47bd853d1e562ab352a737506b71f0a12fd520d244abeb513a58afc5297a58a5d3733)
(u 7 12 0x8e84ac7d0d2665265b1564d0448d1d45d8a1471d6785a6b70517e64d74bdcb42feb7578f8a4a4464a8e2a2a29b091a5ef62b32da8aa424c9b5fb1667310a78e85bc759e0c99697b5ad5b8ed64bf8f8a32048ea942542d9689586b244aaf62b3922e5385aac68e4ecaea8ea8cad9e283238a8294589e66ebda6c414e253cae3f19))
(br 134
(br 100
(u 6 8 0x4b6971547c8a8bf85a4c8286fa7a3ea708b5b88fa8e3285b3c133bed254d8ca6242c489f4b50915ba5682b1)
(br 130
(u 6 8 0x28e9fcc496a629092127f31b4a2418a85da66290a648e93d42e57392162a70b9b96f15e93a393515d85cde3f19)
(u 7 10 0x4d42c53648553231215e89fcc5394854ad3139a69398e8a3ac55f34d0b17a225322570958ade82b50b7588b1358cf23a5b139629526b9d84ac7c3463f375ec83a6f3b4d91f85afc17f351799c89dae91f90d0532283215e92126ebf5295147c0cd3b4b85d69f3b41d94489464ed6b4d037b5921319513cd056319)))
(br 78
(br 155
(u 6 9 0xa54fc2c4ce132310b5f96b1714a6884de55530f64da8eb6344a585c7c5f95d828416a37d5b52d2ae5a959999475d52c644cd3e8f88faf5a247c4dafc41a7d4b21)
(br 183
(u 6 10 0x12d5e5322fd52acc0451a0a475a647d7ef926696a2e282b51070593c245056a47e0a47d7f2113e6163a174d30814fa0c99a3ebf2426f2684dad4d32fc588cf8584569f3b4fa0d4b19)
(u 7 11 0xbd06b208fb1d32c3e9163147d40a9c5e87b18b1d4c93e830d32fd322557ad122e4b62a28282d6e3e53d1f4f6473f0cfa594b5a855d274589eb513653c14de20a9f16a4860a33c9f8cdf45a84c94ac55197d06475194844660a90c7da617d419ac4fd6258d7d52a6d7f53)))
(br 155
(br 64
(u 6 8 0x136bf99ac44ce32c523290813d3753136a3adc7c8c8c247c574f22d54b19a984e6ae5ac164f0b0f94e60a84a433d)
(u 7 12 0x24c518bd44d6c2573d4f95b8fa9c24ebe34c9b2426bada97011054f932c50912d60a20b1f688a79bcacc7caca7cf30b17e8f891a7cf22a31747e7eb106128eb6262a5226162f4ae8f9969d46497a25b0b30d4f29b33529ae0227c3e67a96a6426c9f4188fc1516a56286714a4193c9088b528aca95233ca7c3c854a6c7bad87985c7d4e17d96a7d3f10b464a517b234f9e56265))
(u 6 8 0x58a0b0945c5060a3455d98c7cab9466997e18b395ac7449e8e2af3585882d04566bb314d63e2d4a5a0cbf99c64aa869c7d4e2d4bf588b52fd9f21))))))

set_option maxHeartbeats 0 in
private theorem b130 : ClosedState 218 (0x6000001000000000000000000000000, 0x2000000000000000000200241fff440000000000000000000000000) :=
(br 138
(br 99
(br 100
(br 151
(u 5 6 0x42c95a164d06b5e95b550e2699533f12a8088b1ed4ea5)
(u 6 11 0x15f524bd4349dc1d172ea4ee0e8bcb43fcd61a6ff458a37dcccb28a89fd193d84a9fd8614a9f9fd632b0f6a09460a37d87f3d974ad58c9c5882694a95095529febe57886a4d7f0b))
(br 82
(br 140
(u 5 7 0x95a5e43676b114f5765e95d3412daec2e8e4065f5926693a5ef9)
(u 6 8 0x4e424c7ba5afcaca025667225cbf7ccb4a4888cccc3548c3164519a67225b272660d73d53cbdf2d3262908909a6924853154835946692a67207b33194a11465fcb5f2fb))
(u 7 11 0x96aa4549a65aa0429df7113e444952224a9408d33ecd234c2555a09a31a7f332ebee2221420d4653a745f9212fdf6ad7ca7c978a7424aac652e0f685c5c85c257e127a0a5b092ab195a8a727ca314e4fad4bf0ff618f697152174feb586e27cc627c7f9fa0df6b10638589f9fe96484849f32742c58aa5f63e44f9393e4bb2112e6b27226a7e95699815546b0ff3593b65cc649c3bcbeab21083aaac632bd)))
(br 134
(br 100
(u 7 10 0x34cf2244792ecf4224ba3ccbc5e87945841a8c1c47a32a9d02b51413c8998bf4929a1a8506df192ea9d025954d25e55136465465d38ab4083208e23b196721535d5c56598858a5e718ca942da8b9f83fd7c3b9f6a90a53fc2e662775f2a4a59419fadd465045199d2d24c97a9c4fe969e9fda695)
(br 124
(u 6 9 0x97ccc2a50b978556672f8c8a92671991a5c2955e45d46bf13f95862cfe462bd3f1634799bec91a8a27e660fb239f848e6651a7c99a965ed3)
(u 7 10 0x1f6791a75507d45902b514b9da562bcd328e5f191095f9494c5097d89da96a32bc4ecee14b3b4fcce324bc5ac8c4bd4657c669a2fd21091a7d8a5bc2448d2f52d4627d5e59c7727e6719a0ac47d8a0c649096a7f9994b121418f2fb2e251c4aa0682b557885bed232c625f419996550697194b93d272951659da83211099ecbda6bd)))
(br 127
(u 7 10 0x255a699af426c8b99c5c9d91d23aa511697a591d0fb9daf5a657c7daa412ebd3b8aaaf4a4a95164fb4e672125a2032350880d645ece56a07f599532d09b59952ad2f592474ac8fa4b51661aa4888eebd69888aa498af4568d35ec85f73f)
(br 78
(u 7 11 0x1057a8ec842b2bd476425adf2370a94664212327e7b7d147aeaa3197ca9490a025893912b095e8258ff3d2461f691cf6fa6523e9c869a567aa1505f33f091cfe128c88bdad550b584cfd7a174b5a7e5124f41465f34511990909465411464fd2f59589398e9274fc4bd2cfb464d35e89eccc9388b99c644ce7e8ca84bf09fcccb63f895cfd46d30be5b4e228d4e256bc8b24d2673f4abedf36f)
(u 7 10 0x2b48b974568fab109ea562e04f4ac5c51ceaa956b24232851929510a3252b3d2e85d1d4b11f6a0a334d2aa2c6fb3d3ebe4979554fe420fab55887ca178313e499874f12e4b3c8fb34c84ad449d4ec94aaf47c88bb244ce2f1110a3252af90957cd34ba3e45aac4fa5043cc442bb1764949889754d5693f11229e5e5d116699ac5689314e97269e45aac47d8972bd6a25d9269a557a81)))))
(br 132
(br 147
(br 99
(u 6 9 0xf94442049326f3585c143184d18c9d998cb8092f1270585af48090525616c9102a3893255921ed6a42d2e3ed06b1)
(u 7 11 0xb1064de489538b558ccc5892b4c56f82c2c8594d9985e93f6b9e858c2c5eccc9a93f2d69fafcf4858cf27a9fb593d9f8b49994d17b359e9a4e6282892c4449630b090a5793a08f91d69a4fc5a9a449e56bf3d40cdc2d6a61f68cd957a27cb314681233211024aac45bc5ad4c9a9faf682284499169b93db0bedf217aa19a8b7d1c25781268cfb5c2c32c62a2ede505359bcf60a9d))
(br 133
(u 6 8 0xafb1c2f53d99cdcb58a3d4d024e8bd1a76b9b830cbc4d17e9ba5e6363c6409dc09fc40abe662d4c92fd8f17)
(br 153
(br 88
(u 6 11 0x22e7f03fdbce617a123a0d9e1b6d2575f4ba6cc512e05fa0c345f682aca7c4ad2ebd31ede2f6971917a48d3a2bcfa15e5f8cece3ecc97c84b5f6833244ea5ceaa9)
(br 78
(u 5 6 0x8c9fcc50972fd333525e48d193592abd14248df6f9)
(u 6 12 0x5357a64cdcc725625611dbcfe5789f09ecacfe4fd7e6e27d23a796f12a51d7e2e204c72323e48bb2420593812689b3ecc668c365ea710a5e8bf28ebe4366a0ad64c34bd8cb3c3e53e0a3a0c3532c5)))
(br 128
(u 4 6 0xc725f210a3a59379f98f1709fa6e6f23)
(u 7 11 0x48495c64afcfc1f4bd27e73a292b2573f52e1aaf0fe54a32c722e34e4682a2213a86a8d32434af31d621a69918eb1a3b1427e7331e222d4bf8b834e8e57c57d1c69cbe1a16f57e6f5788caca5c5d4e2dcc518f111438385bad65721145434a39f98f1758cf4246a9a041346397c349592b9e891b1535ada8eae04d5ec64a2c8e9626b2f2222be5b98b4186cacb2c8e7ecf)))))
(br 105
(br 144
(u 7 11 0x111027e6f5f88a1a4c49c9533725f1927252d391e87ca952e3e553070a98ec353b330e69b88b7f8d15061a15540d15372722f552ff20a2a57b0d448a2a6f110a9226230d538aca6a2668307434aea4f054ec7c548d213e61a760a7c839cdc574fa82854a54b58ebfc22eaa475a29fa753227e9b92747ea69d31c27a962dc2ea849f9c92e54bfd7b01)
(br 147
(u 7 11 0xb7099278dea720a29c9229cda5a8b48887ccf61609f85cf4e7372163150ba98c513b82c7c5e8a77cc2e8a8109e9471d8091d47e0e26a7ccbcb59a2958590b02fa2c735392b2b202bd216808a527d4ef982a7449897c2d9229c49916c514e4984f4d66f97c2d4a26680c651125e1cd2a4e4f982c2d3ec7)
(br 134
(u 5 6 0x2d31910b9cc1429497a9e6627b2b85be49e9418f91f4be16c9)
(u 6 9 0x7ca74ff1ff050c7416b69985fcde161f29d31cff80c749a84be17355482fd2f85a958e4045f93797c2df3191594bc85a0282a7e6a276562164ca75a31f))))
(u 7 10 0x22e7f49c49d6a8c87faf4a57d82a63a3edf29f2324646baaa7ebd2724292e4e48525ce254a953b3320e3ee2e45e8641e4e12788ad50514e9ba76958b565c668e2d4bf13e25d4644506fb99ac49a9523d820c975ec650565849d19aaa7e3cac45a919414b5aaa7ebd065ccd17388bf5488b3fa969701))))

set_option maxHeartbeats 0 in
private theorem b131 : ClosedState 218 (0x6000200000000000000000000000000, 0x2000000000000000000000041fff441000000000000000000000000) :=
(br 98
(br 84
(br 81
(u 6 10 0x8a89f36c4422652889d44747d21a641c5010ad434e28090e0e47cff0694990e8f36b248e90d8493f4be2af91510d186d7636444718a83ed23193465aa5)
(br 95
(u 6 7 0x21c9b0da216717ca7c419334251ebd21226e0e7ca64439064c84d0773711199a0d1e4b4f9444e2a5)
(u 7 10 0x126af12648d2984898a03332d62a2aca715653d3c49abe4e6f1322f4de32d264ccb529a6d55a3c4293223c99418a7a7c8f538c70a5a8a767c9b4e20718a9bcff07c9b5568fa5a1c859198d80e36199be62a132f921ac92f6123ec41e5ad110248a63191922457b0922a4c612f9358aec6468a332d0c31506d64c250f2f)))
(br 138
(u 6 10 0x4fabcaba0a2229c97aac1c6c288a9502f905fa7c36a958e818795e89e90e5fd3d471f661cfc156799994663cbdf2a1022cf236cc425e71458792d50341868a743436aadf24bc559e57ac9)
(br 132
(u 7 12 0x97a1b2905f344bb1b26f11206639a2868bf13f271a32f2f886aacad4490544481b24da184509b45fa4450905569e57b310324e35b32e5618f2f93a23071052660625ea72ada228450aac0f68f48abd7a4ccaea735b4a53f2303caac1b54ec9468444be658e2ab448ab4c84467a6d0da42a343caf542f9)
(br 150
(u 6 8 0xa51224cc0448a06c91421b52353939265562349f0f65395621a8d51b256a059acce42730da5ca443a0a52539207295fa454ad1)
(u 7 9 0xd112968923450f644886a02d14e85e9ecb78ce3457ea548ce426c46a8cab1393da7da2b504931e5e116ab518a31473b0a5539055ece52217b0120e80b448c83cc2e8a20b0b9cbe53a14648cb6a03075593ed15ac9c465f227a792fc4f4f25fa468a063c75f22fda29d20a5fa467217f013256b03)))))
(br 100
(br 138
(br 99
(u 6 8 0x29c30a945aa1c2b4851851253a8c94939508569b453aa662187472674d80853ad6829507120c954486b28c954992b3e498c354f2f)
(u 7 11 0x93056ca54549851ab48d53894a84a2a53314acac5685d1b54b4389887f2d6834b13136d652b0312d1b6de1461013ca3c3ca055e8da2be41ae5e4c54108955cf4449272f3c8a09e4b54aaf4308ad36897a9d6a0714a8a34bd5a6d0ab5e95a7925e53aa6620a7254bd0a71dab5022f4ad389e44494e1fc97a9ce2b527228d2f56986830d))
(br 128
(u 6 9 0x1052bc7caac2ad2a818956397b0923683a4646d2d26e7e63893c14955e89581ad4ae88d5d5464944309596be428d1a9712a48d4e4988f359b696a9)
(br 133
(u 7 10 0x4a4a7c6c7ca632712596a9e8f85ac9c7cc24f33d24e2f4859c868a9d07206895a8f915b3184868a14b505d0cd5e5aa465b050f94c68a29f1b49e7207529e4ef92be1fe9f31849272be7f07593ade4f6be8f10d9ec7e5a9515b4c58e18f311569c952f9938c712b31d273118e29c7592be6121f28b1f28388dcf42e8d68dadb1e5b2f)
(u 7 11 0x1532d11a5052f56c244365a2ac4f50b3927293a06b505ab44ae435572d44c7c8889ccbd2d868989b42cf2f8681d52b5f95a5c4692af98492726e7f2bc86a134f056cc6124c52d86cbe522368889ccb61a9122248c9cc6e1ab512a4b89112b57a3493a55f3099e905097a465b0d0b582c0e3ea7))))
(br 94
(br 138
(u 7 11 0x389e461a0a2231c7dd164216a952672180a2431df227e4051e9d9084ece44ebe5094a89313f8d9fc1f73f7ca757e243254249f8ff90c44187614e92f55be4f2a12ca23e12545f23e46b978288718ca74466665aa248fa5e27438a247fda4a28c96a6b1112667d9c51223c1fe6d7d9c526799088d202751254788338a757ea9)
(br 128
(br 144
(u 7 11 0x34a6a828a3c95f2911fe3ff2e9f9254e51e11e9fc9430d3a5ace57e24c18759349f29d2ea844ccb52cb8938905176ea2aa47955ca9a25653599a74b2ad672890a12a91941522284da07b91a0e7f13fa9a256a2fcb72bccb88b1eefa9f4ea644191e3a9334488f1d57e54c46ecb4717e7fe0420d7e8fd544deca20f5f3fe968f24a5acfcd6a9)
(u 7 11 0xd6bf20b2720a359131b11b5f9278288fa5491afc1228b2660b2702b31e0b1b9ca749c89fd74978daa44e52a48d7e13d4ace4264f612b3944cfc1327bae97727f659cc8e360d644a544c919264d644c164eb52369390b41ca3c6c5060e24663272369bc8d2a5349bc9435a6f231473fc6d7f09))
(br 133
(u 7 11 0x2a49cb442fe6e28b3792be42757e2fd5288844ce5a31b09d2d5a211e9dd14a917f4de624e44cd164a9d7cc9c284a94b9117c91b11b5fd1d373f809a912869a13d9bc96b6971378c828d464a31e4f3112f27b37928ab27b3731e4ef9498950790946d2d64f3d24f051358dcbd1309)
(br 143
(u 6 9 0xa903cc454213e79689532104d956b5688444f2a112a9b830c0c3c96b39adb442227199aa642890834c883d64e21c4a18c91b0b590c1d0d121ac8bf9cc0da29d)
(u 5 9 0x7cc1c25efb8cc6c1331d435076888ebfcb2c346253997986acc1d522a64dc1df321)))))
(br 90
(u 7 11 0x24e13d4cc748c9d09e95a9ca68199392fca51a52d278288d88a2441e022574f47d4e4144a67241529a68a388a3512b7039a6c5597d4e274f69f0bf9c8bf34851d6d371570b4488588107e598ece420d2547824ce4f6106592e8a32fd2138ca53a23b3d4bc6920a43a2442e96436724164e81ca54ea5)
(br 95
(br 78
(u 6 9 0xa32a49f1212433510643ca4d651a644a6a22cf29434b4c2e7211b3981885ce4f90e21695b4de961c4c329968992b31f13238ca642a5)
(u 5 8 0x4b52104365aa548ca414a42cb450c252616ea1049428c740c8596a94ff0b12a0da8d1d55301))
(br 91
(u 6 9 0x14b1f0409fd2b0924e202a38d91f11b4cc043691f3fc2e5a28612850f91b53220aa7528296167f0ca55a242695f2e8daa74aa44a594b0db594a8acc7d4640642a9)
(u 7 10 0x4a85b1ad1e939489525a8785a942a5fe2549f0de3a8a944cbe161073a9129580848a954e42c85c9c94c6c52c853aab0ea425124c52d4853a2142372d42a6496a424d52f51e12952164b903989f29d53828e361130b20aa796a1496a5e21b2d5192d06b94946429d5284bc0452a244492ea70a5389214ca7552c3)))))))

set_option maxHeartbeats 0 in
private theorem b132 : ClosedState 218 (0x6000008000000000000000000000000, 0x2000000000000000000000041fff641000000000000000000000000) :=
(br 100
(br 138
(br 88
(u 7 10 0x186850a938c344892a10238a3c0f7273fa16955a91907f93a173d0f95092b2d429744a83da5cc21fd2d0631b0c3a69550aad12e1ad4e254851851e1741d8be85598570e33309e426da6b0d6a7519090e2a70360b3251c6da6149861e4a27925b69841665a33ad47ca1a4ac24f627f5f1860be6735d2c33cec4fe5e2be969d9ec8495efb11793a322a549a8c6d068d)
(br 151
(u 7 9 0x5eaa4548712a2a0c9495859d48ca1614683468a8c5d3316b4138a24548a9358af5191942c30a128d5f8849bc8b4aa4c2e85d28e322bb272a8a342c2990727388a35484b906a3091c0891b8a825d08e52e160aa6faf9ad1aa7)
(br 95
(u 5 8 0x51d17859d44ecd68d892d1d17859064fd4342c85a9e9fc6cf67f09da360e2362e45e1693)
(u 7 10 0xa514e266a7afa344b69699c2c50ce22b4fe5485a9668d9e8569fc5691a2ccad3fd0c23c7fa79ff191262ccfea9a5a1c5295a112a514ead8c88f5488b98493044c9d5ea79334edfea746a8c2ccda5a845a24931268d1665aab2a59fe862356511e52e7f419386930c2726d50a228d5482694a3fd7cb792d22f09afa3e1695))))
(br 132
(br 133
(u 6 10 0xab2be14e8d2b4f2489ec445395e95a4a9b43ed5f2be99cdc1ceba54cbe4a4dd314f62e414b106f3d93be44f65e2fc9ccbcf62555ab311e4149524a95a6e939fc3da3ebe127475f9312535b3e65e97)
(u 7 10 0xf6950a91eeb695a34236a229ea34166a46cfb93851a5e9725ef99988dc9c939fc4b87b174a393a367aa70bf5e96a24aa917a96a7b274ac044b87f07b2ec9ca94a83e6bb252321ee4e54d34fa25c611e55a236972ea92a9b272863ee4f291662369740d273dd1c7c86b4bccd1ab1))
(u 7 11 0x22e296324ac8ba326b99ac45f8465fe6b1ed4e24496aa4b558ca44de321534b8bc0425566498a58deb312d59d7cfe24d7e49d5f0b08925d462330d978a92d4ad2725a9534d20b2d9488d4d5279e91912242cb49394d8cad44b92959aa56224e8512e8c87b2c53f93ad43686da697a5ed4b4be5aa98083dda44de5b310b34c64e2ae8eaf0b3a3a2ebf11e203775986f186aea5c7bad8a998cbe171b)))
(br 98
(br 138
(u 7 10 0x8caf57e1415faf61291232294ab4388d519015fa84222ab40846506bf5e8fb2fd4aa913a15220d0250cbe321568121ca37d897a8445e525051797a057ef91415588d0a742a52ab29a2e87c91ea742a0e321f27d1f31728e88927095f9334acaa94b19041cfe4e2be66f928e5252b88c2448ca5f60871cd1a4faac868b2252af409ec536328487f9022ed854d9494988a0d6ab1)
(br 132
(br 88
(u 5 7 0xab568f925d1c81a4e1f38938a4c3e6ea569742b4bd9395311)
(u 6 9 0xa08a12466a8d09398c144de168b850c164ef915a4e67b110bf41488a7c5fab5225490b0f982a2c4fcf92ea0d42bd11a5e893a8444aa662222d1284a983885ca51714682c9df2ab))
(br 141
(u 6 8 0x27c559621a254aacdb310b52ada24b42169ab5589ec889a22a4b54b5628905fb4480a4672162791a2405162fcf69196843aad52a5)
(u 5 6 0x152f90bf54c6420a9d7ca7c389524667217ed196a942fd52225075a85a9ec892965ab1))))
(br 104
(br 132
(u 7 11 0x4154e9525a7da745f9521ed6a9f03895246ca53a10597a354e8089f0f94eafc468f996a0b2f85aac968939534d3e89720c85a064b9ed6a312710751766f254e85367a9496d4f54db58bfbea0438a9a1cd054b64a930f61e47325ce21f6f92ed1c4a5f62665496b4d9bc451ab1)
(br 144
(u 6 9 0xab54a94529279ea9c528a9498559c45490738a953b2920a25a710d27f2528eaa54b010fa4e89d02ead4f6445f67fa18792764e2fc5a8ff44666fb151accb552b1)
(u 7 12 0x85a85050a892547672bf4e92940457cfe4797f0b96a945457e5496a20d4f1275f11d41e76958b53da168f07949afe5ab113a548b52a53e21654c0449d6aa709ca363a236529d5592912993905a8a9c938bf54c044f8274892e8ab35cb505978ab16a7b5fc2d4a21494a742930b3dad4a5a6e545f696aa5631b)))
(br 138
(br 140
(br 151
(u 5 8 0x8f2249316a1074747ac4589514252653d0922c6f4e9dc2bd517cc9c49849be4d6555628d)
(u 6 9 0x504ff27615351274d6274bb472668d9fe09392c2c3dc6e8ebf23615f47cb838aa49daa895a4c4956b591272716a2a95e4ae12494714e8838dd1d1eb1))
(u 7 9 0x2350b5ad552122560222509588224fe54c0696b51f220d52106a9404929258bbe69611b5150c849f30ba0afc2b3174ec56c755216289162a9888952fc88a8e54a1651e4eb1848910a593c84bf2b24cc41c9e8e88ac5f2fb))
(br 132
(br 133
(u 6 10 0xbea6b41082d7d2e2ad5e0f75f25cfb478589ed7f4713d7d93182c9c18c499e6be3e48193d99d7d6f47850cf50512665622b14f82ea4c7b5fcdc4652623c6540481be9414dca4a6319a393123e6b2f)
(br 128
(u 4 5 0x12711b3f95337047cbe9b19)
(u 6 9 0x3f8bf46a443fa849c8bf92aa4063939748f5082ea843ee42a999a9c5266ea189312f114688124e4e2fcab1127c92f373ed19998ab2325d2367da3c4788f938c625cbf3f9031f727469ee8eb1)))
(br 144
(u 7 11 0x3ece23fa32f90f98c9f65faa41193cbe41e52e7caa666a7286939594447f49c5f8cb7daa4beab319998414f29f9ec8902be06838ca0a5fbe430c7b3f95297a3ac4224fe0f99ca848938850cdc3e64b050a3d75f3194885556538a256a19c55cdc32df3192363e4a555afd5301)
(u 6 9 0x12785c1445d7e5ac043e53a85a0a42d7e266a3d1425d524ed4563192165485a9ed312b254a5d6242c54ac622415192329ca74124a19c91214b698cad4559625faa6031b)))))))

set_option maxHeartbeats 0 in
private theorem b133 : ClosedState 218 (0x206000000000000000000000000000000, 0x2000000000000000000000041fff649000000000000000000000000) :=
(br 90
(br 100
(br 88
(u 6 10 0x21294a544a92e81212466ba7d28a24a559f95e4a612081a0c94baca6fa46c4a9cc1ee1281a6a342493b16e35282949269a5142de9b0938c34248ae2dce61fd5212e4916e57097929cd2b2d)
(u 7 10 0x19e2a4feb30c548abc85a9c4495d8089698553538b76789fc041fdfea708b8cb3e96871125388b25d5f48d9e12c538b329e028d22a85b3e9640553101448fe4b216cfaca546288b0cf85a5ca9d85024e52910b9ca537119e62d85220a9d865b2968c144a59e2968d22d8a2724ee33150bb295850243433d16711151dab28ba068223ea70f64b51ac52deac90d96b3da2129b6a968d05d94873a5cb602a3))
(br 104
(br 88
(br 77
(u 5 8 0x8f13c73292237694b652a508fa684938a243fc8f278fe7b0693d8a53fce297)
(u 6 9 0x6788f13c7f5292ebf10b46cfe07f8da94b6b714e7b09996c62a4e6b478b71378d8a996a94fe05723e46c5256b70d695c9d9ea3))
(u 7 10 0x10b3dc142173942652811098283c91339a089724ea394a3448422e72818e844ce444d04225361b48933d472946853c8c94a12cf11a8982adc24289b483cc86b212782cf433e7a8093b25848790f32116e4da5427536bf9caf42a6421128f2171ba4896d342fe175908b2769696c76720a736c6c82a2d2109d9b90ba5ce42c885db4924750b9c90ba6cb652a5))
(br 94
(br 128
(br 141
(u 5 7 0x4853d27a2a48911935a6673654749196e4ee3359)
(u 6 12 0x29c8b1276788b83a7e06b2cd04464b7218953f890c9cd6992a457a7eb1b0a3c566968ca8229442683072833fa98592c49f91e99b0a7492a7a1129fa2eca48d3fa084dd7d4316392c66b337))
(u 7 10 0x23ed32711b2bd329b22a53962a9115908a7224478f29d508576423ca8490a8a1c62b3b19e2751b3fe2b2558c644850b10290b3d321fca09130b123a0a2a85a745840f47882dbcbf4eb3d2233ca7454890b7ac83cd86829d5085b47b411425d28a51e7a9907b248a0cdd434d14d4094591c956309))
(u 6 8 0x1225926491aa452e2a8113720aa75083da7cae8838aa0563190912853212d36a860a2a5630925a13a96a663a174a92056301))))
(br 84
(br 100
(br 88
(u 7 9 0x4a5451670910a5447cd164a12484a142cc97a2c96fa2fcaf12946d667fa6a343234d8a838d954da2c342e27d2364a2628d2490a244af252ff2fa254851e886acd1a3e9fe960714a90a3d1464d14e7f9f6b32d)
(br 95
(u 6 9 0x4fc8143446ca429f2545d1a61c6ca7a1a45d4f137373fc2c4697a9680fc5751a34d62368d2f49689b5edd42cd1b4b3fc0421546244994185129536c5)
(u 7 11 0x10b57cff22e43440a1a379989336abc4b8a52cd1649881469fc4994e21aa79159f9fcffa5a1c24ebe7f94d2630d0ea94a2b2dac8ff21680846cc62a7fa5a544b50d1f88d8d65992ea77f8c312b46cdb2d1870d22a8092e5293b4ac454971b36dd462a02252a69b50d2b40ca81a894280a628d8ad2cfea3)))
(br 94
(u 7 11 0x20ea620cc32591b1914e54d3e26e7fccc5964f194b84ea2b231274ea3e12e2b193cc844d91a2245785792c3f8d6b21c499496428311e4ca5e32b108599d2e1030120292c64bfad32320256523228973e6fb374d898c5c8ac9492a728ac049ca8a24b65536a224b15ac899d44a7c5697192322177f2584cdf4c20cf4b46d0b46c24495178084d8d46199c8506bf)
(u 7 11 0x11a15f8fb0d2f2d0de0b12da356f23032a94fe2da8d14b4d2a296c76022529921630e522477d8ea953a25c1952152a0c5bacc10d4b37133a293390c8c12552a0cb332cb562bf0a5518995344c8a7a6d6486dd56228d4223c9f264338d138932a514a4ca6c4c83ed44809a32d52a8c2053e5250114b374db0d7ec5)))
(br 100
(br 88
(u 5 6 0x1f44294994848c261a770494c28d8a88a90a25c7ba2a361281)
(u 7 11 0x1fcafaa28d14e1ed2622ccb1ed22c512d8b90d46e9f0b1312165a5a4949fc85d161216985c6c5be9f0d25b2948c14235061228325286a4e1647c49103331667f1265e82bddd02914dafc368225012971546d150210940ab49189bb397ea5a36522831513f46c246558a52a461a15c53e467b01b4eb01314ae22f153fa3e53d6722f4b53a3636a3))
(br 94
(br 140
(u 5 8 0xa70bf49e4a4152141a445fc04244994ebe41328f4e9250c683488539ec496163da0cf2b1)
(u 6 8 0x49c2e8914a90958a6c15fa2c25628d01762e8fa4e160b191c244ebe536bf13223c53a4a9d7c8a891b9e95385c9c91a428dd1e1305))
(u 6 9 0x4090552a9c2fc5fca51a234cf27e0a4a44fc15430917e50c044260a275422751540be49194d8c8429f4246531727e5a129515f3230fa53c662a253230ba3890a7727e12b1)))))

set_option maxHeartbeats 0 in
private theorem b134 : ClosedState 218 (0x6000000000000000000000000000000, 0x2000000000000000000000241fff649000000000000000000000000) :=
(br 90
(br 94
(br 147
(u 7 10 0x9e9fc59915535130b246a09252862a456169d2465361625d4d9ea2aa716517642125a5a47655052a52451e9625f3991d9465492449334135c04416ca08b4b94b39a3ec241406516524828b4e68f29682a06a64f521091a8c166ecf13d928831fc73a991148c730f6979b823d124ba6ca893f28e8fa49ee3608d47abc8aa467308f95a5d56b1)
(br 141
(u 6 10 0x1191375912e1cc979ea9c39847a255205da3a6ca3c6423e8e40a23514bac4a589bd35125992f0b0b7466b227f4b27323b2c042fe8e12ba3a5f5142e969194d257474be3315)
(u 7 11 0xb325e8b22a4659f2b25e4be026787f2c29bc04cf2561ed1a5482ec95114dac52f3f1154e94e23d120f30b6795341ca5cac23c9944a0e8ac5c65937233f880c842ea7c1129b3192f45d9c5066e57ccfa3cac4bd363eea2a1abf3f4bccc14e9b42ca9c665e22a9114739ac656584cf09b39ac40e69bafc567e28f2f246959fc48a0248d628d2dc8ba4b0ba58b123c2c51e4cd1c2c5369708d41a0666af)))
(br 100
(br 134
(u 6 8 0x1411339489108b38d062aa716e45632cf0914584e5468d68b1411b89388b70928c96e812545baa69ab1)
(u 7 10 0x2043fc04cf2da52d013f98a58aa48a99e53846df56d4b55227aa707f082979eac52b2b16d468959e89ec0451929a5a7b153f9152a58a2cc8092b38c554e20e234be810fe9558c5c4e54512547d949793951ca49294b94df51a2c5372028f2ad2996849c96a3546cf24e8d867a35464bac69a1373f2cc2572751b3c9f8b195a5e7ad1))
(br 104
(br 88
(u 6 10 0x26c26cab39c9c24e5f3987f4494b3dc6c999379f9374341ae7e99e4d0a20440a1448d8a33d6e4fa585ba25524dd0714d46a24cf93a8c234651ec85a38559c4af9529389c2364aa692e468890297)
(br 130
(u 5 7 0x1274f84bc6d2755a9c9fb1428c979f840d2e4ecf)
(u 6 8 0x49d0b21693a7c93b3c46e7242e962174d93adc4797d51e5e26e8148d3e48d074fd6e49c9729614f4b93a8d9e8d10b0a31cb3e9a3ec4cebe85cde7b11)))
(u 5 8 0x83a6424420f4b38d05330d1425c5494c9628ba1a9f13243562a9))))
(br 100
(br 134
(u 6 9 0x610f64d9338ca9c46b1431506bf0e2408a0a34c231522a307cccccf08da0a6315af94108d38cc413ec291629e4244ee5494d3e87714ba2a2a812a51ab1)
(br 94
(u 6 8 0x91102204c231523052164989162afc2a462a450612657ca9c9d473fc2e4a11f53045cbe664c6974514b98c6d4e79)
(u 7 10 0x2034b042a8cdb310f251c542c67a3e86d56828d4e6d46a044d51a328809fca78d87d22a1fe1667ab424d7e51a3502b322e959331273f0ad98cae5e42cc55f92b4fd62a907d5883892d1a262b0c9453c9c3e898ac4a8c551b454093307f93a670b22e9186d93b14414ea538836294b4cd6353093469626290ba583eac43ed4e8d99d151e0a9589f556f9)))
(br 94
(br 60
(br 133
(u 4 6 0xa5afc95a5e93bec5f54797c6492a363e64f05)
(u 6 11 0x53cbc82cac55c8c918a9315f73f25e3f8a3ac4cf12315469524bc53cad2362d2c3147da76c2416a624a9355c9c51d6249d198a98b1b2567d8fb4191611ea93155733))
(u 7 12 0xa0a0a80a248d84163625baabaa29052fcda1ed3a9920208f41a757ea921a4e905434c62767e144a90f49747919484952d647a7ebf0832759e85c172a274972424aa0a8304d4fd263dafc47aaeee9108d91a3248d1944446c951e4c8194a61946f252653a0994ecfc88a468f102464bb9515619c5d41ddd22504444f64cc144d9320dd3f3dbec5ad3fa288318a7b8dc8cc2b1))
(u 6 8 0x43441542415229f2a44f956504ad7d9278295223c1751a5ba744ccdaab50be4918429f48d0ba3882ea8d0b0d3b8911065083755a153e4b442c3552b1))))

set_option maxHeartbeats 0 in
private theorem b135 : ClosedState 218 (0x1002000100400000000000000000000000, 0x2000000000000000000000045fff440000000000000000000000000) :=
(br 105
(br 88
(br 75
(u 5 7 0x777f924495fe6d0937f8fead0775f93e979ec82a661ec6ba28bf3fcda2364092cfe85)
(u 6 8 0xab05d5fa4c3da7c246674d93eb513e2248d9ed367f1fe4944de565f49849a627b2249ba1af90f64ad1b2dc8d3e85))
(br 123
(u 6 11 0x2566b22cad9ed2ead26a12f373fe4aa11824b87fc954223d6a9b2563e4a2c8d1e48dfe4ae1a22c971224592e751e44b9fc459360c35b2da144b848cd58273135ada46859ee6e9f)
(u 7 11 0x23d6e1fd7ea104597e5e0f44f47aac4dcfe0734acdd264c498cd50544a7c4d9562b235a44899089b10a44a7d7e1225aaac9aa5a9f4ac0441d1e4d88f26c0ff031cd1ebf508910224b648cc5235f92a854f89508f9b8be4a969095c7d1449d1f33929e556c5)))
(br 90
(br 75
(u 7 11 0x4a8b7a3c93d7cff2372f9ea9ca896525f719688d11a4dcbe4a125253063a5fc9549c7dcfc1ecfe214c146d2e6b010d61ac7f92e564588d4bd361375b0ff4b13b2b3dbdc3f8d67d89398c8d459012343f8c735137a5a37193db3c3f81d51a8f5583aa3d3644488a4626e8e4b0698ca04f6b1)
(br 77
(u 6 9 0x18210b3f3fccc224c19b9015bd0a48d379cc6c85837a751611e89304e63fc9c2c6668592d808c14b50516d57d0bbecde7b0321a415fe11f2d43435c96062764ef7)
(u 7 11 0x45cd74b42c19e9f39c9c0e69f60c6c4e96e46d0b53c0c1fcf74f8cf1fc5beae7310af70ff03539ec53939215273f89d29e061eca724e42a7deeb3091c9ce6ab0cf0ce3da75661750b22485a75561ef073044d4ba88b3d3e2268925e428f6b311b9e87f9989f85b042a727a593349d06297279bb3d4e8b)))
(br 96
(u 7 11 0x514952ca14d7bc668b0d04861b655150a29c732752b2d0d68d889c6c5993ef70757bc8d1a242330633291b6711a7509e46d333581953f67256757bc6445cb52e13b1921612e5b1cdef3750cd40e67f9b88dcd423579308a744d1d6510216ca2aaf378dcf59e4dcba8a736cadee039cf6af3746e1705)
(u 7 11 0x46429b458cc34a298a31672a68818c5466974518b395350b2d04699475a69230bb199c89717e9f20eb342cd4595356797b5c43dda69a2cc9b28a7b9188d1fc07b679f3599ba469b509190da4668a99a343aa329686d91a6d2e2169314258a6d7f25))))

set_option maxHeartbeats 0 in
private theorem b136 : ClosedState 218 (0x1002000100000000000000000000000000, 0x2000000000000000000000045fff440400000000000000000000000) :=
(br 90
(br 129
(br 88
(u 7 10 0xa716e11f5b3588925e3685a0c27f2513f92d2cd64fc8f21a4fe4acf8d80ee7e7f27e4debe8f1231d92525838a3cb635b3e56a317e16d1e2361ff6595cfcda11e4467e596472b08f0d448710c68f4ba6c4d8a725dfe25a29e3aa114e4d95f4bc94fe3151929c976784e92ec70e6a726d1e7b)
(u 7 10 0x47428d1a28e2282860cce3ac529d0b10b928a5c9486a0f2d4692d88822d6e691334fd3da59d428d6e52dfe59c46d474b91a363a27a16f4b56e7f2514e25d163d91b4a5472b82b3c56a32147537127b23290a5353101439464a5ee8d8685f1bc1ec46df4be4596e7f13a2361acf9684eca483b1491c04a98d23d894a8d1acf42e4ac9))
(br 136
(br 158
(u 7 11 0x58c95d5d330fb1466396c9b9a58b3f09f608892844f9a67e534c153846cf74d31e2dcfd6267dbc968d3928ff26f1b628317124fe6a85cdf0229c60a7ec527eb111b62b3ede8519e44c35cae5a19e46e7efb112429432b62ce49592b4692ba18a733e6a97)
(u 7 11 0x139266314f79fc94898c6cd494df60a15329152c516f2a58a07b4fbdceb8d92ab413427dee859d454ca46068e1c50212e390fea9369815a4bed251ab192d3459c9fd653e34d1b5895b6788da4f37859372724b8cfb0bec9ba472599c749489f1fc8985826a529f7b81f4ad4f956690a3398c14f8939a5568d0ab83b258a113374a59e41cbe96f130b4cde577913795d54a99595a656604958f7699fc95632d))
(br 80
(u 7 12 0x23ac507360c2c1d6521d43aa9c1825d34b163a1273fbdc9ea4ea7096b04e6c582a7c46cff1d63a075ac93d289028511e40a5e0acf0ba0eb3d0fa464db4d8281a6334d05d0977f9b67a4ed964a55c5d0524921ccbb6d7d9378cd344b84fe367325e9325102249120ac733cce63a2b212e7b2168e4b2dc11e73a39765ab1)
(br 150
(br 52
(u 6 8 0xc929ab14a458a524a61a49c975597c18b354f99e315928b156315920bb37435632528e94862b24b186956b7)
(u 7 16 0x27c5d13f8288b9a89196f4b2b612f646fa392f8cf4596f350b795a4b05b89050392f9165bcd4a233c5f66a5f0cf9aa2c45d3f9ea0aa5ade528d27e416561cc9712f653d94d4a494ddc9fa6b65468a5c044ba7446b3e5e85b24388922574f2daafcfc3897c49be959324a2a1b239292333d6eb116e2890b26ecf23e0a4dc8098a8f648d328c2e90539cdc2fa5f495468f123bec356285))
(u 6 8 0xc915a1cd1b351014f862a7ccf4692314e4091b5bd35630d14d8c8f742ccfb691307ba6983192be46cdb2b9ec142374d9281a58a8d9a8859ee9f1ee225512b33d8db3c4de9a9eac60b49)))))
(br 98
(br 99
(br 85
(u 6 9 0x722ea8c8ea548e9f236a344d523468b634cb4259351bcff338875693f23b2341cbaa10b13687a1be4e5941c57e6d398b154a4c474ad3991d2b417ce68d30832cfcff3695311)
(u 7 9 0x2346917e539529311a2a4ba47439afc8eaa58222d5aa103dab4c211b39147271422b51a736091d4b5531113e0db1b3ed062471b11f2b0659f93efb51892cb44ac95dbce69cc441e51f033d895a161ccf67917e0e7253d81e45fa364a71958bf859b526b1))
(br 105
(br 85
(u 6 8 0x1073e42d984254de1851e6d0562784f369230d32d11ea1444c2a32467c90547437d5d654991d509e49892d2246d9192d4460ea9)
(u 7 12 0x2a43fe222b60b31146548a356c1c53be48386d1465f48c51c1d5a2bea7a5e6d25f2311af953b24475422a41828d9aa3aa11827ca16ae224c1474f94169211260a365a0608a28546cc52b1257b8a95f98f57d473788a7c4d94221abf3fd264cc5b1b5520f652d0336cc494a1af941cfe4a488c6d0d5187fa34ad0ff989f33d26f2d091d5d2dac92f2af23b2c350ab1))
(br 96
(u 7 10 0x11a1fd26ad126a9142a71420baa13d8a1498392065d0e69346a8c11d3e606bf0ae26f05206bf39a353619c7f10593a3673508bf236174e6a12064a45fc6cae19e9b46c5fcace68d51adc3e49ec45f628d7e0f7abcdc3a8732ecf52d475420a145ab439adc3482f9f2734987388a8d1a08d3983f984ae9cd43570e693c44398fb94cb60a9f)
(u 6 9 0x17ec317eb113a1cc9d968a32c61ac914e2fdf2142a7648bf17eb108b96b25522347ca2282b0c5fa7c8693743536234a195ac43d9162850319e5f91f2d95b2546f7))))
(br 130
(br 86
(u 7 10 0x56e6f2546440d9e5c9275891964cac7b855d272942c88bdd3e5bc50a23590739ba532d1f2508414751a1ccb94ba4d9ec11822634d32440e5698ca54e12731306161051106d98b24c37b849cbe24cdb3148c5ca5d62d325a40e7a25b27187038589692bb79cd037b840c25b78fa969e44b9b562c7)
(br 70
(u 7 12 0x26ebf13695ac442d6e126ab5c88dd3488cc48890b2b03cda4da3f9472558b4c255562ad3d5384acbe9f7ba162467fc0c3dc44888e28e92544471a49e40f70392a226120617d461263507349a0725444f61114b64a192da206f701cd7f7149d1e4a39389b562c72ce7f895d948ed5d3e0c749aae31e5a9f85919126aba229f7b816eae9f2844987396a8d9ec1)
(br 96
(u 5 7 0x13d9593d2e8eaa70de6988ea4e524f5ee85a7c13e8ea4e5246e16b7)
(u 6 9 0x1621626d4f493cb66225ac49c41b52761216561b48e8f99ed241b563031572d92b4c4a64e3dc0db253d86d38ac5a6207254c616c7))))
(br 86
(br 146
(br 105
(u 5 9 0x4ba9c98c2c61bdc25655c1c42c8cbe24cda1d46d1e4a1a5a55146853d896b2496b1d2eb1)
(u 6 8 0x2472921612946a8d9ec905493ab330d422e44b546b14bbdc91885d7c95a17371ef2388891ac4c98189d0e225cda25cf208d3dbe5112aac65ac7))
(u 6 8 0xc97bcd4469f258a149494564c0c7ca8a428f73249d1ee54933a5ca66b2d23225285a7c234a13ab3d8229d0b0ca23519a288d4aac58e304a742c444eaa28974aac5a71d))
(br 129
(u 5 7 0x151474544851d68a48c469ee19552bf92ac47b8754949297552c9)
(u 6 9 0x2fc7cb043258e3a90a3de8a192c71928cbde6a15d468714b9251d552c7192324b18cbdeca9326a17f357c9254d58e24ab1325ef2d))))))

set_option maxHeartbeats 0 in
private theorem b137 : ClosedState 218 (0x402000101000000000000000000000000, 0x2000000000000000000001045fff440000000000000000000000000) :=
(br 129
(br 143
(u 7 14 0x253434fc50d6523a7b94929506f22dd51868a8bfd29988f90aea96c6aca3b293893f13146d04bf5b1418d92d28f5d1377f25aaed6e529524224d320934ca6eb68d95d635572d617372829ea622b33d133418d91d868a0a432b243317f91b1225ac2e6e15a0e56b1916aff25e52a715715c9924f5f9e85ac742d51aadba90d9089ea3aa5236bab9)
(br 140
(u 6 9 0x26ec53dc26e9b7b98a294b527a9114ac753d3c4de161064dcdd8a09385a95eebf14a2d54e29d8a11b2b257377bbfc5096d3890650d4f2374723727538a52b572cf)
(u 7 10 0x4b496d048599f2110b9b99e4ed377f8d333c46a4c9b89b28eb6c59fca44b53d8890b2be8eb3e8242c7f972cf908ab90d9fdd467862db67e0da62db5ff691fe42cc567862e24235276d42d7f5d94cac36836a36a2ba94e13646a95ee31c86ca447652b708a4366e9962951256b725691b15276792733c9bafe1731)))
(br 123
(br 94
(br 140
(u 5 8 0x9b269c425d362cc9b3f95155d211374549cdc8dc04a5932514daa7)
(u 6 7 0xacc047cad2406a33d26e5461a8dd042649a47d12226227cd14215fe564f2097bc934bcab3014c87fdb4915142ccca39d651321))
(br 82
(u 7 12 0x1070b16c9b036c645750b94a460db4b8c98526484186f280937a891b9ec650b570486f30d4c9215c89ec8df210d4b830afeba6924e77086d74c29392e9394cec838975764693849e8a16ebb198dc44498a32592b2d89392ea334cd627a4a519ae9841d9028506520932973d82161a3b12725cfe491299daa27ca05371f)
(br 76
(u 5 7 0x2e6ba2c69b9368b3d0a1aea1ac505731d661a4a1519728d)
(u 7 11 0x46d955a93137112528d9fea117236a7a1fe889e4a11366f568b3222a32e51ac31022ba751a56a2d4c511fa0834972b5256bb3d2e83491f4448540ad61a0e29723e88897c68f5751724a4d2b512741d021fcd368ceb45075349f28ca155a262952235b40428ed28923e51646f90f9544524044dcdcf3192a2515f2515120a8c366e49edb752db5d34ca4888912965b49ae51a9f))))
(br 141
(br 128
(br 94
(u 5 6 0x24457642991379092726e739ed64a894e546a65655590abb19)
(u 6 11 0xaec6486c8497cf4a384fa3432972a534822cae565069f172a521a9ea650b3b0a3a8b2946a9a5161b1f29a1728dae86d15d8c95d94a368b110a586aba0d289b48b4d4c46d76532d))
(br 143
(u 6 9 0xe69f13e459594bb3c90a52a70539cd3e4dd1656529464aca274257222486b20935d94852a9e326d0fe448bd53a642b29f233813993734e4e5642fce7290564768b9bc66bac5)
(br 103
(u 5 8 0x2a212f19aba84ac8250ae0775d36cf632bd11662cae3698b11089b48329a6b244e532d)
(u 6 9 0x444509591324fdbd0a5ec649691195a3329089a089b9fcacd5c4f94e3fa84bd8cc2c4640e7571d97f5d5096f49e221794cd0489ca65ac5))))
(u 7 11 0x49d4a9325b01056cd53e10a8b52893a95270b0ea2f602538bd3982b4a5ab97a39a4e9615a93404569015ec7d2e47c29d327cb1c0e669bc9017cc345292f47f2656d010c239d5c49cfeba2b67dc1d0b07badc7ede43501a5ca65a14b6d2e48c94d9ea9c27d8e1f76d29e52c50b953cde17e7e4a4c74fc0449a9e9782452729126c74fc2c538959ce8a404a79494308d49cac485170b5cc7e4ed3))))

set_option maxHeartbeats 0 in
private theorem b138 : ClosedState 218 (0x402000100000000000000000000000000, 0x2000000000000000000001045fff441000000000000000000000000) :=
(br 90
(br 129
(br 103
(br 140
(u 5 7 0x95dd428e56f724e858a18fb990ba62dd6568b05fab33db494124b3dae8a49f68b1b)
(u 6 9 0x2533f10b3d92924f1b42d171f0fe3d92707643add4611250ef3210a73cd04beca44babf4945cac4fe523dd3fa4842e9f4927f29b4a423265b25))
(br 88
(u 6 9 0x8729c64a52252a5928a58ca0c46e3e1ac528ecfe25c892951ea30fe124731214495ce21b494a943ca256e2948947a6c29e3e18aa312ea70e69b3f81e49e4b8fe9b29dfe2942aa9c4ba6d1e7b)
(u 7 10 0x4850b12e2428946536f70f2445124f632a7053937652b8f747cd214f1f1a64ae32f713629a6953b14f62ce16c904da9e4614f0d11622d371f44adca482d31b8ccf4479fe8fca54e2528cddc909439483b50c576537754e327b15d313698c8538c26d125b4a0e528d7b93d5749e93daea5b4905ca16f244c842feba176ea26f5d92ca616a5)))
(br 123
(br 66
(u 7 11 0x1625723c2cd3e1c50b67838a5b1110d3090d3ac84d244d64908a580b249099e2172152ae4a28411f4893251e0d29f3258e5c90b2b691d46374929a29c91a7e961e49ea954d0f2524c3238d8b689baec8c58d36422950726e8fd344f5fe9ba3723a88528a53a9634d41c13ead3ac8e8b19)
(br 75
(br 92
(u 3 4 0x1171f049a2a4311)
(u 6 9 0x1112b4446327b095a8cb65447145834da54527629c718fd44f6811126485b88942445255ea3c4461a5e90d968969ec88a5b35388c923f29938bd10d4b652b14d84fc7c51637112f63249))
(br 147
(u 6 10 0x45911a6a9523033ccea5458fe53acc4ad6234d2b52a8c2b91e9b11e4450210279ac88146e3215c8316d9dc1e5214b1f445729f)
(u 7 11 0x5452d13e8314e33d3f4f9ec1eeb69d896b3e3616c6928656a30bf11ab352841916a55384597494972bf92a710b217a553c911349ed3e2f4b31623497a7b06994a953629c9f0cf4fa0c50836a954e0d28323c814f9ec3d847a949f9da3616c6928656a304f97b233d9194a54a9b30d744953e116a7102b35e8638d32d2f49e10611f2d3da7cc34b))))
(br 105
(br 147
(u 6 9 0x14725a88b142ad1e23d1251e461566b83c0483c2c44488d354a91a9c5b9569f96313d5354e5f52837aae0f1f)
(br 150
(u 6 9 0x16415e1a63956690d34b0a564a522ac8695669a58ab23f3f11e23d2b55c1c94a96de6123e9f8c52c4a79188faae0e11f55dbd12730d26481fe3686e4c4ae3686dbd1285)
(u 7 13 0x54480af423f3f22209f3d9125b9f94952da6de4a471324389927b15988c8c4d94e85a96ba6115d88844da44d8f75d8f9cc8095b8f901a591f40485a034b0a74489ec654952dbed25249fc7ca4d2c3d91225f1952dbea21b427d627b10b5391958a96ba8514d8f88897a8f93c91a0e61ae880af69721)))
(u 6 7 0x28eb112d42c044d4c983845a154b0b1563d89f1869648c45a9453ace4e4f496ac5014b8a542c52c044b9193dac50b1b))))
(br 105
(br 144
(br 54
(br 94
(u 4 7 0x157652250b2a23094af740426cfe2652eb1)
(u 6 9 0x24caec7c2263e47d4ec32fc85adc4c87349a061927b1c52eb116e0ff0b1fef76190b206f75f8436067f086ca4929758a9449e3e9490b0933fac56e524949629529c22e0611f55a9d2fa33ed92ad))
(br 72
(u 6 9 0x1035747d0a764cb4161948f45f9365a5361aa5049a644da88619a4c229c9394ab4116ca4485ca4c96a261629493a7dee27eab27e02bd)
(u 5 8 0x13b80c7441e161873ad15ee0f6992869758ab40b94bac44ba263e41d318584bab491a7deebd)))
(br 150
(br 72
(u 7 12 0x17b4120e4b90b98a6462862c1d322f512072436a2629a485a6663591562ad4a5e98ac90c78583ded2a2a3cab0f655b1e461256288980d3e36264a7c6cb78bd398c94baae3f4910d7b923808a3c952785be40bb614a98a21707434248ca25d571f52852b1442d4ac32dd5b29)
(u 6 9 0x132c32dc4468a48d8e3e61af721a8d85397ea52b58f0b0b74ca1a113498dc7c0fe9f5ec044ae462663e5a4993241269f498d8a53e61a2645292ac912652be58eb1))
(u 6 8 0x214a74049482e51a930e264a9e3f03046ae4898f93d29b1f53a03272827c9274ae322b48caf64614abf2e4a4af63ef7)))
(br 99
(br 144
(u 6 8 0x42c2070b96881c2e1aa506f7bab4858f707aba90396c2d5a791078583fbdc3793e589930b56896c04648c99aa32f706f2fdee4f86f86c2d4a85)
(u 7 11 0x4050311a24c859a885237038cbdca5a4e49d2e11ab10b147abf0b26258b160615b0b103af8ada8a3458b15ee0d2a714ac50b794e49cde160f6a562c0c1dc931cc3b93e962be8d3145fc2e06f7488b126e4c64f0b14e8092742d631b292236a2605514066a1f32585bdd0b2d))
(u 7 10 0x17ea52b42957e8d0b14683e8d35149d5a1f44360693cc58a294ad17e295668d16f39a4e81b152212e4466ec32cca4afc2b66a93b250b2d1355f97223e67cac588f2711920d2c3b24da2c4f27f26d5a11b4ee0625d3640e32939b4648618c919232498691e5ca154b21))))

set_option maxHeartbeats 0 in
private theorem b139 : ClosedState 218 (0x4202000100000000000000000000000000, 0x2000000000000000000001445fff440000000000000000000000000) :=
(br 90
(br 88
(br 77
(u 6 9 0x4b9ec969c44dc3f91f2d52896d7d2f5b14a57d2e2de7f47cf74d1fe274564f679ae91b09e79a2a5b231929491115f3cd068a15988d7d6d9692d57e733f)
(u 7 12 0xa712311f2b1d87f2b656e7695a3c960facf0cf3ca3cb64b454d7c91b151935a8c5192e07696c654e7b129be8976389d3c94111b64953112369dc668a276f70979dbfc91ab7370a59da8a2ceadcec8ccdeb347908a0a536d282bca3233d9294cec63425c9652a14719d8a55ba4b599688f11f4f2fcff28eadcfc3c93b96b3e7283))
(br 82
(u 7 11 0x11b1ae32a334c30a6c4a5ee4a6424a45c87721a99a441abe698a72eea9bde327b2724e69a3dd018896d2d22fe73914f6528d2965f8d310e5fc64861194ea1c4653aa3bdc74afa3ea783f89f479086f10a389fc8f7b88f33c466d29cd3c3dc7d0e23cb326ca7894dfcaca534b9ba0d7f0b)
(u 7 11 0x10b12e7b4744668a90897889d4506328591994a0427719948471ee828d14e518bf3a8a321675302605959d8a7ac9a62226c51a04909a63a4f4a5a1c4dafc3eadaa2a3aa346adc1ee321bc835f9194b90b0f27bc654e40423e8927c8444569565128cbdc44afd36bd202404389193dd650e2167508b53936b71367b908972b41a54e7b7b8268d35308aa6d044ef02b68c522501a2a3546c9)))
(br 105
(br 82
(u 7 11 0x24429cb99ca74c114f85a1c23cc1a883fa7460a4e528f91f18e24c5492283b4cde16bf25a0f69721c1c6727f4e8bf47d52b12321b6521693698f29ae86d21494b06a2a291f41cbb87e37b1494a0d5f9c89fc449c9392a6233b96bdc276f7af855e569dbdd7e2964a6b7374edfe29a0ad7d0727aa29b63f21)
(u 6 10 0x121192f72c48c8ff949023fd1a2422eae447e42ad648b2a1412e7b3a89742d14499361fe7b4bc95629d0bf25d3a3dd5a07ba2a5c92a741fd2e8558af45494e126852a562c5))
(br 84
(br 82
(u 7 11 0xff21658df4931515888f5187d23cb920e328d1623dc18f4538ac63231cc308332ac65a971ee496b20ce38ac68a186f71fe67896df53b494feb19c9595344cd9426cdcaf8ca4d84d3bc94a6c048390b244b8809dc11a652be6b9285b0ee6e7f5984b16c234da5ca026b518490b1be8ecaa99296c95014d8b142c1fd1a19c8507232cb56285df506bf)
(u 6 10 0xb929d2325c1d52590a8ac918e58824cca3aac52e106990ea1750a28296d664ab15f87b9631914558c8c7fa46bf4687513190c942a8ea569334564a74588b1106995f86d33c33c6db2cb467d1592c5))
(br 96
(u 7 10 0x33d4b4f49692daf936970bd4291f33d4a14b4f14acf4184dcb99e836abaa8ca5eea51469bb151b1904466e9b0b74691d4ca8d8a2344686b85a4c4091a26a029b00e6334d4a51a2676d2fa49d5e3a53d3785a0d4abf)
(br 99
(br 78
(u 6 9 0x11b5f12946c8c588c352842ac50630ca893b42ac428f4d9c838ac6a2a546c645190b5987f1268d58846a169352afc11aa58ca16c9)
(u 5 8 0x539632d03ccb562c5085afc0be58c46728d42885afc3de3285b2522a5))
(u 7 10 0x3244d94d8c8a6c650a46522a5272444c996b1452abe27294abe9b314245339c858d64a590c2d7e1214e54b0b0a329e72c56485892b3ad9464d54536caa514728f932f9594a5172d282137c2a969b3912ba389bd1eb220f6722c4293275a093114f2b0712151b37a6d16329d))))))

set_option maxHeartbeats 0 in
private theorem b140 : ClosedState 218 (0x4002000100000000000000000000000000, 0x2000000000000000000001645fff440000000000000000000000000) :=
(br 123
(br 90
(br 136
(br 84
(u 5 8 0x2665529433ca599a36691299fa675d0d2948a544885a0c9b58c842c48d3e88d3493b31d4b2d)
(u 6 10 0x4cd3b25a99c2d1909f41834a7cf62248d13e5b27669518a54d84ee5b0b0c19da7ed326719ae9844846921679ac8a55c8b5a37458ca143266a2b2a2c6e3297))
(u 7 11 0x8d2c42a34d8ca944aeba2da85d74aad46524dd41909211634142cec3595a296ba2c4b0a4aa5146c9308a53252e119aca950a33cb1161a0b248ca52a534cb44a5025447faff410c3354681a4f68158897a6f194d44293b53441af95d2a4db5913ba893b83ca54a2cc22d52a312b519669764c7c64a42564c95046094d3049f19a5815d13590b138a6e53c650a1164da24c915f4ce6e53c652ebd))
(br 105
(br 82
(br 150
(u 6 9 0x184971f2b0a4a24cbd256279573096e729d2960bdacb16724ba4431cd249aa417d2e4f836ae2492b69d8ed862669dc457e46499c458e85)
(u 7 11 0x612c2446f69712e912421ee72184b64ec9727261498388f7395ea74889110ff3952c9e5444ece49788c91a93948a788d74c24acbd444a8c7c554963dced2ec1090cbd63136459363e4849c93fae9343f88835a745c98f5d1b526a908fa5739aa8f91f33946860d442c622aaa6b3926695d163285))
(u 7 11 0x30496a3ec3093a28773a8ff4b51f172939288c9f3454e449cb50ab123e2e526c909bc458225b2910a54c4586588a94b425ceb2164ab45694e5488d3e460953114f8888a30ba9f9ca1444aa562152a329d92c524a90897a288526c1ed0a9758890a5d5a0822aa74a2b046192e910f9969339c83b4945f1f271a2a153ebd))
(br 100
(u 7 11 0x6148a94296424e49731522a32962651a4acbd47e322f58a14b0b908bf276932329a98b1f14ebd9c87c8ad2acd425d324d51908b1589f0b9ca9452d932f8619d916c596a744c555484ea1d53a4c50733d8a465312db29061a64ee1a4778fa2249c848893b3b89dac5273909228c939d89345cb54aa9)
(br 95
(br 82
(u 7 10 0x24414b969ed664648d49a148c9221119cc649c9571ee221fc9baccb50aa32324664226441d2c44a4a6125caca165a4b53109346a164d9844ed2d10a5f4188d49d2e729d07b328b923ef94684a51a93a587ca528daa84297c4d50b5747caea8b118cb0421477598969ac35c6d2b5188525a4d4d8abc444b55742df506a9)
(br 78
(u 6 9 0x4ba5a64a3065588b328d322dcb430acb1f0a90a94fd051a1ac42c5635d0532234a958a144f88d1fd664daf42d93542cfe4ec9acad0b4693693)
(u 5 7 0x9f1114684e622854ca8c4f962146cf106c14caa4bd)))
(br 140
(br 75
(u 6 8 0x2c4a93046792b598b19688dcdca72e63e9d04ecb51f6191116595c7d724451f60a949b9335385993737266a72e53abd)
(u 7 12 0x10a88ce4488ad2a2a542cb442ade216725b4a712242cde5aa311f388f90c47c9844c6821d69a7c9e50a1665f22c5ca4d1f0f6bd9c93564c5b66a8b13759be65a9d16627ca35b4e22371f0c262c44bd10a52a4e6e24d72c114a53847966a59baa458a2233e5a27ca5859d2eae93162166857ccb53a0b66093c0acc853959d5d2d4e9828516696a2249aa54a83))
(u 5 7 0x59ab452aa4528b129452aa6da2a47ca36be10a2da94b32f66a9d))))))
(br 105
(br 144
(br 82
(br 143
(u 5 6 0x1fc8b2766112920f5930ce42664d44916a903d9ad261ed3a12d369ed6297)
(u 6 8 0x44436a4ca725e24cb2af53a4b4369529316b1158ccc968b529e222ba6113a36a5c9f92d97aa527292722eebf9985ece45e84faa5274b2ae27cee5f0b))
(br 90
(u 5 6 0xaeac52d16209b3964c7c8591f5383da6c8958c442329fa5835a2672bd)
(u 6 8 0x475451632512e12f113c95275165949251d5620ff9d9dc4d89a5144bc94ef1f24a3aa4d929d2164b8a6a76960974e9d6aa0659cc7e8a244648975ca764abd)))
(br 150
(br 82
(br 172
(u 6 9 0x4f0da610c615b1918cc24ba4435a3e1852642c4f00d702c59c984b69d0c547c9da6f0b2d8d205a36b1526a914e8f85882ca0d7e3b0bf9ba5e8f0da83b1e1685)
(u 7 9 0x13345d3f49483217371193e66617f372db178582a69e9394d2c21717bf93fad8ad30442c45399b94f2c4a79ad4f3d26a045cd4a2c1b2864dc5359c812ec14e963332d29cc2df252c56f4a85d8c5393756e1656f2f3b0a94e53a4e562349613042a58b3949db6532f))
(u 7 12 0xac8b55f9a461956f90c15a444ce4a9a0a225b462a46522adf28d036aa58a15a2ecbc55a1c1dd5656a8d3a23434cbc870b634a8d6ac90275566b978628494493a495229f2d57ebd0da1b6ca3e4c90fa654e91b1ac11a7bae95f5b4d73f0d7070d6aec8d6a2a498c6539098a7d7af912648ea22267a8f85d85d650ab1))
(br 143
(u 6 9 0x8c97d2de734d18b4125e5467a2734dbacec4ed41978471ed7e2334d58d142146494b5d0b13dd453a25ca55497514ac59c84e67e7b16ea89529ca2436a956b59)
(u 7 10 0x27c8d10b8ca9454941a894d5068ab1101ae8a92d6a24fcee23485a9454539a690bacac50b3b0855f8f209799a768a0a5226a36f52d6a60880d3d3f0c59e9e462cbc6289725ea54eafc176b240ac672bd0bf998c123c5193958a7c29a9f8595962afe6e2d533137549379e8a3adb14515595ac067f11))))
(br 99
(br 144
(u 7 11 0x252a514abf3ec52ad40934ca96522ac8524cb50b15195649a966627429562214934eccd01af858a74b50ca5aa96a2a914e0a5b2ccc5296a46cb2ced0b4758c64b78bf99864a74b52ae2b37f24a77968c99da965e1929d049a7447aa59210a7b24d7ea50a588ad68f0b)
(br 136
(u 5 7 0x25a29d8254a9428f1958a0285ad4c084c562859c84fa0c44aad52c5)
(u 6 9 0x5049904e2eac48ca669a9192d6b2a50c513ab12957e294b18c85ad44d2504316829914e85a948ca8251d0bacac50b3b02fe1662a9431662b1ac92511ab52fa4c91ac5a092f42c4e53252b166b2d)))
(u 7 13 0x5b4a0a226056d5ea142359e0994cd1f46d051d4e8fb4657b4511a25d7a4bc8ca3497132bf4ecd48889f222cf4084ea7c51b3d1a2329c9ac22d4e795ead4418cf7d96a09e9d11acf5184d63e9d12f35a9c9ea42cf4b85fa645faa49aa9b193fa942fd0614abf4d827d063ccf5131115b8b74fafce625e8325a88becb54592d2831f030da6de5488d9cc4546c5))))

set_option maxHeartbeats 0 in
private theorem b141 : ClosedState 218 (0x2000100000000000000000000000000, 0x2000000000000000000005445fff440000000000000000000000000) :=
(br 128
(br 90
(br 129
(br 142
(u 6 12 0x8d16746adc12e8f2dd064d879518f6b12964a65aa511a26d6e33c3ccfd62233452eb2d528fc23546222cf2933f2c3235888cd14bacb54a514ada169dca51b5b96cbd)
(br 150
(br 82
(u 5 6 0x5c42c51e63d949b98e224a947c444e53a2c50b1ecca4442dce51f29)
(u 6 9 0x378a5ce4c194894cf56e8d0bf9c9118caf42a96d1f545a5846d147d7b892df44dce663d9642c908fb288f8889d23489b693b19eb73e892b2424a4a3dd3d9dc4426d1267ade8ab1))
(u 6 10 0x14556562165368bab106d8c96246e16a59e83a83dd74bac92b2a54e9412836d2822e6533d16d94a83390cf9496264d745f53d8889194a83454688dda55d242c94e57b25)))
(u 7 11 0x88cb42ba5b8897b1d1626490a3244a692a525a850a949c3f8ec4636c724a2f63a2222f60f250b18897b1d938bd9089ea968d035926728c89144af41f67a49642c920e4864647d114767eb196b4c32456512649218caf66a17d4e894ab2b1aec7c9e89f2c6bb1126e8daf64a123589295284bd85925b16231d928513a50636bd11b15d9da3cfa2c493b268a2a42fa3cc752c465af7))
(br 94
(u 7 10 0x4d492a6b2325c9aafc2fcc99ac843e5351199adb4aa4884ca5c53b254b2d1558d8979a85292f48495aac6e5ac105cc6d7e173250b992a6a9d16992a46721ef3560827cc0ac66e2c6368511b4f89555a44122bf3dd3e5b51d58a765a474104b94e85669b1948c9429b194881953264ae4449329f4ecd642d3)
(br 98
(br 129
(u 6 8 0x2a409e48afd4a9d052afc2957f455488ca8cbf575831d13258832aa4c752869ac4a2ada1954abfba879132a911a64a8c54ac46098ea5a594d0d354c444eb25ef2d)
(u 7 11 0x2461575352cb42942dea68d94a2214996bec39952bf8eb049fa3e3063a3e4275473514b60c764e264a910ab1054b24995181269a8558dd42a5325889aa64c92c50a0a98ea64b1498912a4c134d2e5ad323613abf34e3e888c11527d1828d05fce43ed763e9d9a89910a34a34a709da8d0ab10da264c967aa418e47afcc9549354ea965af7))
(u 6 8 0x23488d552d1295265a12e931532d90b1c11b230cb19077a8a8a3326596afd5217263c641ad064998e55c4f4eafd8303))))
(br 123
(u 7 10 0xb792e9d142c72720a3c2e6e910bf4662634e0f454e844a3c4466e852321232508d34e4b4583892a44a585a765abd18e69889cd4698a32957f2524a83a27454e8a2881a74c752c644c8c72754a2b45766ea2a349d4fcd582c5)
(u 7 10 0x8ca744cd3a5164abd27a45c85ce42f60e8bd153a23a9ea9582c513a20e2da76522549b9070bfa3c5d3ab1092dbd3a5594b2c52f2fe6f0b5ecb4858a59e824a8d52a763a6285fca411d3fa767a0bf9bcb616bd13d4e44657e53d153ac5698ac8bf52c652d12a29cc2a5a47e329d52851afc4eabb1962c758303)))

set_option maxHeartbeats 0 in
private theorem b142 : ClosedState 218 (0x4012000001000000000000000000000000, 0x2000000000000000000000045fff540000000000000000000000000) :=
(br 123
(br 140
(br 153
(u 5 7 0x26c63b2c959964d6971d15318e16958834dd3c2952e0735f428a4c2ccbaea9745)
(u 6 8 0x5ae7b1f0cbb194f85cdc4de9f2b23e14f6397a571525615f4f97d2c659815cd4b0bd24d3f6b9b9372e541065daedea5a64a7a9e5745))
(u 7 11 0xa7cbc9793b85ca414ac32ba990fe4da9ea31f28a19c934c94553cac4265e2da9d996a92728acd63e5b4a0c2c4555a4552a4ecd656c909bcad413e88994b85ca49d93f4e5371f26ea7945a0cad3215f2b84afc06f27ebe9f8851be9f338e849a5449996a5949091373314b2927715979414cc09faba4ccb4a97b0910a4bd9649a9e56d3))
(br 138
(br 153
(u 7 11 0x58c9a93b1466b32c5195f57a6d1b230594e885cf441d3c378fe9b528c09a4a54255a33c6f28c3799e8b2ea53e96515099e9fd2ac9256af97f4f9234ae7e2129dcf427eb69b9789ea5e6f1627f1234da6aafa169fa7b4ca5abe678b1147674f67e4f4b3a7a9509b24cfe57ac69efb2961559ecee3e42ccb2ab3b97897a0c1c48358d2443ae4979799ea9e9f19)
(br 151
(u 6 10 0xa0a1242696972126790b4984997e6496e8a29c9348abc4ecadcb67e27741426ae22d17a5a8c4652e5f8a51529d64909274c50ce2fc9a9346b1c315965e841af462a958e4b546d3)
(u 7 11 0xaf9fc49afc5f8849f72baba8c4ae12af226296af2fe46c725234e561223fd2c16c3e1fce757296a2b4c1f696c791d3c968fb91891514a2a8e9614ba7cb52363896d3d2328b2b69c5cc692b14ea3abc7c2c6a7cb62e5b4bf5052d8f869b0d090e24e5294a972fb958d316f41136a2a9f1711a4d43fd7d2e24d7f090fe25ca3a381fce6af0fea349bee473f)))
(br 132
(u 7 10 0x1626506999562851299aab44cc67a673f44e8a10b5725f2d9aa7428b231372d57852e2e2bf7995b4c18d5569a9e7a0c29e98c329364d0af25ebe13427e566369ac457eca25e7e9d998a7038cb5a6b117e19c7f13f5769a4e529514b498515049792a6f1940ad39a4d5e8d7d8930aaaea7da648c252a4a34e6932bd7ec5)
(u 7 10 0xb103ea1562bd0ee1353f4290548885414d24d4fa9d0406969ed9499a03553e89c8e69d29cb14884bccc85cac61c5e8a950957d98613c59184fa1f46510a595381fcc293061a4924650a7979c6522973745c7da2f2f8594f07dae90a4bcf42142c72a61ae96353cd64bcbe66a5))))

set_option maxHeartbeats 0 in
private theorem b143 : ClosedState 218 (0x12000005000000000000000000000000, 0x2000000000000000000004045fff540000000000000000000000000) :=
(br 138
(br 99
(u 6 9 0x1193ea4c49a344e856a7b052fe261bc85a9c8b8c94f26691cfc4295e50c9df69f09ed3d331175d8c851a3482a2df6a5)
(br 78
(u 6 8 0x89c64fb14645a3e28e06b711a1175728e0a4f481d7632a508b49899dbc4f51a8cd167622c5b4cc45a8e062fc45d863e9f)
(u 7 13 0x850fab11a61f57e7d9742667d4256215f5d1ad3e8d0bf34e561272734c26d2a5f8f2af7d8499f4c6a36328117e082a475784a668d15a1977d5b51a6519e55d3346a06562b4515168d11a419f63267c3e8a30e640abd1b450e652d03337dca404daea842d947058e8a53ec51b4cfa27c22d3e1169f5796c22d3f454cd1ab9)))
(br 132
(br 158
(br 125
(u 5 9 0x88889d2449d5c4fe571139cdc0e693286ca5159729093b2913aba741bd114f932c7)
(u 6 10 0xcb58b4c31d964bcabc9e0a4a57f1309f3289f3992715e81a3426e6d3997233d3aa182839a7da62073726e732757f2b))
(br 142
(u 5 6 0x2964dafcd3137ad93749e5299bec99855948a49ae8a1a66b2ab055c88d28494d853b2b)
(u 6 7 0xaac8c7b937509a61cc9d5fcac15b37509112bd7f1324e13e4cb1e524a494ab49d95857997354e41cd27b6ca62705)))
(br 129
(u 7 14 0x142a31a6053d754b4f0a5aed6632f714a4cafc47c3ea2e8d9192b6989945d7e274c729eb926e31d4a53d335cda4206b25c8c714f36cdc2ca754b5116b938b90abcdd024dd3a5c98ea5a796b0fa792a63230b32e6ea5acd76333d14f0b9b0d7428ebb2929e2ae51a2ebb3d8f96914a5cd74575729918e137aea94daa78cc142769e45d4641d1963a669c94f4ced2132bf17f0147c99c66bb1d)
(u 7 10 0x539bc278beb11420c7a79bd26a51194063a42c7dc667a0a39498e9382a7c8f87d14e9f26653a945ca8a998c83ec64998d32854e9f1199994ea50bf3e91a2153a999a82853e52a9cae8b94691f4ea660a2fc0739ba6ed621c9d17e4dcdeba9929e44d05aea9c8c91913ed380cce3af7))))

set_option maxHeartbeats 0 in
private theorem b144 : ClosedState 218 (0x12000001000000000000000000000000, 0x2000000000000000000004045fff544000000000000000000000000) :=
(br 130
(br 128
(u 7 12 0x12d25a9d232bd053ca6461729527e9d9082fcfc9ea9e6f18e29d3a9f93b4c1466b32c94a6ed6194b92f4358f69dae89b32c949724eced4e03fa757b2713b93c7d86f704f966484575f1274895c2997f1d23f611264bc9ec9e77454e81852b1d16e9d29e7da357225e22ca2a7afb93a749788b27afb93a958f15)
(br 140
(br 138
(br 92
(u 5 7 0x2baf8ae57ab45b88b1162baf8752b8529953d41a744f8679275d04149d3d1604149c9df68d)
(u 6 10 0x811945086732ada56ca41354224e979c57a22cfb46853a82912be57a955ac7052a9d130a2934a553a2615af8fb122a744cae053d149a7110352995069d))
(u 7 10 0x4f5290bd85897c2d8f2113e4e97a20c52b2ca110b4eae53242ca88bda2cdd271971f61865994bd2b44aeb321037dad3650657270399957b4553bdc29d8e2444999e8b172994686d31c7b9621b54e650c8d767ab9528c323a53cdaa7568aeae448dad812ba3895113e58e3f5d32a94ab8ada889147527aeca53b03))
(br 92
(br 158
(u 6 9 0xa58a393aba23ac34ae8af710b1328d8f88daec0c169586ae8d8e8276d29128e4e32c2be175789c244265e13f57938afac309958b72363f15)
(u 7 10 0x1290d44563a951153885b31c7dc8616ad0c7499033a8cf24e2a8d0499c55a0c25b28d3f44d2a2850329a3dd03aec7cca9d02de57158e88ad644debb295288ac9c4acfb8a9c418eea8ac2d5a1ee75212819ef2909aa8b09959297dc551b6d07bca51512b69a563a22a9a9c55a2864ae8a63c54454b6cf3dd1b55))
(br 86
(u 7 10 0x11d848f790cdc8ab1c8492123b1f81a2b2911f30dee0c394db51d0a734a3b1f8188ea7415f2789a57298495718650e132b3ec84884d7e9a0ff438ea745fd4b2be26c78ad84a88b4937a8c7e0647457cd28ed84a081fd4f277db1e2a26f2726e948476ae7f4ecac09793d5cc646857e4f573fc4e133d)
(u 7 11 0x94a8b2727230c266d72ba2bdca09698fc0c8eac24acbcbee8b1523a4a64e11da290b949cc578b2b0a04b588ed86524767e9d958bd32c253a1bc89d674bdb0d5e27090ca2365263889c247b9cc1b61252839c251b2921622b0b5290b24cf746b1c47e062b248d7d1d0acd7cd28ed8489b1e2a14f272c2938b0c9cda5863b2b2af1384a767aa1)))))
(br 138
(br 78
(br 140
(u 7 11 0x49d1f2baa0cbc2958f4f24e7b8a33ded62fca29749a2f6264b4bd40d4a6045f9345fa94939ef130ad7c1f6025397249cf7b58bf1ee97e056b2698b0c75cdd6524ee26570f71fccf2fe8e8f93b1175d5065e3dc7f2832f47ccf11663d5f7da7e4e2535724f4509a94b1e9e8316247d4615a3ea8f0216b9e9ac9a20ca72e6521ac40eba9699423f5d919f4186025ccf54b33)
(u 7 14 0x1f74128457d1d95893285f611d4995f69a472b47c50beec2b922e27e95285612e45c856be48e3a998a089596dbd618f9238991327e0a6f21fcd326cb2a2a542fd2a2f6c263a85f73d2768189b22cc7277456496b4fc4aa8a63b24bfa5881df4c7586462974f29f8b14e47d8649e9e27b7199dbe5a2fc58d0d131625fd3c93a66a2ac225ad363cf5f701))
(br 86
(br 99
(u 5 7 0xbf0fa53c8c22693a2cfe53c649e89f5894e28ea7c6489d5453a2665cf4fefb)
(u 6 9 0x585268d1160e2a54bc6446526bf095a6755466de14693b0beca4909aa96d91a2607315d4361555f615e3df1a910afa3a8c38922399022055f570b91acce3329))
(br 94
(u 6 8 0x4acfb1f6469933d14e48d1329cfb1913d8994f14253efab09dca1a4e69cf6022847d91610b4510aa5539c41febe57a9e13c83979f632c7)
(u 7 11 0xaed551a4be5b1923a9e87d0af3ed16328103fcf5f60ff3d1f65f9431d17e51cc31ae9e27b27b794fbecb60228427ada4d0ca1c4652e8bf26cb424d428d25a9e889d770e524af279492beda7d8cb1c10a40a5e325f919698d312b698f426a863a256d31a63d2da34e7a6517ea1159a49062d67da9c93ae826a0449266619ec64fa08345117333dc0699ecccfb3592a5fa4d1ab9))))
(br 142
(u 7 11 0x215551a6b2aaa9527a3de33452021a61fd433d4aa745083ea1602c71423ee021214b62e24e0f2904ec9e33336982fe02c71193591f4994eb903ed4499d742c8615cdd6329d8193328469ae45fc04274c329ed64d537ae95127b755169e13b0313b0199c65eea5052bed4e58850cac4f4a1ca6aafb8488fc8c95afc5caca4294a2753d9ac660611b232fc6190399c65eead)
(u 6 10 0x13d2132b16319103aaa8a4293d40c45e7a85a02d34a94527a56666464a5556430311958a02d332cdc213791667e508a580869a96329d1550f2a2aaa850b2c8616a58c8b2aaa1746b528a5b6c8602c7))))

set_option maxHeartbeats 0 in
private theorem b145 : ClosedState 218 (0x1012000004000000000000000000000000, 0x2000000000000000000000045fff541000000000000000000000000) :=
(br 99
(br 80
(u 7 10 0x227051374157b6b26a2fc1751f3d9289ba7c88af5164bc3c8dabf49c2c4be4a828ad22abd9193d4c42f53d2095b259bb2c458835884f68e6124e554c882827ae98491a22550ba6d4fbec4989322261469250799299d7a4949299c714e9070aa82981aec963a1266d222a30e68a86d9c99c999e9150aa3c9cd5aab)
(br 88
(br 70
(u 5 6 0x51c558f72306a82a7293055c44be2fc57c8c7dc44f6611564f54e2bca7071578dd266d)
(u 6 8 0x11124c144654fc8c49839a4e6e91afc988499e61a132b49442fd267992b4c48c32c453e4cbec2fc929f64624a7d07b929b4989e52705))
(u 7 11 0x9d13a8917e7daa44e91a2fc2f4d656bed1219688bed529f13a43838cbd264e44e4c3412729e8ad9acc49aa1a71123475f698a271144aac1f65551d05378cb91881c9486d44e2414499967114748d7a659868219649aacd3123c29270509385afe6211b312a49e9562299)))
(br 105
(br 134
(u 6 9 0x224abaa4428850ba9290aa99894430d12548449537d2366258539a0984266ab448cb4c551117b2aaf41549c46581e65f7dac899cbc22d2c5490b374988babd9209e52cfe6b29ea4975abcc646b1)
(br 88
(br 148
(u 5 7 0xaf11a4f4bb4711b230b5b1e5d8e91a5b453e4b5d4f4da93)
(u 6 8 0x14f91a5f250f2aacac4ae7a49d1d07fb4a8b2539cdc09251a142364a18e7a6d57ae4126af0ded627c95a0e8babeaa17b2f09392abcf2ab))
(br 80
(br 158
(u 5 10 0x1743185d4798423cba7922246851ae4ba85030cba49a3cab92a6232525081da51e5db0a226d)
(u 6 8 0x5ecac2ac6d2151b350479753e5588f2ac851b51a10b479b56907947ccd7b250f22fc9bbdcb6518ff1d))
(br 136
(u 5 7 0x54c947b97e186da8d2f44c85128b5554c741851a2ad12215321468f2bd733d)
(u 6 10 0x3c89942cf4475724760e4551d0999a8de215933d9593545423e4f3da09841332b8ea8220aae9f492a34126794c81e8875554c76c271030cd481c951a49c2e4daa2a67255e823ec294c9e7b31)))))
(br 87
(br 100
(br 134
(u 5 6 0x1e4a918422c9354957469c43ca463b952234dab1)
(u 6 10 0x2a41c5264da3441895cf44cc7aaec96c22e6a3cad2511b31a2a3c10642a867a3e97aab088cf4da06d5886d50cf50ab91255e8da2c341308309dc9e9b5429d))
(br 85
(u 6 9 0x4ac99bec50c8c24757958a0a4e7e1c4a12c438d0453730e209f14c8d6210b7da466d50d7424d35a5838a225b1614ea8e824d499c36473107111258926ae4fc93256f75187128449ac4db05)
(br 130
(u 5 7 0x58839ac4db291572d946b90531dce2131b098420d3e714486d2dd429d)
(u 6 8 0x10d0f6b908a1b4369ece221b474c4b6b11964d8b94f962a114b5051248d4b0e27329691ca4a5c3562bf2664367e27458c34869723fb984fa842361ab1ae8712855afb))))
(u 7 13 0x4dc4eb240e35b2565653ca2cfe4a147259bafc2657a40e624342daf53130848e6303389250dc2066f9293d0bd2e8df25b0a626d06f5e8cf1bd865f86f5596c0f66f5e9927f5089ab252322a2ae6b5705ec966e6491d1930d55ccc2f49f9b89b5f9927f5484ae46ab09f5599209f91aae928520a26c4ccad7e4ad93030adcdd7e0fc9ba7cbf55c444e97223c95afd56223250ba64a6b2b9ba8546f7))))

set_option maxHeartbeats 0 in
private theorem b146 : ClosedState 218 (0x12000004000000000000000000000000, 0x2000000000000000000001045fff541000000000000000000000000) :=
(br 138
(br 99
(br 125
(br 88
(u 5 7 0x4f9545f91749d3ed31465f8a68c44390a554fcfc21638a34c214a8d36840d350aaf)
(u 6 9 0x1428b0af938bfa7851a24812bcbf9faaca5843cce9e1430528cc7a87139388d0ca28aa4a0aa288a24889332ea842ba663f8d6819fa7c80a225845fc45020ba8b105459b542a5))
(br 140
(u 7 11 0x929572320250850c954a0af30c9563470af558a0ab2c7a7c47d7ca3abec7abe96414a32c6772726631f4b9387b0b62c4f73b2accb91d3c2870220485a86d2a885cda4a6d4485e050a2826f106a71f55221d0b216b1302ab0ba92a94c21033b2f420702ab2953b2f)
(u 7 11 0xa92fc1125cd53412c65ed30b92a6820c28d58c8c2a4a78ca4ccef23558298cb611ee27d634f698a5d852f14f53c8e0a247175fc0448d4e27e2175797aae831310220440830abd628d2929d99655a86461625094c3dc875087121c531dd634f02098562052dc4c35d0c34750cf5a614a8d1b4468da4ea044468228aa41266d52a857f25)))
(br 105
(br 162
(u 7 12 0x233734ec192a745e567d845cacfb2e43caa6c243525a09c4469525352564c047d8a992c44428859d8b0cad018185fbee221e55e8121a9589b2364a1464d9fd860ba469e43ca1427adacaaba1e457a5e8d929b54e49c1e4e655c9442c871c6ab2b09e41c64fab1)
(br 81
(u 6 11 0x4bd2b25e93a66172b1958fb20317b9abc57d3f16d476576f5587d2c26d5ca5245e1b49192508579ee44dbd724ce522a291a673f4be1b3b09ec952b5589e9b57311)
(br 153
(u 6 9 0xb94754f2b2979625652f0feb1659191029509355902b157e0449ede4f5599f8af0fe579b42e6de86a144091e559e69f4906992a021125890f6f5ca522832f86cec4fe7a2e56311)
(u 7 12 0x11e7927495d1c918b7bec82a2e574f14f378ab478fb579294fc9c42c9fc5e4a27f25918a8dbcb7a7f6d22e9fd645bf02b8aa2b0d3e5643517232b0a1b4f16250c965e08f57e4b234ac918fb95d1c0d725918b0d1d3b2c34995d3ca789dc94b79eea7cad1e1dd2b579294fc9c4ad0d21aa7a785cac4a192cbed26d0a1958a4c5e1a2748bc36f629f2328e4349da7caed27f))))
(br 123
(br 81
(u 5 8 0x50d7c83173052825395f61b24294a192986bf0589f64a53c8c5491648e4a47d86ab)
(br 78
(u 6 10 0x79acc05712064f63f6123e47ec27f125808b95091f23f613f847d568b2768fb0c40943252dda4559162c23fc151948d4e47d860ab8f96e835720227657892984715e8dc5796e8345)
(u 7 11 0x21a9ca2c29ea0dbd162064a61156504c35708b1e6ba2ae9e2855940480d3ca725e918ab5fc96d26d2d2869fc464c92ac6e2fcab3247f123a08b92064a5b3088110222d56372820fab19296cf232445d7429d928cd3c2c6332536d14869561198692555dec298de539876936864c34fea9)))
(u 6 7 0x2c5071905d2f49da2b24405864a49fd164abf23e2e69e253693f89fc95175184ec64c99992524abf2561634f92b24998b1a7c668aaf))))
(br 123
(br 84
(br 174
(u 7 11 0x91a75370daab141558ab91c1d0b15a5fc4c2658e2034f56667190d32023daa85eafc11f3331e16d33c869c1c63c2d4218f4b10117aa1c0acb338cc9431ca35594211952aacbf2862626f7d1573548c639462ae6f1a76b2333523f239989c9ab3e031d0caa08772bd1f5f879495a6505920af32e5f4b28298cce330d)
(u 7 11 0x2626d2b4998c35f8aaa15a629f3110f338cc7411d446671914699d05562657e08599c7453cada70d0da34c88b269a585014e814b7d3c8ab50a74bd9286520e899e491a6ea18e82fb33379e4ab8da6550461a6ea0afc5a63a92a56d323e4cd4195b261b39))
(br 78
(u 7 11 0x1312825e840d055eab11d4ed0a1c57a2347981b4c40d322bd02bf0a5cae1ac90af3090307a6198814e92e04f6af408af24a9ac0e03190c9b090d448c34cc5fa66624149990561cc486d045e8691dc5faf6c22fe62993891f23f254342957b0580881afc42a3e81a9c414c93dabc9895e4ce3eab40834cd5050695e8811bd5725105565235e91355c754339)
(u 6 8 0x48cc914229e9ecdc89a032355b1c445415583eaae4664a8c1429f23a995390d58837c1d0b44440c3556d3)))
(br 129
(u 7 11 0x91b1c4052a51457b1d62d3051d86464960a48d0509949afd8e2c29baae22f53bd9fc2657ec76987f4cc53a8c4f6325f83da651982b1c2067a82b4ea2464bf19224abf8cabc4f4f23252a5fb4e8a9d14630d7e12a5fa745faf64a2fc41eb6d38e8bf296698a7a651730d7f1da8861afc5894b6992b4649dc057f1d0bd2049d64880a54b1698b0cacada16d32b6bd5fc968aa9)
(u 7 10 0x2172547431e2e85cf44667a28c81146998e87118e51a660a14725474858c78bcf416eae5188163c1672217312768e9c42555e8112a51c068a9d2168887da7ca8d64808b088701ae919a8d2d2f8e8b128c998af63933978c7589475d1622c498963815e91942e7688d164aa9))))

set_option maxHeartbeats 0 in
private theorem b147 : ClosedState 218 (0x12000008400000000000000000000000, 0x2000000000000000000000045fff545000000000000000000000000) :=
(br 138
(br 140
(br 151
(u 6 12 0x53c4ed641ee852451220d2644d3a1069314a9d9284e9ae666f133449235888524a89a45267d12d544da4e8b942a9c50835ae4a8a250a1ac5d4e841a3c49912359bd228b)
(u 7 11 0x50d2301ae766f13b37dbd1e10a83159a59459ddfc566776f4f9571059ddfc9ddbd5e151909ac3f94f052c6bf270a5c164e998ae8aa56ac50591d3c809695095158853ae4a8a428915e47ac50a11ed306d4cd1ecb0de9310a0de8f24ce2835482e682512967dc04b12840deb947a261bd4a714e9411f4c30de8b25a23d3afb15e116af268f73247106a9dc2c952347))
(br 146
(br 80
(u 5 8 0x4fc49d3f898832765e5d12e2e53a36ac442e5a9184ecf54f69bdc4b95642d26bf)
(u 6 9 0x9d0a53084114e4f1a66b4286993c699ac69afd3ab910a5543a90b69288429f65a42436ae47d46ac497877b08b1a795a0d68f2ac1f51e38a0d7ea924ea787d9e8b11fd5a4fc55aa41c4f74342d7e91))
(br 128
(u 6 9 0x2fc8932415544d6458d3ce34325a4be2648c3599655cbe9ea91179193f9993f8e8bac8e9ed320a5f5613b8b144d1211e491742760a64a167b27)
(u 7 10 0x2c4bf2674f2b42c50a549234cd73551625f8b150d2453830ac54249c6594e3111b4f44cf41fe826491a217550fe8582a9764f3d5092113fa893fa1c8c8487160e832f112b0a7b275c92f49d995bc0e351429535552449cda54d855b1315953d62858a3ac6660c248afc236be236a269ac646324a0abea9071a089358b4c998c9a0c2e5f0d))))
(br 123
(br 146
(u 7 10 0x509bc55c8c96a131108b5087b5fd0c4e93352e5a90c6429676848934651a0e630a2c9350911558ab20631f3b2734730a4d7f0b16257542284da2b35d515093c9394287b2acc313e55c1450d1c6b488a12e448891485728f4eb4c13e47b4e1611ed3358284de9323d961f449d74c31ad56a9)
(u 6 9 0xab80aa450a02d346450a924467a152b6c44698ab54c76022a432d14a78b1aa8afcce8a8526e97855d3e66a58ccb44ce5a13354b4e3a4cc52cb499d16330d1a690a4626f450cb9bc863305))
(br 144
(br 146
(u 7 10 0x52ccb17e8c9348bcdc1e6324ee4e44489a4f4758cf42a6128c92734c1e485acc656241c2ec653b331076983e8bb5d8c8d313e9c9c53a2c62beb31942897a4c3e9313292652df43eb2465d1d53012ca9983dafa64d4caf9921ad274b8b98f5fd6f14a64d7e4e6052d286a5e3c5e71ea53265e20aad464bf29656945276325f9368f0b)
(br 130
(u 5 5 0x14f192324bd4798c2c7d8ae9953a26f5d3ed0b01)
(u 6 9 0x29d3302664755295523ed0b011178c9191178ca9e7a17f8cd9453a948c88558d566620f3d28f312aaa284493a7152c661655454a944b9567da3a98a16032d)))
(br 132
(u 7 11 0xfb1fc82a343ca5f330ab2b2fb9281a723929ec92bee8e1a74503eebf11468c89f4368228eb893ca85a7254167ab128a0b949cbc44e7a98c9e0a5253d088d7e7a5fcdc9ba0a196fa64cbc1f4a19e85d0ea589cd5a1fc175627b272935fd1e4b0b)
(br 129
(br 150
(u 6 9 0xf2412867aa71458c94f41e4a11f4f2bca2c668e1fc3710a6310a8f24e2b3258c9e67ab113d93a2e26f4b17f9bcf63249c5fd5f9e97f3792c2c2ea8527b255897f01)
(u 5 7 0x91a329d24685885aa29d8cc142c44dd7f0b4f68a17f0b0d35890b5fc067325))
(br 150
(u 6 9 0x1ac2846b97a0a2724ba44a95fc2c123255f893a469182c0420c418ded62867e1547507d4f995524348902e92645929f52213e83093419c44f5379f8c613241aaa244f93d499f50ab1)
(u 4 6 0x8ca7ab14045890b0fab1a2a73251394893b05)))))))

set_option maxHeartbeats 0 in
private theorem b148 : ClosedState 218 (0x12000000400000000000000000000000, 0x2000000000000000000000045fff54d000000000000000000000000) :=
(br 105
(br 138
(br 92
(br 144
(u 5 6 0xbec944b95f610a1459114952e6d125a094251c496c32f8caa49e8e24669ab088f40e4a9d)
(u 6 10 0xa911e9d29e97a144b91e12547a74975f897588bf116f72c6d26d24a153411ee5fd44e21ef258889d0be57a156345222978c0c052a27e5f2bd6333))
(br 134
(u 5 7 0x124e224c13cd72358d141272b48d627f13d4fc64cbe828083ea4c4bc8d6333)
(u 7 10 0x2c53d4640f27d58c944f8da17e6d0932a9213a9e54224c89548a907d9c63289a2a3c2ba3a494da49423c4d9b64f01b4925406664968a3ed19113010d252c96c29d1965252a5ccc35085869f498c8b58da90c9d1703ed9c9f93a2f338083eac41aede186a136da4ac959b0c84978c31ae9e0fab1b092fb7ccc2c4fa5746b38d164aab)))
(br 78
(br 146
(u 7 10 0x5a5271627bccc42c508fe48bded22bef799ce4998718585c92a52ce30b818710ba4c8a6b11811e8e681a45ef452de217533f8809a4a5b480ded651e7eb1a28a2a62b1286664040ea8f5fa841767e41d1e9508f296167ba667148cb409b8109393a3c6496f3f8084dc1e6624ca514a47d65ee29493c0c4d8593712a508a538a6e8f21)
(br 134
(u 5 6 0x2672b08b95d1415271c48b1406ea216c345e732d)
(u 6 9 0x1333dd0114a5088bcfc8f4a8954cc485124ac2e6223c1c51f4506538a963208f4feea9580cb428a3ee430b9889906590c2c51572f78c895162b99e9212ae4895d90c9e0305)))
(br 88
(br 134
(u 6 9 0x14518692ce4514ca0ff590ff310a66187f3ed150a0fa4a8751bdac3e98c888732ecfd232d0939588b97418c7942a4e7a27cb5a4c428d64bc8e6709)
(br 92
(u 5 6 0x9913f46a332504cc15232110a15e990c6858281bdac235055798e4b09)
(u 7 11 0x4250b12b3d10a828914acc51913e6192e1223c9f4959e896c5e8e4454724e17252027b8889d4852565a27f2d5a4116ba0e24536c84114853e92b45928a92032142427d0a22f6523345b59459f880aa488a16ab2d25a8492d0f3099984fa14a9a284b9b43eaa4499e6432532cdc5795b3dc92cce46119a2aab2d15e214752be139ed3f2588884cac5f07d38abd26ab)))
(br 128
(br 144
(u 5 7 0x8ed55051432520a2ac5088f8cae48ccde4a910931d6aa5565a17e1151e6b0ca931d64aa9)
(u 6 10 0xf792a444cd561f5314493210518d3f4fc34829059faac2e90a156f79287f1ad2a82a3d232d1259684cea31d26609236d54ea4cc6d2450b2d12d48823d735d99c95eea9))
(br 123
(u 7 9 0x2869223e7aab1218eae4a490b4267a242b9828b92863b2b0a0c860a2a4a294a9113788a165b1912d42a124641bd564cd3e52cad2228288ccc52a45530d09bcb438d1521489452a44365a2461227eab2e64261bc8a1038c365a911561b5729bc86ca242b916d484da3ca84a28a15151e5a54f558ab5ca467b25)
(u 7 11 0x5c91327145448898c848a4d73212628c8391d48949c488723a87132d13454793d4bcbf9b89512a7520a32a25572d20a979520eb6922e4f977529fd230d109484c22fc84a424d0b95f986ca2230948455972919e89087286a6f650912851f3d3f884cbc96afc4895321051d1f532e643650919691184891284b990cf4eb25))))))
(br 123
(br 84
(br 146
(br 85
(u 5 6 0x13f11a47da41c6d291035df6824467f21216afa465355953e5a53e3333)
(u 6 9 0x4dd231374d83e95b3707f32c365a1949d2433722ab98ca5c0d3210d291d853a485235c83f8cb26cdb691961fc734d8352ba6545ccc4ad162ba6527537219ba844892e24438a1a9b9fc39a3d36bf))
(br 138
(u 5 7 0x24236c641356180a748c8bea4602ab17e2ae4629f2f50632b911f4acfe25b512be57d05230d)
(u 6 8 0x2b4852949ba7e48e66202ab266b9a8888abf3790d544dc7550855d54a58c88511654d564766f5513a29f3355a96032d12d3f92d07f96d54ea1111b922ab429194e41fcb54b0d)))
(br 78
(br 146
(u 7 10 0x8d0a5828935f9c4254b89c42da288cd163a2f29584ac45f848526bf38858d151ab90909431cedea29c57e0c2939c5561bc9346a44a3926126730914996c8b3889346849cdcfe48c84a4c6797e4251e5d30230337269192073712f6f479bd36a1)
(u 7 12 0x3891585d8422b091844da82910fe4dc85125c88aa0b392164d975433d0136bb218288eada9b23f4323e8ec9e5a22c9b09bb7ac34309bb79052aec3278ac04648589235f4d85be82969419ccad1585c345749a0e3659685cd7caf089d7e822e69e8b127afb0c578daa78a921132b113291242416c226f05a09c68b19))
(br 85
(u 6 8 0x1227d20a892124d91a2aa3c1f4558c85cd461646936850449e65a4cd25908414c25b1b62a4957315492c152271)
(u 7 10 0x4ad3d0bf58c94908f22250b190c9369153c88ba9844cf45fc940f6913e9232fce319a2a3c648c98488cc548c933516172d3c8494649cc150a1ec8b0bf4151b5120a9b192828b8c965b0b0e2a4c65230d12e24f3b02dc164e246332b1924ad7e1cc7182c2d2645442a5c4692737c14828718ab2516b9))))
(br 129
(br 84
(br 95
(u 5 7 0xe64496c258b69710196a2a1cca9a7480a2a8f92a6c9684ee430126f0b9288f51492ae62a83)
(u 6 9 0x23292c5418725509374548fa6f254b92d08fcde5a97324d62628ccb51513b253cc844051225e460ca9722a2bc8fa2a0e32b1))
(u 7 10 0xa3a248292b3112e4a91538c94226425550a29cf319096c643ac9616465621b4416428a9e6c222444cc45fc944488338c668a8f17e2c882c942fd3319388a527b152629ec1512216bf09198a4b054aa745f847a7509193219284196319324bf8a88a919a2a444ae8e8fc860ab9))
(u 7 11 0x14d174449721761b4500e67a892b65a2c61a8513386849d633d4cc516630b96a5444d721565ccac23572fba492b09b9fa4efb9e858971505235f13f91d461b1528e1752d152fb67a2a174794b4fb9391115a4b89555cb426ebf231925b91a54bee660ad85cc451e172111a4a9473eac6972512b42e8e97844ea28d2dc2e626242b995c2eae13747172cf27b159f890d8444a7444aac42e4227a0f48ae64f05))))

set_option maxHeartbeats 0 in
private theorem b149 : ClosedState 218 (0x12000000000000000000000000000000, 0x2000000000000000000000045fff545400000000000000000000000) :=
(br 138
(br 99
(br 86
(u 6 11 0x4f4aac4c4ed13a38a7978815464e2e69f1914e3f8a14ec94aaa7a49d2f898c33ec5450a8b8c827a142aa764b8b0854594e212a909e850aa9d92850c96260af8ca7b271659dc95f76f1630d)
(br 78
(br 146
(u 5 7 0x9da0665169505219d830d0521b2ae41d5a646a121fd222fc2ed3caaa1)
(u 6 9 0x14d2764254214d50a36273d10b489630d2ea0434d174853f8a7a5a9ea154d6984d19553010ca21b3b5c8a08d69a4f447a27412274d2e852c051310b5753d30ae50b19))
(u 6 9 0x718c8aeadb191628c8af5fc951a1c4aa89b0114f2fce3259682ea845e4ba890f64451a22445a84ba611428c83fc46026d08d135724153950912859e857984a90af308dab12461aa5)))
(br 105
(u 6 9 0x2568088bc0454ac61a9506d5588d13d95a326d5c83fa4caf86a945281a543250aa49d3334c06de4649d92581c068a4b444abe1a4350315e0da8f9dd348c8a380a149088b1de7681c95729d)
(br 123
(u 6 9 0xa50da86ab44352a30d4a2e50d56a8c5061aa90509728d1fe7a244b125e9cd061a08ba6a3452aa6021dcc3152a71562157256a2e329d)
(u 5 6 0x1425ca744096f5c88186ab450a328089da29011032513b450a323f8b56ae55f03))))
(br 134
(br 123
(u 6 10 0x10b038a9495968a52567291055962d34ac2404995a32932564ce32afa2857cac9ac7e72141859a72b15b1996a74262755693113330ce32d07d58ce54a1972b07d58ce4b68b2cc5018893195cb52aa9)
(u 5 6 0xa74cc1fd2b0b2164052aa912a254ba9ca4a9d07557848ac458ccd2a045928a93aabd3b09))
(br 130
(br 99
(u 6 9 0x27b392bb212021230b92cb424b0b2164242c6d84ab48c907929011ef190ba92c2caa5442b6632127a80c9c3ee431921684a07253f87d0f790ae42467d96c05a69d)
(u 7 10 0x11f1de4a9d042e4a775097213acf2f6aba430b56c245590956836a4e952421fe12ad51931485191314064e8c954808c30bf4a96156c26628c9fd3af717210190d349ca133d09fcad62478911b5572d4a82568b3148c80c84a2a431910b4064220e9596c953ad3))
(u 6 8 0x752745c8814e8750a799cdc1e6429d54c0c42e5a09d93a32b11533c8b15950a4ec2e4229cb126e8187396c2e12c7))))

set_option maxHeartbeats 0 in
private theorem b150 : ClosedState 218 (0x402000018000000000000000000000000, 0x2000000000000000000000055fff540000000000000000000000000) :=
(br 133
(br 151
(br 132
(u 5 8 0x4563292a63472634517a56d44c089cded579589d256bb3d)
(u 6 9 0x850bd4ac8dc3582a72029591b86a92b527a48427587075091b0c17bca45249a5392b2186890a2b6d8cd741312968f631664b565838b0a0e39add2e4325))
(br 87
(u 6 9 0x29cde1bedf2b15795a77070959eeee2fc6f5992b2131960884cac84c662a4950998d1cb493d8a98f13969a426f838a9e3c95d7e6327)
(br 95
(u 5 7 0x15d4250710346eba40e4a4e613370a5489254252e42566214969bc429dd564945ec252747)
(u 7 10 0x59ce47d92537c9d370a1529261272b4b96747121a394b49e6249ca4d1e2a26f7726e9392b49e0e6f04b4f777529498ad1ede8f0751a69d4b87514a9d4593b2854e27429d82a549890cac42656426424864b470a57ba073712590a024ad2198c9cfe2124c6425be2b474dc5292b8a921838a98c53917a7398c9d1f5f))))
(br 140
(br 138
(u 6 10 0x2454e9e8fb4f4508e35d36a9429d65348489c4f60e2a797af410aa1aa861d34853049a1734d214c13290109242ae5a6142a7404fe9d14e5f84aeee692ca7b10ac3ac8692560daa79d9ecb14bedead)
(u 7 10 0xa53ead484ab492925698fe9d0bf1499c9f6368481f56a60c6c2f6a70953cf4058abd6aa7276362d47f9a63fa7607292ba574aead4aeb063616a7d12342982bd0fe9d90c04212b1cbc25f5dbdc8d5616aaec8c0fab52da52b06bb2fa5840ef2b530c23d6a27a7f4ed74ae89ca94c1bb9374e69b4f8d8bcad42628ba2a734f17a4ec245a9292c54a29cb94ed7656f7))
(br 105
(u 7 11 0x4449883d9f44bab64a0fb3946c4a9253ecb5099eac41dd034a94e498304da83a548190d90ae449d5e81ab53b29246958ad9892f2ca5889397cae1af708508241a0ec19889d5c89e959aaa932b2b296cc55b151325a8ab14b2994fad9ee460b57fcf49484196d3e362d4bd246a7a764f01)
(u 7 11 0x3ec9422d3aa107b918652fca9cf637011217d8b19292398ab42373d404f7a984795aa7618c324d154044a95aa99862d55d53d0997bdce215af74550103dd1d3d539ee80d4c95b0cff351219593f92a62163099e92d1f4a71094aa4c989074c4fe9d9484ad42243595bd5b5504acacff3d17db29864ae5a42527318a853e475d27b3f25e618fb9f83d9834f0c13fcf6bb1503fd76967dc860327))))

set_option maxHeartbeats 0 in
private theorem b151 : ClosedState 218 (0x402000010000000000000000000000000, 0x2000000000000000000000055fff548000000000000000000000000) :=
(br 129
(br 90
(br 140
(br 62
(u 5 8 0x48488aeeb312947cf61eeca58c8c47ed652d3425cf659848d2516cf)
(u 6 10 0x2e44deba711155350245452d351659838906af0e236902a30ad94acc4593a48a9c776f18a5c8572e4e2434bd1287b99e711dd645148ae355a45426a257aae96b2969b43))
(u 7 12 0x12925217c8b399022055b492924eaba484adb6ae4206e212d38c26c22c32d88b145c8aed858a3055a2c2b91025cd26431f0f653ca7a4e2faa4cacad9fd959e2b63e4861613f959375d27484ab6532518a54cb1a3853e6b2d7b8c52374712b4969f0b9c8a6abf1f34c51d62b71595768f0b908515bc4884dcfda7971474fe564493f4ddb43d844cfd873542e530d))
(br 96
(u 7 11 0xc347c30e12426c28fab420c6d4e86195553a751226425ac34253a6d4a82b2bc47c8fa174f5398642cb6ca6126d56cc40b132d74da5749942457642a75e86d186a5137af95e2c4db095697f2ae90b2d37146488571ec67c2cdaa74ec642953a42e9e4c485a95320b196a544aa7586262952b49caaeb4a944aa8c4aa4413695aec854f0d)
(br 87
(br 78
(u 6 9 0x7f24a9121292c8432d324649aa4331848a30f6914864a77212485961467b11fa6a635342d4e2c48fd4c90a630b92a044661223249e6309658418eccb21a8ca12a79ed4e6d)
(u 7 10 0x29ebb19494cb1b242195230d06d0daa78a86d848bd9f48d9b49cc3522c5042e630d3c853cdaa78aa420d3531211b6eea99ec9594798c2e12ad1198d8b91728d95eca262484d22ba2c9ba988cd744365a8a9234f1722e6628cc248fc94f64950911540845b3d231924b210a74268e1fca29b491a7cc616bd))
(br 105
(br 78
(u 5 7 0x11f4352512986a4b390c386a4b212424549a9488b52c6430e7e30c90c963e10ec329e9f31)
(u 6 11 0x4dac4a711f5381f5fe3fa4412b96a5d86539b5629516ebd086b0cb9458975e8c336a9498a42116c38a92529f2b4c612ad))
(br 78
(u 6 9 0x11929f3126229f31858a113529242a58c95410b95a86aa4a5214d61a0859b55b0924ec39885f2852926e53a96327f119848a1232919c8a306da7a9e62c5)
(u 5 7 0x9930c4358693a544555d36a1a262ff1230d96b141b54e61858cae12ad))))))
(br 105
(br 94
(u 7 11 0x1ed2f29e8915d90a749c8919681b6a73184b144252e22c3da428cad50955bdc8d8992d448c967224d2d988a9cc6120af3f84d49d943e95b511269d226430b182113275a885274254aa3ead65a2644ebec85aa7250fab590c04485725a545a79311b43d8a7cc6174528a7fc85f64c4a2cae124f5194056b15)
(br 134
(u 7 11 0x2744ece453b0447d3faea96b510157a3e4ac6c5795a4953a27452a445295ac145853e5692cc501202b5097988691de729120214ea524652c14acb497a7ed2ada16b3f80822e5f5d7b9071f62ce4f4ad2a0be9345cbe1651452cec610c14a895c3895ae87713a9592a5e3f21)
(u 7 13 0x5151b454a284ec7e5a5162b3107d9e848a3ca7aae5a22b5f41cc54ece45889ed95264f5962628f96c244fcfa4b46d1f54a4645ab0ab915d8fc044fe028fc953a13184bdd0b1f71547d5a1975552457d72a4cac13f3bb0cfb2d693072121269d15b157dcc44e849d1f5f2c32f85c943684e9de764987fd765b0102b62a4be1d86275a51560f3694fd3b279285d264c11564cd245593b2513ab9aec7d2b21)))
(br 123
(br 134
(br 133
(u 5 8 0x1212444c6329688b9c856e8a296775d90a746185119c2fa4d4ec109757642b5)
(u 6 11 0x30d2ac112eb5060ad6a753c3eb02a5ad6a6619fc608975a9c48895e32f2b4e84593948a8c9d9696ac50af489310ea459fd2117ab38cb45ce53a30cb38bea7608908c35d242a2a5ca2d2d6b19))
(br 94
(br 90
(u 5 6 0x4f4544fe4be6a4bc449ee4f01121545122ccab3e945127a9d44e319)
(u 6 8 0x11f17284a432b121368894288ad3d0948c6490c04404aac64aa4f44494319404fe42455d4248ce58a9d031c656619719848a9a566d03dc66a6466567f119aec854ec1))
(br 89
(u 6 8 0x2648dabc36836a2e4e1b4539873d60a54a7865a06124254646465cacc360ab42da7d5c8b9a48409fe7a20f5d0ab44cb43fcf6022da9e9b49e897ae9f494ab632b5)
(br 144
(u 6 8 0x153236c31862d6867f29a5553a534c632c98cacff2725698c2c8094d8c8a1c7c4ee55862745688f4ec64568969547f4ecae122e45ccad010529547f4ec66ba8b)
(u 5 7 0x4d48ac2c4569f3106d5388b18aa74e947392163f98a32d6a32d8249d4709)))))
(br 96
(br 141
(br 134
(u 4 6 0x734e4a2e253528a2bb3b9089dd3e730b28b19)
(u 6 9 0x11913b0108fc2e020da56d542dcdb3d95a548089acf52a216b54255ab3090a86aa12a33c7f50c267a54c1fd4ec29441fd4e5444a29c776f09ed4cae1452e882a73dd66324b53f48602bd))
(br 132
(u 5 7 0xad0b142d5ab313f13d4ec9d420af4d9268156af455d4626329263159f89ba533113795cf64e95)
(u 6 9 0x4a43ed5a5553a1293fdf6ad262576aa9d45c845685aab65222dfeb31019392f27b0b12a569cc4aa768a4fdfebd)))
(br 87
(u 6 9 0x2b4464fa5c8570fe67c6c42e4e42a2a8156acc678cf19f253e849c2ccf0f222cdaa756848c540f7273196ecf15795a430b5c89d03dc953a1ed7210b2787a7b47a458abd)
(u 5 8 0x4444564e3167f2d95a5493a2296acc678cf8c92abd))))))

set_option maxHeartbeats 0 in
private theorem b152 : ClosedState 218 (0x40002000010000000000000000000000000, 0x2000000000000000000000455fff540000000000000000000000000) :=
(br 99
(br 78
(br 63
(u 4 6 0x9f86947d0415d0649ac4c312a3ed127b)
(u 6 8 0x155aec6cfb13552d2c20e367d91625f71505353dc9c1ad261437312b2d5594d4948f3048541aa48bab2a69272632d40e8240d862bc57cfd6229ac0934a79fe57d548f0b157cfcf6d3))
(u 7 10 0x1c457509368b160b4c5faa42c50a516222be7a2be1a12b0996ad430d520a4da29f491862e8da631862e8b11a4da7f9e94f1173f29b490c326cd65a0c2713043eceea797ea986a94a68859a895174989c485a38af14e830a7a6aac2adf653917653491b12b2714a2d52b651198da47773d8a73dc9fc4c54afc5aa568246498869ac84f529c455aa65ebd))
(br 134
(br 96
(br 70
(br 152
(u 4 4 0x28efb26b4b28aaba675f)
(u 6 10 0xa6a54a28fb4ecafcbc2557f33a682a43b9164152994124aa38a566b7925a2271f4b52352e6a22652cd457d7e5e22e9515e0ed4a7712e8b99dc43496a2a54a3891226b452952b49))
(br 74
(u 5 8 0x61cec8b16261931c4adc4588b40d6e1899eccd034dd7c425315893b61b4c9798735)
(u 6 9 0x39b0298a24b50ba2da5d3b97a05b9a516549969a4be6a9d1160ca8baf8a48c3bcd3422ccb65548691c4459966aa5)))
(u 7 10 0x4941525b8d53a4be4a2d4e2af0e24fd4f9289b2431f1413089b45cfca68989b6eb4f5489fe245069f255ac0c548ba22444e24e2315350ee4257ea7aa69af7096cccb78a3b3cedfe52d338b85892499d345893b3dc969e624a7c94b9a9f4d8f89d1e4929845189d57bec256ca21e828b2d67ed3))
(br 94
(br 141
(u 5 7 0x564d3189468b5b2b047bc0c254bf468bfa0a5f170956987f6084dc256b3f)
(u 6 10 0xcb2429b0f7257127b07bd36128d0f7ac94d84d044b9ee22d174fe132f2627ba121a45aa94d310a8b8b59fc26deab0f7578952cb2169ae422c9fa5d8225f3f485ee242b29a47ba35a6ff))
(br 78
(u 7 11 0x2ce4cd176f12f60d144b66655d337fa362e2a6b068b3f13fa29ee47da61317fa8ad33dd521426589b4663ec34bd172111f32d821fcaf116cb2431f69c5cbe9474ec619952591a22d474d1894691f61cd48497341b7931565412637d4b4469474d8d93533b5d2832514a504f29fd368b03)
(u 7 9 0x1634d3686d46b4c22e362e5a61626d17229a6d8da355f031032e95d534daa929a5c8a7152c37b90319590a2eff60a9405a854468a215720ba4092b172221fc9b268bab39e87fc24a59683fd1b9fa6ab304452b4560a13172365cc0d1ab5)))))

set_option maxHeartbeats 0 in
private theorem b153 : ClosedState 218 (0x2000010000000000000000000000000, 0x2000000000000000000040455fff540000000000000000000000000) :=
(br 134
(br 132
(br 90
(u 6 9 0x52d4f1a73d09797a6cabb0234e965484aa6d2ebd13625e7acb25ac084fa593526d2eaf23691865b0923a794f4fd3703)
(u 7 11 0x1740ea9754c940f4ca3a9132acd426ca9328a6db4a68ea32d7e8a022a6d2e3dabe4a4fc106e33115f234941532f57d34c19aa744bce6548699cca9ab81ecff2d8b73bb0491b4e5a274a6aca9ab057a2fc91d3c52e6b3f81a547b9252961ee9f2369896894a34936106d46952710f667c955ec5))
(br 129
(u 7 10 0x2958aaf31c6994a36c8431cd3a59ee42cb0879a6c7c1e5a725a289b2dcd390a746292a2fd4f7b8a79dcbfa58caa54a512a17f4d52ccd25908973142fd662fd2e2fd9e952ae1c861d351132a968aa926a0b73b9367d14fb2a6b314a8551b499c8453e972d52b04266b2a2891d1c90ab31f1215e996c22bca328a6515e1ed4e53a78d30bd45adc4a96290c2c52cf796cd512514b1166a2925b4d648fc8536b5)
(br 123
(u 7 10 0xc12d45acb49d94b25e665741877328a894aa5e3ed325a47c185132d5a94560cd447c249332d4e96ac513a4a8a52d6d25b49fc7cbdc6eba32ac313b4ad7457ec25fcce4233c22d4a29d3c46cab3aa76bf09232c36aacea2951625ccf266a59d9de5aa9)
(u 7 10 0x48c91cfc52e4b2f06ba5875495567dd7c0a55797b4b14aa2a632da3c2c25d890e92daa8af2fc5165b2f858950e607d45a9488a55537b28a596962d445a965b0b60c6c578975492328b3f5a95d515824cd1b48c3fd52b10c144923a7d2c4a8919827d5acf65a0ea305595368a1369792a744ec4bccdfe136978f8fb9fa545f54b60ad642d3))))
(br 98
(u 7 12 0x146a287f2be120fa5eb3ca55484aa344aa756b031460da2957a026a7eab36c7ebaa97b95128aa90519b6bab581898a2c428fa2fcf74693b030cf1b4fa4eaa4698ab2e55ebd84cd4698cf295ee34c1b556f79f8bf0ab22d5222d534fd3af703686999aadeed35e8b546c5495e732fc26d4e3da8c12ab50933699ea9398792fc1b55ea34ed2c4468a2bca38d891cd4548f34d4ebde072d)
(br 94
(br 150
(br 99
(u 6 10 0x9929452d449e9d5250ba209c4a11212787f232a72e8a9215ee1525aa5cd67d075608a5428a55aa241c66a938ab2d5a64bcbf23e1695)
(u 7 10 0x4d4bf1f45f8bf54c0c255fe4ea060fb550fa1f6aa85136554fa9529636c1085274ab2567a2649accc4ac245493b2590b4c26685558ab10b1b578d312a7f2353a0da3514238db555121559f552f70f75b4aa08f2ad121c65e53cf6f7528cad4c2a642d308b4788b55bdd033e92f11ef7097a9c4c7f89fa5d5651c1fe7ea9a5d1e7d020d967a8393f4da5612b5))
(br 146
(u 7 10 0x429912e87b5a83e94ab51073e97285b2c8425c11e7d83ad45548f8588fd54b8cfc9da3ea69d90b4c2a57e18c5a883a635342d3b5516a26d3aa590c0c153211215fabcae897a5d524eb1c2b25d90885cf52f3592ab5c78c72a48509f976424bc97cfcd627e5914b3f9452ab5b289f98e54afe0709)
(br 144
(u 7 10 0x48d0707d54885cccfb4e87b9b493612121a657dee9d20e34aa6a63dcc797d349b98e0caa920e9fad6a60771993f2bc265e0db5d09d328aa0a2655ac24f61a68f262a985a644a95e5560607d5496b537b8fb24cab1ec8b63a1426cca4bc1be6684d4d3a2274b42d8ec1)
(u 6 10 0x2624daa57f030610ae1f4f6190ae34a9a36aa4c1ae88faa42ae3eb5a8bdc5bd374a97e33cc117e4cdef07312a9a5f4d8c82ae9f0726e83a6295938c725f37918af12e4a9824289d4cad44cb1e2709))))
(br 150
(br 129
(u 6 9 0x236570da7312a9d1521d4da16e7f4aac446e9e44a0e33c33e8ea7a8c67a9e878cd2ca58a2926365842ea548b4e8af5f47563bdc584c1266524dce62bd8e0ff5f2bc45c7d3b21)
(u 7 11 0x212318979f96c7b89b84a142752e1cc976595e0466ca5d2c8fb0942a2c4c90a4ce4241e7e41da632c8510755cd483cfdeea909faacff8494b46c8ca7eff13538952ab7bacc26838a3c4e8969ea4e7d03f9067a1ee0e9512e93a24b627b4b1327349d5e12a5d0b4a5171294ccd964a459f50ac7))
(u 6 7 0x11124683b4c638b365c2458907908794844a93619ae8b6abb672da61569aed2d1a464a0c1c4d095ae8c53b03)))))

set_option maxHeartbeats 0 in
private theorem b154 : ClosedState 218 (0x202000000000000000000000000000000, 0x2000000000000000000000055fff550000000000000000000000000) :=
(br 95
(br 77
(u 6 8 0x9f2f6132316315083b0e5226aa95e85d589b428c67096379fd52a50a5265062650a3c839a7c9a9b51ac1)
(br 133
(u 5 6 0x13e6d3046991ec30af3694a24582930da6794a2751d26f0d4b58283)
(u 7 11 0x1bc41a7c8496b3f4dd171521a67f28d3220d6a1a72508141ad451b0cb73b1171ef2d998a2d549acb67e25b1145e6e29e8f22f2926b37918a514627cc352a4434cc749ac451858c951e20d3ea925213b334666a1c49fa469d8ea66960995496a8324c5a9864ca8e766b15b0b5ad96d3e23e532b71712358c2411ac14f8c158ad4529829941888984b513a9ba65460a69f23c2a45bad8a91da8d871b)))
(br 90
(u 7 11 0x4649511a21a4d4ca8c48e1a3de5b112b21d48d26e4ea65461029f038a6e4d9692d8693a997bcd413323256b213279132a3a58cf0713a91a4fd029f0e24ea65ef1d0bea3433cfa564db5d92891d644dca61a2361c96f472372316ea5ca419e36d16eb11968d348c4f99f0b2c2a7881839c4b084367e9f2468fa7a324d96e3ab1)
(br 105
(br 88
(u 6 9 0x58d4d19d3613d4f1f14e1ec849b5367f0518aa0e494a6c5449a972d36848e4a8494c7d3dabc16c518a89fa14913d90d4b5824545094d8cc948894b49cb4da9f)
(u 5 9 0x2521828d4747741e9626483936bdaca544f93223c9b2324da7d7af7))
(br 80
(u 6 9 0x84d3d072226393f8dc54519ef3518e4ed3f8dc748e860c7463cd5ee454c75885b2754d51c64232f79acdc22252b2d8e264b15187918eb123a9aa8e964748ea12a398735146638bd54c45ef2d)
(br 140
(u 6 9 0x29ab10f25350b58d2c0d74b51962c129a4dd46244994e982f714a1529f264475525353aa57b85293e6796c52cdc9d519092a460c744969b150a57b93ba5cb56283)
(u 5 6 0x28c4b51542562af10d3b895b38af1469fa59eec1))))))

set_option maxHeartbeats 0 in
private theorem b155 : ClosedState 218 (0x2000000000000000000000000000000, 0x2000000000000000000000255fff550000000000000000000000000) :=
(br 99
(br 138
(br 88
(u 7 10 0xa94151112224cdb5907da48b51f67e8b85fa547d96a9f16a8f2128ba4f1e5b03d8ea1a3685f494fa8721a2a57a292a15f65a71232549112e41b542538b850d3ca7994aec654e1a65597d253e8918a199d3c9cc5c4b469a49729ccfdf74d)
(u 7 10 0xfb284aba928ea04368a91531d2ec442c8c134834a7573052220da69829098e8a4a228154aac5269e14627d1d45995f64755607b48964a95f8979b41e8db2d47542a520a419a641457a0c27ca53dafd2205f8a487412a22fe4b2d25e10e83195488b29c2d897a2c66f713e426822328b97974b9a9e22e0e952fd42bd))
(br 132
(u 7 11 0x10754aac0bf50b04d255c748685517f4796931153230aedf4b19d6472da085fcb5474c66a0ab3dc8d0730483a46551431b8ea641a65f9428c9b6ba4c4c148e1a236990eac18e854bfc9329254a4e0ef7353c7dafebb2396ac4968bf3d85fc96624944653b3527e9acb60e1cc6123a2666b2725a5766b392a646bd)
(br 141
(br 150
(u 6 8 0x52c8891152ce452aa4989112c454a658208ba7ce4a952d4c2a5fe24f4f0fa53d32772fe461dc4cafd4b4918213331132c17f8a3e3cff17a588990eab160894ac4993dd3e475d)
(u 7 10 0x6d14a04b36ac4a5b2abc59672bd23248d6a575821226d1234d274528a548af673050bda88aec8d6a54827ca63bd3c4f8834cafd831d0b15791113f8895f733284c9392a6c2b9cfd2f3b84e5626d16a446727b13ec11397d956a5a78a5304122532d672b12a4305064e4853da657f0d))
(br 123
(br 150
(u 5 9 0x2f4a505fa7ca15e94a910fa5396ab10b13694aa90aec1ca55590748cf699)
(u 6 9 0x97c65230ab91865a973913383a475d8ccd50d1079c9074467e4ce1a2332313f07aec94295521254d67f075a89f265831d))
(br 150
(u 6 9 0x2f45a9f6b10853da644c8bd10b3da657e24cff48c4967f1158dd43053e3a97a48c935882763a859ec1a4294c63ac10a3ae95d9ac1d334b1824a458ce52242c60a0f2715d3dc8d3305)
(u 5 6 0x13141c839473506dae97a32c1ee72bd4ec148388ca7d831d))))))
(br 105
(br 94
(br 138
(u 5 8 0xb97b97e2a562b49b41fe6d215627f20e5c836aa57e126a90fa29a156333)
(u 6 10 0x93c148687bc1c7b9ed3a41c7b9058d9ed233907d265622fc994e9071164fdac6317e5793e8f07b9c9333f48cb4495620b7358384890b6b13548a3e47091354b46a3dd3527ea588f5f88f7bcb4daa9))
(br 134
(u 6 10 0x1150ee2226d54aac1295a9ee7e29e624264610a690d24256a8d608889b5529f0c18f95d283450b53d983398d93907348ca460aa65a3fc45dfec11365f94b2a55da7c8e121e49c9734d0773cd662ab1)
(u 7 11 0x27284a14b5051aacb53da640f71f9f9099893949e46911292754e22d460fc4cd75055ab04368a6ac62a1563ac4483a648a9822eb1136ac65a2d507132c18e8811324448fd4d3f5584ccb4515329d1ac1c4cc7fa8d32c106959c61bde223dd026d9aaa488a628d95d28c41d1b099a8c10b160c9c3fd3e2973583c263a0a31525da6c448ea2281149a5a34566ba1f48d2666da68a18eac62b17)))
(br 123
(br 134
(br 90
(u 5 7 0xb10cb215327b04cafd0a54b3c1ed7e4d89ba153ec1084d056315)
(u 6 8 0x14f26c28cf7411321b5532d0af489394e89960c145893a30c2153e3ba654613e3ba658217d3291d544f3370a59bcb4132a367d0552bf))
(u 7 11 0xb5096aad3a2156a9917e5195e06b4ccb48d2756a9111a3987b11a9b7f93ac12225749d1574d9287fac4a522a22c465a33c4dafcb514aab8e91548c61a841473b358bd98c67cfc9f4dafc8a8da2648167ad451829a7d9990e0e4b42525aa35286912f99986a5204daab9aaa49a92d1425f90955cfc9c9398491911a5097f39425224ccd53a0da9b19e8b0cf4d53f4dafc4951eb484326a6d26aa599aad52bd))
(br 132
(u 7 10 0xa125a33e3a474999aaa44754265c5c589352471d2362357e4dd252d429970d23a17f1d8b81321cd1b2d51ca465a8a4be931d8687f0995aa2c3a8a14c849a7d1aa39ab045492d4344ac74ea5753123a2549f9ac5c4d47da972960c351a2372323b172460ef8f2294724b232d97315646df74f38c356225423d7ea90479ed7e912729290b42ac57aaf)
(br 141
(u 6 8 0x474a694d8887d9dcaf2baa18ec5c7d8fb1f6a5a68fb2a24febb238e89cad428ece89bec4c8ee4f952bf8885e5332d0a7a965a2a2a6d3e2259cbd96b4f9dce60b0d)
(u 5 8 0xff08b46ae42d5460d30545a753f350fb519724ec5c7d8fb58a6b0d))))))

set_option maxHeartbeats 0 in
private theorem complete121 : ClosedState 218 (rootR121, rootB121) :=
(br 106
(br 132
(br 101
(br 128
b0
(br 88
b1
(br 104
b2
(br 72
b3
(br 64
b4
(br 56
b5
b6))))))
(br 122
(br 103
b7
(br 95
b8
(br 107
b9
(br 99
b10
b11))))
(br 107
(br 87
b12
(br 129
b13
(br 150
b14
(br 94
b15
b16))))
(br 95
(br 87
b17
(br 129
b18
(br 94
b19
(br 73
b20
(br 66
b21
b22)))))
(br 131
(br 105
b23
(br 93
b24
b25))
(br 125
b26
(br 104
b27
(br 128
b28
b29))))))))
(br 124
(br 99
(br 107
b30
(br 122
b31
b32))
(br 123
(br 107
b33
(br 95
b34
b35))
(br 107
b36
(br 103
b37
(br 95
(br 102
b38
b39)
(br 87
b40
b41))))))
(br 128
(br 126
(br 95
(br 100
b42
b43)
(br 99
b44
b45))
(br 138
(br 105
b46
(br 140
b47
(br 99
b48
b49)))
(br 144
(br 105
b50
(br 140
b51
(br 99
b52
b53)))
(br 129
(br 90
b54
b55)
(br 123
b56
(br 141
b57
b58))))))
(br 126
(br 104
(br 103
b59
(br 107
b60
b61))
(br 140
(br 139
b62
(br 99
b63
b64))
(br 144
b65
(br 148
b66
b67))))
(br 134
(br 144
(br 84
b68
(br 105
b69
b70))
(br 96
(br 156
b71
(br 148
b72
b73))
(br 104
b74
(br 140
b75
(br 100
b76
b77)))))
(br 122
(br 144
b78
b79)
(br 104
b80
b81)))))))
(br 102
(br 128
(br 100
(br 69
b82
b83)
(br 130
b84
(br 124
b85
(br 94
b86
(br 88
b87
(br 82
b88
b89))))))
(br 132
(br 88
(br 90
b90
(br 130
b91
b92))
(br 103
b93
(br 123
b94
(br 133
b95
(br 98
b96
b97)))))
(br 124
(br 125
b98
(br 104
b99
(br 160
b100
b101)))
(br 126
b102
(br 130
(br 104
b103
b104)
b105)))))
(br 126
(br 96
(br 78
(br 129
b106
(br 75
b107
b108))
(br 98
b109
(br 138
b110
(br 128
b111
(br 148
b112
(br 103
b113
(br 123
b114
b115)))))))
(br 100
(br 124
b116
(br 103
b117
(br 138
b118
(br 89
b119
(br 159
b120
(br 82
b121
b122))))))
(br 104
(br 103
b123
b124)
(br 98
(br 124
b125
b126)
b127))))
(br 122
(br 96
(br 141
b128
(br 129
b129
b130))
(br 105
b131
(br 99
b132
(br 129
b133
b134))))
(br 104
(br 132
(br 94
b135
b136)
(br 130
(br 96
b137
b138)
(br 134
(br 129
b139
b140)
b141)))
(br 124
(br 96
(br 134
b142
(br 98
b143
b144))
(br 98
(br 132
b145
b146)
(br 94
(br 99
b147
b148)
b149)))
(br 100
(br 130
(br 99
b150
b151)
(br 138
b152
b153))
(br 129
b154
b155))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.W315FirstRed.target121_of_closed OMA.W315FirstRed.complete121
