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

def min3Suffix (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => clashedLanes N g active s
  | r :: rs, g, active, s =>
    if clashedLanes N g active s then true else
    let nextActive := Nat.lor active (Nat.shiftLeft active (Nat.shiftLeft 512 g))
    let split := splitMin3 g (tiles g (low N)) s
    let next := adaptRound N (g+1) nextActive r split
    min3Suffix N rs (g+1) nextActive next

private theorem min3Suffix_false {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hn : ¬ Goal N c)
    (rs : List Nat) {g j active : Nat} {s : Nat × Nat} (hj : j<2^g)
    (ha : Bit active (512*j)) (hs : StateOk N g j c s)
    (check : min3Suffix N rs g active s = true) : False := by
  induction rs generalizing g j active s with
  | nil => exact clashedLanes_false hN hj hs ha check
  | cons r rs ih =>
    rw [min3Suffix] at check
    by_cases hc : clashedLanes N g active s = true
    · exact clashedLanes_false hN hj hs ha hc
    · simp only [hc] at check
      obtain ⟨j',hrel,hj',hnew⟩ :=
        splitMin3_sound hN hj hs hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
      apply ih hj' _ (adaptRound_sound hN hj' hn r _ hnew) check
      rw [tiles_shift_eq]
      exact active_step hrel ha

/-- Together with the original collector, certify a variable-length suffix
without encoding any positions for its deterministic branches. -/
def rejectMin3 (N g first : Nat) (rounds : List Nat) (height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height+1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let active := Nat.land (tiles g 1) (low (512*z.size))
    min3Suffix N rounds g active (adaptRound N g active first (Nat.land z.red M, Nat.land z.blue M))
  else false

theorem rejectMin3_sound {N : Nat} (hN : N ≤ 218) {g first h code : Nat} {rounds : List Nat}
    {s : Nat × Nat} (hc : rejectMin3 N g first rounds h code s = true) : ClosedState N s := by
  intro c hn fr fb
  unfold rejectMin3 at hc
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
    apply min3Suffix_false hN hn rounds hjg _ (adaptRound_sound hN hjg hn first _ hs) hc
    change Bit (Nat.land (tiles g 1) (low (512*z.size))) (512*j)
    apply bit_and.mpr
    refine ⟨(tile_bit g (m:=1) (j:=j) (x:=0) (Nat.one_lt_two_pow (n:=512) (by decide)) hjg (by decide : 0 < 512)).mpr
      (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  · change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
    simp only [bound, if_false, Bool.false_eq_true] at hc

theorem k3 (g first : Nat) (rounds : List Nat) (h code : Nat) {s : Nat × Nat}
    (hc : rejectMin3 218 g first rounds h code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectMin3_sound (by decide) hc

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
    (hpass : rejectMin3 218 g 3 [2,2,2,2,2,5] h c s = true := by decide +kernel) : ClosedState 218 s :=
  rejectMin3_sound (by decide) hpass

set_option maxHeartbeats 0 in
private theorem b0 : ClosedState 218 (0x1102000420000000000000000000000000, 0x2000000000000000000000001fff000000000000000000000000000) :=
(br 105
(u 7 10 0x90ccc5fa9f2b0f792856ecf31908ab9dcc791bfc81921988a5c866a17ebd31e662b663abe57071fe246af8188f5e8b163858abc45562c74fc9c4b8a73993608158a9c3dd4e6fa7858a6cc77f89929c205729b15a975f8869dcc71624c532515222e52e81578910fa891fe1767791ac53f17)
(br 90
(br 147
(br 154
(u 7 9 0x1677ba5e5cc59aad5f89d04978a7b1e26fb06ba7a422bf4953e272312f35d214582d93a895e85c59f673ec59d9e8f6897b2ac67c4d674b1ee89868d2c91c84f78e8c914ed1156897e90706b25da244e04449353b55)
(br 142
(u 7 11 0xcd4496421d323fc93449626d0b1123c6a2e064bd8e19a8959d24598b14cc4cd4647210654c8ac9f56230c971ad12bd2e65692335a4219f595556219e7fd2d0ed11f6a58cd598fb12f44acc97b482ce97518394925e99aa3219194b5067e81)
(u 6 9 0x524a4d0448e72948bd11349a0db42ca422257a68d948b98e599a35530a5e8c718f7112344af68231c4cacc1a8fabda4c544be327d9595949f95990cbe9725)))
(br 123
(u 6 8 0x1fb2109b68935409291fb2164d543f8974d92b7e89725753132cf9ad04868928e3692e686475297e868b3e6b4b)
(br 99
(u 6 10 0x97c647fd04919334be320999a9fb410bea8c66fe4b097c650e46562488b124496465412868c9fb231ada43f9fa41d173fc8ecbe335303fc8e7efb)
(br 139
(u 6 8 0x53ccc2749b6b95523d7f032964796f52d4e2057ebb09d24440ac6d25cabc4d92f5395e344bd2057e97)
(u 7 10 0xd129c95a069714e42d194b8bb90bb3a1c438815fa5e7ecf1238185e9164669697166af979353f44c92e7f2069b9fb5c6b840c34b357897a9d76ff1a24d84bd6749485038c8b317f031168192f532e45d89981b3e6b07)))))
(br 99
(br 140
(u 6 8 0x274474c247497d34da2fd3aa509f368b33ed5a2fd2f4e897aacbf52a245f8a75e85fa0438a5d3a25eb33ec43d0d5a990bf20d3a2acbf15a40a0cda494ad3f497d34f2b1)
(u 7 10 0x9326a628fe991353895117cfe891139a9133fa441223525e9f9de6a7e885ccc85ab29acfeaabf27e50d273898a274992244c64e913f879065488ba35d273cc84cd4b8b19fe9fcd41fe7efd5fc8c7f81fa8966c8c13e7f91c4e7e0f2ad22a53e6b133343f8f20ff2355ac64efb))
(br 87
(br 100
(u 6 10 0x14d1f4fd0c2ad15a295fa1c4c5368711321643b9f53a6326d0317121ae8615689b1fc3f9dd3a264970fe3dd8a9d36c0c3e9fa56acc5744dab48125cf23f4a0b14264ee5ccd4db0d)
(u 6 8 0x6f4d4869dc37a7c3b893d7448667314f84d9fa793352f2309740890a5d3206d1f9028358c644788f434ee09b988cd47c5c4dc3502bf))
(u 7 9 0x7e8352aa779aafc25c568a562a2e2e24e7f8187f3f5a2c917a7d8a55f89b2acfb136bf5c83b97af748cfb58b344bd9e4bc7f839078c84bcbc3447993bfdf613a2752f0714e4850eff117a2a427ebdd922950d0d647a1a42c9b8ba04588931368120e874eb444d82aa76327ea7d7ebb)))))

set_option maxHeartbeats 0 in
private theorem b1 : ClosedState 218 (0x1002000420010000000000000000000000, 0x2000000000000000000000101fff000000000000000000000000000) :=
(br 105
(br 134
(br 131
(u 6 8 0x48ca0caca890f7ba53370a71fc98902877b94b8a8b1d36532f0c7878a4a9e5e26c875f81da055f33)
(u 7 11 0x9f266bf22a08752afe4b119529858f2f0a5539232957e14b6b48d3e12b466a6a548d5f171232eea2295239486394ead2fe670f17e326624be2a29c8743c98972bf52bdc91931246bba885fcc5ee21c7f2d452b1e2aff))
(br 131
(u 6 9 0xfb1f7192ce5e4fa7dc94969452572db6a3240e4ac52564ce2e18e238fa71466435515a4ccd64547326779267553e9f74915363a564ce424ce2f31)
(u 7 10 0x131ae927a4b1c9387f7baa62fcf79588abfc3f97ef781849e925ca941b52a2fcfa3dd5b319083bd3d2b14a1e522ad2461b54a9514a91a2a989f43fcee7d9594be4e8963c94263375fa1e455fe25f5b25f0b14b3314b15639313145354b0b2d29192d98cce2f19)))
(br 90
(br 104
(u 6 10 0xf77fa1c116559f53a49d26c70874e8fb49840dee4b5a536bf0928d6863595386a9c154819f87d9f64649d253ed1211d63c2c2046b63ccc20506f752a3c4782a9027d4e895a3d4a22d4ecf)
(br 134
(u 6 10 0x4d847aa423d5229b984651ea93595112b47aa44cd1f19409940a554a3c8b02955265479363fb98a511707358af14e8b03d8ca3d0271)
(u 6 9 0x1b58e5e90485a4f4917a11ecd54867aa696136bd0fb63aa6ca89047a0447aa63a0a547aa447b1e5a23d7a22d030a547aa485a668ab1ce223a36c0c939f6c70e64d9516baf51319)))
(br 100
(u 7 10 0x4acc45f91ed110f53a0613196b1447b4412a732454e0e67b106a547c35eea90baa0eff4382bbdd1e0be3da04952463da0ed15faec3d5192062e35c929f4c58187109a7ebd41c44d1b65a7eb155211ea922c3dd162a45373047bdcee2a48b1f87ea2c48aa4535d0ee36836b147154cc41ec6d99a061aaf)
(br 95
(br 99
(u 7 10 0x3d49fbec9d92f3de4a2b25d24a8124c3ecfb23a89fc9190d7b83cc3652fd12b689ea57d0f4dc52cbe4a4e4bb0f6448da9310eb483daaa5aa598c2c4e8aa4c497a96161031ada4fb0e256a1a61998712262b19)
(u 7 10 0x83b452509b68cc42630d3b90711985c5c99c35022166d1fa0c26385a95074aabc1c47d9ba0e3dd074a8f546487a548ca062e246f51378593725466061337ea7c3d91283a4c1f4aa3ca6cb687d26c9e7fa75a25449b12a3c9514cd0b190fa4abf61abb))
(br 85
(br 145
(u 6 9 0xff0743d3e6bb344a8ad8a6ba8295b0a22fca53398abc54a320e3273f4a99491949e661f4af62856a440be9956b344fdf63b931939f4fec7)
(u 7 11 0x575eea911e4fb3445e62af22a152912560e44b1c07936d742258ead9f8f725a8cb1e2a039c9d5a4ccd6c72be0e06d7bb346baa48aa0eaf1198a84e9fc3f9b44897e0e59b1c9759092bdd5210d36bdd9a087126a24664a668432cc9f2f0da49d664960e7f27e59a0e44c3d8e93))
(br 65
(u 7 10 0x4950f06bc660643deea908f27e1ecd2428b822ee6773d507869253d5031ef2b8287fd5c91a5ed713386c1c20667178cabc7a891b164a2472920e91c54aca47337d8184fb12e66a9126495fe91b161e4c457c8c54d6c4bd1f15083a06fa41d15ac97791cce32c7)
(br 60
(br 135
(u 6 10 0x2a489a0f55054cb67e5062e1c4cf90bd490844aa67f250bb4f93a54b443f8f5345fa2bd8a5e43b9ea839c4d154c3417a56d45762962e20ebb266c72e640abe1b19)
(u 6 9 0x3dcb31ea8cb3c63a4c4dd27679ae2a32f4dd2763c8c928cf45632ff03fb5d9a07fa8bfc83a6ecf5d80ff235dd449fc2c4364652ca4496b223c9f91ccd8efb))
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
(br 90
(u 7 10 0x41c25ed27dafc43c9645ed241ea693a9c838875f92f2fd260a983ccc0970dbfc3d2753ca414b035fc2c14f334585293ab316739916a7879078186b5541cece52d21aaa4c3f88ca0e95d9516b32caa885b11cb2d2e4a95a3e4e22c5f90f3f1528ccbc5f88cddd0f3708f9288795c9d2ecf)
(u 4 6 0x29d0b10f25d723ec9761b3c25d9f03)))))

set_option maxHeartbeats 0 in
private theorem b3 : ClosedState 218 (0x1002000420000001000000000000000000, 0x2000000000000000000000101fff100010000000000000000000000) :=
(br 123
(br 134
(br 100
(u 6 8 0x1d52aab18a41d4ebb2d49a9fa0ca8b033989dd8aaf12db09530da7798883d8d2f4a97930a95a0f4125a94d84e208238d0452d84caa9)
(br 90
(u 6 8 0x2141fea65caa49b8fa389723909b9f471259727518e24ca52e5164853714a7154ca4b08352e69650ca9cd68315)
(u 7 11 0x4a6421d4e2a909083ad653538aa6820ea196a2a99baac578af3c9562bc13e7e8b8eea94bc3c2bcfebf12612ebd5594e43cff242389bc4ae82968ca8f5484b9952d20e4b9e55a5a45f9e42e22956cb4b48a762965056d4d39b8ac32d309954ad3)))
(br 146
(u 7 10 0x2d454969638391fc9b5f894ab4890ada891d4b5acdc194b5548cf5a66a2f4a1d36430f07da68b4c0e3a1e4b55e8b529a7956b4c4ecb0d36d61a74d7f8a6ab28f14d5651ea1dc531448226e34312ed7276a6cc55a0a581b4d8b2d)
(u 6 8 0x25aad2e4c5135559933125a535155c8b5112bfa48a0b258a31ca912a42d8ebf13ac998c4c474b59936d5c9151f469d9cd7a4864db43e5934d4b6620a54d63ad309faa50396b258b07)))
(br 98
(u 6 9 0x52cbd13639e408732a7d76282950dea0c4d8efb14e3c8c714a9f43891ae298c943da4652c34b0a8299a53074ab4c21a9553886a9d7607b0d1b51325a29e1a955488b52d1321d5ec9)
(br 134
(br 93
(u 7 11 0x6b4c44f92a972c23f4d3bc8f541cbfb2984a584bd865e750779b93f159a1a6b376394b56c9fa552f8b8c72c36d29ad33f5358793512fa0a7f6d83ca4b6883d2c4fd2fb3d05319a85fcbd17a1c548b84f8390752d0e09f0706a1fc9f0f9093727c811dd7f51)
(u 7 10 0x123b0994f53f4a88648cad330a94698b56385fb1ca5a265fc5c26f519089b34d7f070975ed5231e8631ea5564c969cbc2fc956989725f0754c3d4f2918e296af0e2c753883ad483abc8993f5f94397b1cff15))
(br 152
(u 7 11 0xfe27c85a553a12abf0fac953890a5d9eaf17a4555a2f417e9d4490b3edf4a21355fc56821394557f0b96b1c7e92d52a52484b49932f25abf85b4c2b52e5f83e81aa247d7d8bf7adf4a212a97a5cd315a4e852274a2bfa0890b4c971f227f0b63a2ebf9684a9749d1f592bb)
(br 146
(br 144
(u 5 7 0xbb21f0b19e0bb3ed34735112d545766792d49ca1c3e16611073fa166786326d769d)
(br 168
(u 6 8 0x2f4f34b206638b5324ba2a4bd1930316ac735857c0cc72165daf4f32f040aecd38197a322979fc9bc2d8ebf)
(u 7 12 0x41e5e5faeccf2ca43c679f32fbcc2c54aca0b515b2d978c75faee662ed3733cc743e168923a2d25acdd5b2924e1f6ad96c545797616a6322a7f63a74af9331f715939296988918e819ac8ac4c955484dd7f03226878bf9b9492fb4d97b1e1761)))
(br 122
(u 7 11 0x17e50e1f2115e34d4a7e891d0493a2f4b22ebf12f215d856902af141388fec74eccca2a5a4e8654b5124e497a272db092fa8c2c898979090f57b3c27ccf04bd9cf95fc5cb39f7075d92329425453732b49757841ca55597e9d01eda52d9a94aad6385c5611e89356cb55329)
(u 6 9 0xab2d4948c78ac4c2fc94a2b1363bec12ea7afdf64a55119e1f57741838b53ec85a2b1319e5dc1ec2b9054ad59e0fb07152fb5d87dc2d2a2d411d1caeea22fe2b07031e82b58ac4d5b49)))))))

set_option maxHeartbeats 0 in
private theorem b4 : ClosedState 218 (0x1002000420000000010000000000000000, 0x2000000000000000000000101fff100010001000000000000000000) :=
(br 123
(br 134
(u 6 9 0x87a6290aa4af8a96998464a622d4a9a087733c4adf26792b4bd071a7515e25c909e55226c7f5f856aa48e83d2767990a56b96989a9c46795aa92e4f90948ea4a959d56b51)
(u 6 10 0x82896d862654490935476a35583ab425d6a8991d5260eb91922f2536a32149e0e274c1895bcafe2731044da52d5f9318283da96895a844afcb57c85ac2c9b5c95116aad135879318294b5aa255325))
(br 133
(br 152
(u 6 10 0x1050777d9ea6b97ecd07da32978799e21ef945d7ebb14e22f51232895fb4c2a4879d45c95261bc866aa453c5ea22fca93253aaf0d30fa44a5c44971415354eafd3208966a5d52c7)
(br 144
(u 5 8 0x64c4c2755182a4e29b2f18e2bcef4387c9499951495354b4545534d9793b25aa6d0e1f19)
(br 176
(u 6 9 0x2cc7db5cbf34c5f9f60c2cf43e4a8caec668cf35e5ea90bf8992d7a92743e4a40c5365f178cabc1f6ad0bf9ba1e97c944bf1eacc653212efb44c69cbd52c7)
(u 6 8 0x2a445e3212ea9bc984929ea2ce324655264a74639766685fc65255a84c92eb55c85d44c67c14cd54a240ee9ac9dea20b2f18f3743e4a22ebf1039bc148bcbe3351))))
(br 153
(br 78
(u 5 10 0x7a84b49f214142fafe327115e2b56a7f15a4ab244152e25d1220c6b9e55a15e831ae7da5deaa9)
(br 93
(u 7 9 0x48d1d49c224fe4d9532505799457ab42bda64ba6e2e185515fc3463a1e43e6e939234c44dd6e2f1925a9890da09311724bd215493454986f2334549f2ad123908b95fc36a234cb525c66a5a5cafd1307)
(u 6 9 0x2e4991321c8ea44ad45aa422e4ad3c9193ee0aa92a26392d2bc49cdaad698af1fab57c8434eab56488f1195e4c20ba2b49f551ea8fa8c840de215691e7ec1552a7)))
(br 103
(u 6 9 0x1030f2af083c653246572bb16a25e423583ac64308eab92b4f24951982aa410ebf25d3216d0f3f5722e55e0730d3e44861ab95a82b56a2e8ad3ccbc4b8878956b211038cc155351)
(u 7 10 0x12317327155324fa1219ad55315693124200c3c599f63e96c4bad573071363f9520c64db24fa207052a51217e5b43cb55cc942d49fc860e3f4b58b8ad8ff210febf87c3415b0520a97c74578e64321e63a2e4be0f7b4c92f15b214155221abf4bc7ec857319)))))

set_option maxHeartbeats 0 in
private theorem b5 : ClosedState 218 (0x1002000420000000000100000000000000, 0x2000000000000000000000101fff100010001010000000000000000) :=
(br 84
(br 123
(br 134
(u 7 11 0xaf2aa9693f0f9258972ed6535a0aac9792f479fed325212ec2456822e55333ea2b50c29489dc851d0abaaca6a20b59dc844fed64feb3290779fcb6c298893186ac9ff6126b07a0c3cac93fb2907296521ccb1a5ec305d1b70a26abe8212c2b667531293f929879de62c9)
(u 5 8 0xab3244cd93310ad5a8c5087d066b315599313090d555a5c88ed449a993416293507756b266307))
(br 102
(u 5 8 0x9649bd43d55e126f5638fb6bc2c18efbb097231c4be5aa892f3fe827f8692d4166315)
(br 144
(u 7 10 0xd32d41274b9346153855a0af51534195654d274bc653b3311714d9d94da1c3e330b04f95e87c1eaa5c882ab4fd4b5ea06b0f29c838b987a4e1b2915e1be0a21a8b135295a82664687c34308af4ec652ecf)
(br 168
(u 5 9 0x9d26aad2334d18a5dc347a864c5e322c28c9ea9d2b4f23ed192ecbc2754940e3305)
(br 152
(u 5 7 0x32499a534b1a64658e193294a90d6c5572ecbc4550b55885abd93130ff958732bd8f05)
(br 160
(u 7 11 0x63cad2a0d76d20e5f0d0732bd2a2db0d97c1c48d2f3ca0a13a7ec6425e5f0db2b3ca4a32868af20e3161b6723283d652a4641765d3a919b28ad62c365e82ccc4f94b44d054994b415133794b15b13918a5a2625e5f0d64ca483a322bc49b5e1a08555cf2126352ec365e828bb0e6c72be2715)
(br 137
(u 4 5 0x7d92d64c2c2b56b1518e435075a89dc361f29)
(u 7 9 0xfd5368a45e5b3305d1fead459f3151ea43e1b291553265210f86ca69642ca991930a4f3325b29aca5425b076292d7a92d8c92d33c96ccc5657d96c542772dac90f64ca61a22a4ed348cc744569a316921877b94c3762474fb25af54644565aa494b94c36af2f))))))))
(br 92
(u 7 9 0x2fc97115448b322d9eb5132498d785b3427c992469767abc20ef9434ee26497598cf2bc3ca5e66a42974584852e5f984551e53ebb1924345061a6d818931214acee36dacc97c83d514d724c86bfc86b2516f7)
(br 100
(u 6 9 0x40d4a3b92aab14e4bd2ead12a21a79185514c54abb0a7368629b55102790ec536cc54a116610a78a98a6d56abc2ce3208b8ad061ab5)
(br 76
(br 90
(u 6 8 0x11341c94935a882687a9d90d54899f7610cf4551642c8e88756b3d661155dab490a6a9d63c6419ac733cf7a88bb33e5250ca19599ad047bd462b0d)
(br 78
(u 6 10 0x63aac63afc464f25f9312668aae319639ee6d0aab14f5466821769f2167b8dac798cd412e898269691ecd60f551554b47a82cc55a2bcbb7a93331c4baee3321)
(br 102
(u 5 7 0x5fa54c721b511ea25482b1e630b292988a8aae1af72c231e620ff56bec0f45163aae1b15)
(br 54
(u 5 8 0x1ee8aab44c6162b5ee10da0905b0ab482cc62ac719e3dccfb2886bdccfa890d14e67c662aaf)
(u 7 10 0x25d16bb20a1365a22b1929298a432d568410ab3f92e4f1f68786b1c62a3214a453e52126a3a4c463d0c63d844aa43930955798f57568650f5192bcbb869842ed8a3144d96867abc4a897a987f2532127aec5d8f962b1d5a15ac52bc638c74b8352a24f87aee1a79)))))
(u 4 7 0xbf5d9fa66a94c503cbed8e3ed9aad)))))

set_option maxHeartbeats 0 in
private theorem b6 : ClosedState 218 (0x1002000420000000000000000000000000, 0x2000000000000000000000101fff100010001010100000000000000) :=
(br 48
(br 152
(br 84
(u 7 10 0x419d48ca64948cd26887c1482f50833aae46981fcda8f5587fc14f741b144189d0d366a647a44c4cc863231d2b1332182ab43352d415f22d6919fe2d0e64519a5da0852ce419a5d379fe52dc45f4ba52d54a2890de18aab91863aac6ba0c398d26f498cd4652d528d33ddfe95)
(u 7 9 0x48cfe69af455b14a521642c4ab155e0a54a93ebf08e3f4aa975d8ab2bc4a88f25d16a569ae442c4355a7f6690b1fd5e1f3052163fa5cbf5d8890fe9520a42d158cab455b158e0af268db2d12acd2f496a3282ab5a699))
(br 144
(br 84
(u 7 11 0x1660f552e43690b29af74a98d5442cc423d8574d56c9487883ccd4e34cc95d88f2f2a8a5c43ec34d1564bcfca8c1dee2b456a5d9f0d1a634d05998fd4b4d341652f505393b2341e6643c87d36161e456a5d9f19)
(u 6 12 0x10d4649d1a657ab456a1a7a9253d50d2c90d1a6f52164e87b25d2742cd39490da8ab6c2274adc2ccf21a6355156aee329919e10d4bb4dee0ad92c2c7abf42655a17e8725d4ad315156c6576b9))
(br 168
(br 84
(u 6 9 0x20f5520e7dae47d87bc760ec50f2829555c8829b55a3227919b55415132510f13b2f3c99a82bd499a1e6690f21e2f257377bc348686b29b1718f2b97833e4e7fc0e0b19)
(u 6 8 0x15d369f2c906d2f55a3e44164abd62a3258463b14a597f1986a641e4f72fe1a1b4f94355e17b2f126bf045a961af7698fd34d9ab9))
(br 84
(br 140
(u 4 5 0x4bcb2b3c4a8c997a0b3310581a1b15)
(u 7 10 0x1ccad86a36964890f783ae48e8658a89fbed13568fb12a325ef0762d84618e657895dad235c92920f3356d543dd59329592c87b9948217513334a6a6e30caf64bdcda44c584ca24cb25cbdc5cb34ea16532b22410cd5351532d843995e5926687ae4f24dcb34cc2cd272914d4ded67fbdd2b0d))
(u 6 12 0xbb4fb145793ac91ea3d411556d845986d0cfe3d5a610ebb1568295ac762895115579770d8ca648c821d2aaf628f712ead2bda6b9)))))
(br 144
(br 32
(br 84
(u 6 10 0x679e42e6162e49f8f64bc35ee24ea72330b21af70978c972cf26d942b5ee2d59e2eccf2e4f51c90b3dcbb26d447a8bb24ccf86ca44ccf7929338c864cc49399f2556882ca4559274bccdea9d)
(u 6 9 0x4c48caed2a9d0bb4a81cd941cd452942ae45d8cd8590d7b8cd4349a2b42f4ca4950d3e8e4435ee435764da8866bd41fe870d94931262ad3d53a99))
(br 40
(u 7 12 0x529948689d989f4559a6275769514e859ee43433c2b92d8466cc436c649a1f6a214386d86520c7989f53a990f7136ca2165213414f532caa8a52777b86b25d9f0d3282cccca72edea1ee42c86bdc9b6515654d273da74b08a786ca52aa9)
(u 5 9 0x2ed0a324f2b90669b55a1ee5d9f4722330b3dc790dab91f49a991614c8850fa991fa869e57329)))
(br 152
(br 40
(br 84
(u 7 10 0x33464bdc13a418299af52e43f8851fcba3262611ed314a2766aab07747b25ee1fc36a3c36a0e0ac521e1a58e0fe9d2eca794852b1c4b98e53c3e161af23324629be66165a0cd4ff12f368fe87b25ee9505d9693a44d055e9131ff053ddfa20cd325d9a89)
(u 7 12 0x3145ad2342af45992a4eb2431c2099282aecfa2f441d5d3eabc2cd5d3e97a86aed0a42c4a8fa26bdc7bd443ec54da04558e7d5589a9f55e7f22449d3e52aed9a17a31ccd9aa241fc5f88266cd58e7d18ec54ea644483eaecaa09562abcda2ec4fa259ab9))
(br 84
(u 6 10 0x4289d4a94d44dc41bd5a254b234c44a5cba150ba1a6c5368f442d15668568df7d3fdef2d0c72545d97a27190ff639152269243df23d6570509d0fe5d4a83da74d22bc898c547bdcdac9)
(u 6 9 0x3345e8a442d5b2d4144eb241cd8e1f5760faaf12d4661a5eaed0a1f43d0ad4487b2d1f30566841519639146396463af53a99)))
(br 84
(u 7 11 0x448eaf719e8a8a6cbd13415124ac645a97667837dacff7bae4899377b88ac4ccd29a545299bbdcca1d5722ec9a87b7fbdd2b0d25e7b95f27c4b533b19663de6e6fb59732ab5d1ae6a4bcf7233057f8579375d1ae46c5)
(u 5 11 0x669124eccd297aa3226c29d765a9fe1a2ec852758a991a65d8af368f72ed9a26d6ab9)))))

set_option maxHeartbeats 0 in
private theorem b7 : ClosedState 218 (0x1006000480000000000000000000000000, 0x2000000000000000000000001fff020000000000000000000000000) :=
(br 105
(br 92
(u 6 9 0x23cbf18a47c1c3160e49d362354ef908f3ed2e41d5e40447a3293a045fa4536bd12b668c12474197c341aca7ad95d23d0d83845c8c94c366e554b29ac9389b4ba3c9bc365721)
(u 7 12 0x95a8ca52bc16b23d7b279584cabe0e19abd0915ea8ca59ba6c2457a12f375182448197c0c9b9229f52afc6686d20e7717e3caf41c89b919029f4c82b65f4064690a4a23e4ebd12b90a0a51b1d22ad052ab44158ec5489322424b6569f08b35a422952244b1c90a4ef903b9790a44c3582a7))
(br 95
(u 7 12 0x13f27cb32442357a4eb444cc26e473f4b84fcbc4fcdd3f518436f61a2a59f8ad96d3e8313e932724ba8e1e18b2346606c11515698226d722e4ad06146a8d32cd0f9434ee12f3f10f9d82acd667072a248e4226498a466b374f90751c83919a3a656611a4dd36b9136b1092e0c9e236da1e48d48a75a2bb)
(br 125
(br 93
(u 6 8 0x3bbe4bd11348b1c4fae4186829887958acc999134ce8e2670d246bd9b891d9c91a274717b379fa6c1228d274b1949132c646d1)
(u 7 10 0x14f0515753ac6668b10658a270f0fd464ba828a721a9b58a5c24640ccc4cd2ebd4d843a664ad3f4ba6d725684ec3d66cd1198299a14753a0cb3898790ba408a3a9d16970970ad25e765d206b23f4c5a3a0d62c7))
(br 130
(br 149
(u 6 9 0x2e485a4eb10a75189ba8d064652724e99a6d2ec10856084fd3723205624c485936d7116c5488b35cabc49c49a8ec548818d1d62c7)
(u 7 11 0xf95798e43c97b1eb6a704baf50358893cc481c658209b5eac420e62a4a4a9157b5c2e57a7c842d4e4da5c90a0d8213953c2d8e0474c57a11d3168a6d773724ea48c59f92f4a5277c83eaeda225ec52ec37c2d8f13042c87b3cfc8cd1d766394724c811e45c9be4eb3))
(br 135
(u 7 10 0x18ac133456b1c21697609211214bd450b638a3090ced8e970acced8e42d5e83ada9c628af0b990aeccd468a5cd507071a253831d8a830c7358f6345768dad8bb0f6345768d27e4ed8e83a3c4c0c2c7336b63344654e5ca4b67068aee8f1311320a4266d6d1a1fa486335b15e9d9762ee8eadc4cf2b3)
(br 140
(br 75
(u 6 9 0xee63cbc0ef575798e5064e2e4539334db0453b1e8f2b15e21695a972f12b539634760b5c29c5eb5c99a6d820b15ea6d762c458a9d8f37)
(u 6 10 0x4be6a13c79a38e451d666f5789b091a8e6f93acd7699059cbcda3c9215dae42ce9652c518a32c5173340d82030dbd39ab8b3a5cbc4698258d1d5e30451cc281ac58e83))
(br 145
(u 7 11 0xa72cc26d72cd14b958b9458cd2444c923954dabc3b86b8391e44d5b1a490d153626b070a3484d2486063fc9d66bb12711e27ec11a2bb23893b04bb9881dd630d34499af5fa9b9b85e858af55e204d1162bd60a6dae066db67e9b0af97cd65697)
(u 5 9 0x4bc4beb6d721a85a4f3709f866d1e675f4da6a85853d1e4f2b))))))))

set_option maxHeartbeats 0 in
private theorem b8 : ClosedState 218 (0x1006000400a00000000000000000000000, 0x2000000000000000000000001fff0a0000000000000000000000000) :=
(br 139
(br 145
(u 6 11 0x29f0f0fd14e55a349b6887f4fd2a4dcef472c64c57d249411790cec735b399b0128623d9a179b4c6c4ad2d63b3ca44d9a226d2b33)
(br 154
(u 6 10 0xb32949508d4f8614aae43251a4e8972aa9b8cece1928d276a287b446693e59d0f59a64428874e89d0cece2bd4f878612759ac10874f8d12549f12a33b387b26ec727c4b83a77a8857d0ca8d3e1e91)
(br 163
(u 6 10 0x12d4dd3106f4689aa8be425d622270b3141f4a29093735a3522c72cc42860aad224e8c52e439a751ad121a599191d93185a7e95)
(u 7 11 0x85cb412ec69fcc440583374cc1229794a5a08dc193c6512a9198832a645b51a48be442922c137dac256664cc13d6b4ad9d7d248256630b4ce1e4a5f21ecb91373ba46a2a5066c0551988959982792f631e4cd54652c9))))
(br 131
(br 145
(u 5 10 0x12912143490d9c9e2cf213190d81a542758a2751ad11433168eb32422664f48a1e9f)
(u 7 11 0x26b331674744c4dc2c52a7f0c23cb1c544c2544cd59c769fccc2568ea6aa29186ca451ebea89a64044eb446893b6388d4fa466b251514995110d4992d52d0e52405512deb5b1f339a87f234a184fb3a7e9513646ace8f21))
(br 155
(br 79
(u 6 7 0x4d50f29a3167e7b0ba49a5c46e0299b041ed624cd82535294d522a506e244fd486023148f242419494f2b65f26e6723)
(u 7 9 0x499625298491b2462ace40e522c48da46a30d286576ce1f48f81858d1c13d6d91ca61a9514e4883ba4c876088d24d0d4b86321e774fcf62ac1dcbe4ba4c9f9ec26d2e3da3646d11224cc244fe53ebf1b42cf64e458c352e57cb104eafa454ac7))
(u 7 10 0xa7c6d1327691898a5af914ed1276c785853d8e4d6cf1b15f2526a5d67721a8810f679aa7c5392ed127e868d19ab1e6615c27d9c46a173f0a759c9e9fb4449896544689324d43acc4689d688fd1c5620d249dad5148b1c435825889d688bdd0e4231c58956d11730d0ae49be6d648525a89de8f0f))))

set_option maxHeartbeats 0 in
private theorem b9 : ClosedState 218 (0x1006000400800000000000000000000000, 0x2000000000000000000000001fff0a0200000000000000000000000) :=
(br 133
(br 99
(br 156
(u 6 9 0x9d12ac912d6292a0c9aea5a6d5284f5b4a74eb4428c614a93ac112587889a8e7e1263da94ab2ee89a8e6e91)
(u 7 10 0x1033345750327697978cd25e7e113aea0666cbd3fbd91c4b8c14a8d14684bc3d22206d1304519563da443624463650b12952613af93049a8f992986ba1f32f14b378199a1627b1aea1a4c275824886b9ed639114e51d952e5d))
(br 139
(u 6 9 0x244d104f81830d2cfe40d462cc1f52a40975654bb044d487a67313fb34b9a2627f31ad8910c6ca44c8ca9232297cfe635b296b2d0cba21e56e97350832b6a3878cd8dcc69eaf)
(u 7 11 0x20699a36af0f9236772cd5f4706d988774fd2e688af34df207f5155e51d2ca5a331b5992525c82d9e072f167a587c93c778d91b9fa06344b48cd51be503c88699dc51cfc92c0e9e1a67712951cfd039ccdc9684ab066a0b2cc53249523355e89aa5ac16893719b31179309394ecb5f30f)))
(br 98
(br 96
(u 7 11 0x5a49125efd2aa8ca74244a51358b945919f6ba7e9394c4639f34118e51cd53a48d0f2bb1796d6c274a5688912758e10d42bec39a8c429853f3321e579f214a7f688af13b0f59830926a50e629672912ba9ca758f47)
(u 7 9 0x988b32f6029917a9122e24646d11f22f497a1e9f40d22d312624d4a469621dc8ba361ee46bd48abc5594e3c8a3309394e92d274615287d103499e5621ec46ebb311270711b81a7251c4b6f35baea9522c7))
(br 128
(br 105
(u 4 5 0x2631b2421ad7a81c8c40e4707)
(br 99
(u 5 7 0x207372332f45c12e7f8b9ec3fa327eaac4ddfa4be331b)
(u 7 10 0x4fe468dcdc60636a5cbc09135876ce2e491a891b2fc5c207351559aa334d3693526b194e8a5a8cada96971555162f1b7eb0451e3640d474fe4648d51125a586f91cd60e0ee9faf503236b397839a469d04dc0d4bbeaa27f8babc1ad7245c4dc0d92cd)))
(br 148
(u 7 11 0x2bc4c922d30616496f4e522c70599f32f41d5e17261668f91321dc9f48cdc81c1da613b46d1ac911a52a458e931319a9fa1f281abc81b1d2255446db52d68a743f52a2b47d2747d8c2274e3433f58eb1)
(br 153
(br 88
(u 5 6 0x3ec611f6810c25b5f6951362e4614a85ca6d7aaf1f6207513f9031933da5e32c7)
(u 7 9 0x15e4f4e45292a489cc909a2255823444a8d346502c1bc9342f55e3249163d446089cc34761f45798263c34f634c27e1ac1073ad9194d676c735829b798788cb065f0d7d9844d59a5781857a20e9b81abc9cb1d2240c4dc5c3f51951c841a895b482cc65473560815651aa95996b045f51a9ab1da29d))
(u 6 9 0x3f48ba043b9671dd3f86a2e95232b304dc35023f50d137174a89b5eabc25cba39925237513f8388aa978c86125e7325dfac7))))))

set_option maxHeartbeats 0 in
private theorem b10 : ClosedState 218 (0x1006000c00000000000000000000000000, 0x2000000000000000000000001fff0a0800000000000000000000000) :=
(br 87
(br 100
(u 6 10 0x244518369f2a399a9c7c8f924c3a9765e1f2ad8289b26456e627513192a4e9366c2c091add2cf28289151b142053519b1719b0346c0451e1a638cd435020eb0d33552b1)
(u 7 11 0x274b126685b044d95299a024cd015e89d2c59a33451b151b2302f646b114658b050613ab11019085b58b052f1909554962246b15e89d1234eaa438a822a646b16682a646b162aac1fd8e26d7a12348d1d8a122c59489cc6d2b0c792d1c7ccbc4e6569292b98c9e1705))
(br 99
(br 85
(u 6 10 0x669053369e6f20eac8b5c9cde2a4899aa7c51c962e8b164856cef631f283c9d264d45d0927ca4d121753e12ca683998d1c68cd453962c92784eb448598aa924e9114193a24df2f)
(u 7 11 0x4ac95ccd2925f0b21625f1b4192f4ac58846d265f0b4bc648c8fe9492746d8a23c51c9393d7c2c5272f85c1416625f3949aa43fab61680847d9ca315f85c144ae520d68d85cbd4e25f1b0e254cacafa5e47c2d62c908f2a61615b0528d8a564a324ea3c154e12f593245251f4728c466668da0d62fb))
(br 96
(br 75
(u 6 9 0x12f07f4dcfc0de9b27d5226c5192a41a7d6257c8c9172f53ccc25f4b25f1b8c859cbd3f27e47012be49e5f0b)
(u 7 10 0x1fd670b21625e8592fa3c6d030be378fe1468b4fcce328325e10d51ccd6229ca362a1604f9fe672313ea38aca7e671b41826e66a9127398fea737bec3f84d9fc45cfea7998b10feb307fa7a5ea7858a740c52d239face02c9))
(u 7 10 0x31464acc6194e3265230cc985898a258a12f234642c4fec981aa424d01558ab42d015e89307f64c2c4fd1a25593015987f20683146fb0599fd3651b241ce3651aac4cd1e16d3328ca1a4f21979274f854a8c998fe9b9fa5d62cd))))

set_option maxHeartbeats 0 in
private theorem b11 : ClosedState 218 (0x1006000408000000000000000000000000, 0x2000000000000000000000001fff8a0800000000000000000000000) :=
(br 83
(br 100
(br 88
(u 5 7 0x2ba61107b790bae9cc7ea16970471f67353d024ac9c1d61aa9)
(br 74
(u 5 7 0x3fa164d10b3a8ab94a441a49a4ccea94aa42690b3aa025bcb6a1693cbc54d3e526d)
(u 7 10 0x4ce1ea908f549220c30b0c3334a51b752be23d193064e26f0b0f946cce1f670479b5521b47d48c1442d5e40529a7a1f13093aad1ba78d1296b62b6021fb0d071469b48d88d35aa65225c1b51ea90d6a50fa96a44ad9f298a36172f)))
(br 135
(br 163
(u 6 9 0x54e9f052ba466ce56e5e82c2c548388d211aac89a3522bb20a244c189b14262735587310d4b4caa94182fd6d2eb1)
(u 6 12 0x29454a4c82a5e589355650548577511277d92f4eeb61bc60974a9ce412a2bba8da899bc2cac840df5591352b87ca62a92448cb04df67518558d75b9785669ef982854a0c86a5d6333))
(br 151
(u 7 10 0x56c272c12a50626685b0485aa452ac52f190de4b8a9469371bc9709785a071e2166fbe839a5c8d8febda0e8f05052ab48392d52b1522217812168f25b29548adccd0b60b4c254d217512126555889d0ba89116a56093143522ab)
(br 147
(u 7 9 0x1472fb372575f040e3d4782a3428f2b1776f4785da17370a33591f2bafa5c1036751a4282b4c28f132083fc86be28f130913068f05a79354faac378f9a38b1073a3c1489a0b6f4798f14b6f4f859cdea32c44087ba3c16befb)
(u 7 11 0x12144ca3a6a242979692144e33172c614a83cacbb226fb22e176ab899257d9fede07e61ccd6307b2e87b1187b2acbe3ed21415867f0a348505619bebe1f48d34c89aac3163705a7829413530619be0a6998499a528d26694bed3f37)))))
(br 89
(br 135
(u 6 8 0x41aa420a0e12aba9068ebb058927a0c4e8e51ca516293adb1407b9897eb650c329434ff061b4f7314a8d12be4b0b)
(br 151
(u 6 8 0x4048087f58aac628adaae522ac9785cb42a293a4e5224d47628648636511d3985c1454883628549bcab25e164e444a5e0319)
(br 159
(u 6 7 0x85a0224eb1a090b96b24525764ad27948931bd8a44c9785c1415347588a8d25075d8a52266f6292b1314aa93270205126596c4e16fb)
(u 6 9 0x113649f7291416494f9689aa576f12b58d3e33171434b90744d564ed477d85da5c9d8312268efb1921bd2e0df477ddbd1e3255e2ec226c52c5f655d1c44d56255137dca69f27))))
(br 98
(br 137
(u 6 8 0x20c1ae5e23c68a348da0e8f0f1f260c14295164fd4627f5b4fbec4b4b12a60e13ad17c89b95b96b451242c54d6c4189d2fd1d82ab)
(u 7 12 0x13d572f24e6f25e9fabc3065e9f85488755cbd0509f1bc5490eb656666a3126b19ba0c42e5e4165643c4c552d30f6989f3059ba3c698404ee792026b55849aad630727e1bc9ba9421c60c9e6e2ecc12fd9c9fd654613ac112737cfe0a5654729562fb))
(br 86
(br 88
(u 6 10 0x20f0f14a51cf6fb14611e7b29516c90f64487f83aac3fa32832321fe8e2532742c1c68685a33590e23ecff472e8611e54a574954359297)
(u 7 10 0x1569120aa90834083c95727488379ec4fa0d53332624ac44cdd1e246262de7f2243f91f271134792944cff3f13a44c3df70b0449bd5225c4d6430705f55c4c8288989bed22bb2820f26b698d3113a191f19449311f469a168f1fc4bc8e3988fa79ad9301))
(u 7 12 0xbf0722677162830b199858c1e5220d132530755cb4255564b447c2c83aed5212d4992e899dc831528f58b244783eac65689c144be0e41c47a27475893341d135d9254de170f061a94a921eab858a927493a16a389741e52955d893cc48590fa3cb42e94a64ca562fb)))))

set_option maxHeartbeats 0 in
private theorem b12 : ClosedState 218 (0x1006000400000000000000000000000000, 0x2000000000000000000000001fff8a8800000000000000000000000) :=
(br 93
(br 131
(br 135
(u 7 11 0x14128b234b5f24b61a504aca96d19accc58821e9735928b915da5cd64351098be50d91823d533f12244da3359282c5535996846acca18fe2bd1a970f2549a6468a9235662d725255a2235728f1a646a9e4347)
(br 144
(u 6 9 0x15f2e65eabe8f0d69f24ea1abc56e6a4a547a193550c80a532791a5c548fe3493a2be8f24e9f68aac54547478a38d463e869993d5ed3)
(br 63
(u 6 11 0x4ccc3ada23cc53444a52789a9e6e4a53351e5aab24ad313fac93f92a4efb096d64cd52e4a52c25566cd938cd26b4b8bb241824d603594a94b236262cd9a26d6323)
(br 153
(u 6 10 0x1362fcfc4385ea6d9a588ab2ced34aabc91923c796731e1fa2d0345ede1568b40c3729691a7a7e8f1595595926248ac5f69f)
(u 6 10 0x2522fa548b8795995117a68c06be3267e8f079598d34aabc7d8b1a4f7f57e469f11347913578af2495915f4b44cb745123a38fb9489b588538eeaf2464d4c9a8854c968e8fa588b93eab3262691)))))
(br 135
(br 83
(u 7 12 0x13129498b2489c8c7d89aab29528e9e45cd19bc2c49efaac93156446cd4c9519258293756e43511a2ac8fb564aca82c795b57d9d2a4ecade3d4682ccc7c9a22b77d3ee9626afb18268d646985791c714b8756486146d9d2a4de0a43493be42367292b44268673589848d1b13263370ee54a3269d6e4347)
(u 7 10 0x1231ec1277ca3c77a3c4c858871e6a20651850ec9121208a221cc28d0a9909e68eb320a899430c544bec5cacea245c49cdc4d64e4d4a543bee669f1724cda212ab9057a3a66d1a184d53eb90b1a3b45f650c24c8257d442352a42d2708d25e2c825783311a4d4cd1d6697))
(br 139
(br 83
(u 7 10 0x12d35166449bca52ce24f4f5195b908a7abf4b29eafd8ca3947be95b6f89c8c1fcafad8b79fc61a3e6e9704fd6e4253c9a87fa7d2ca7947afc9c22cfe11dbe26ab15b53c47d9d4621c9512b630b343df6962cd5f23c48abe26c9)
(u 6 9 0xa5136598552de6b89c8c37a5ca18b7ab72389aac25c13fa5d1e4713478c12469744d3652c5497323123b3a5c89b2566af))
(u 6 7 0x20b211674f17a81a42304971822f52e4b4d87f3f451e0a91c85674319248e02282f9486523f455c868f13))))
(br 105
(br 131
(u 6 9 0x90ae45c95a3f84dae44ad2a90ab51e2e4bd08f24d729557c04156b9978871372f57b1486a9652d2a3e4306470d0c986ca41926d7c92d43486a1d52c5978a921ab930642a7)
(u 6 9 0x3e4628c54dd0c808f96294f2b09b92f7da7d8a127a68c196be446c95b395b97c34609374c5274b5f30b0c14be1a237674152f7cb154f0f))
(u 6 10 0xa51573514642c988649572f86ccd82a70a73046294ea98c8b3404898ba1c61ac509795a9d92af12e81862b255f0714e13154abd8a14360accaf1f69ba9e170f)))

set_option maxHeartbeats 0 in
private theorem b13 : ClosedState 218 (0x1002000c00008000000000000000000000, 0x2000000000000000000000005fff020000000000000000000000000) :=
(br 100
(br 128
(u 7 10 0x3f4cd27e7d1464d8c14541b69e5adcd17172463f4919f64252e6a1fcb28ae939facc5887d3f5324eb1c12d468589f93591d6c38966368ef4b3d87d234cd45892b3537031fa2358a56cab1322fd1b4b9a8c12cd370d)
(br 134
(u 7 11 0x3f56d236ad907a585199b35464b78ad1b9735f49c5444c45cbcba18529122232afd5d031551a9c9488b97854d2e265b4a0bf43094f3595bdc116a91868223438aa6620f67722cb0a626d48b1423e8e99877628830c2935495315799a8e811dd36b1)
(br 146
(u 6 9 0x3e91ab3085c84fa4d4e2c713af90e2a90f95848a963713898b2d26642e4e454915848aa17510f6b1a7862d8494a2a62d4454ac67f03)
(br 140
(u 6 7 0x812a5634712d48c96b054f33105bb92d6097d5b52d98c2c54889b1c89aa6561734f105b5d1e0715)
(br 152
(u 6 11 0x29a6d08149962cd14e49a341324d13a49c4c54a9c821fc931266d07545926a938829c9b511d454a751522b731137ba2b5740ab42149d7c89d2b458cb552c5)
(u 6 8 0x3dc90af238cac208e3130e253890ca627611667c90bb0a0e1fb6519a29dfb551ee53840b35260e30358db656b90a9838ad9730320e36aa41c6a2a0be656c5))))))
(br 85
(br 98
(u 6 7 0x610da8d21430261a0a54276822544111e4b52a51988839f34138aa441d2a455075485ea3c933c90b1c50a1150b12a499c4dab1)
(br 88
(u 6 8 0x7d049af42fa54730b17a0dabd3e83eaf52a9b10631e324aaa492891a7d722a59a274990e63ba5436a4d8e71)
(u 7 10 0x6397e99216b9172a90c74c95212b91a34a95c9591524c573478589912346ae6027504ab34c74c84ab344ab1d522a42352a10c9754cac38913242650e32b82a328b5ca4c31cfa0c738c9501488cd255529d)))
(br 95
(br 73
(u 7 10 0x2273f2cc51e7e8995791891ace967b2064bc8192c8a925818d6d22451a9b2be119b7b1e5e48430b1e8e40e9f0b0b13291928c8d3e885a649156891628992c45191ac14a892a168c919ca984378928d44b4c925464c369122315828d3881e4c646af4468c185a543891a16d0b31a05732b)
(u 7 9 0x206168311a859ec2048d608639ed222029b216809ed327f2626064a0de8309592a029b4881de16b34ca742547142d1a1368d07142d8e1bd7a7b48b148d91724b0385818e39a3a4699244f624b031022546b6917a4a92d36b1))
(br 140
(br 88
(u 6 8 0xcf12667a8f2307d3d83eaf536b50819c4f6194714da5c25e8b96e96079bdad7334d8538ff478d851ea6bd45c10333a792da3c0e1683)
(br 96
(u 6 10 0x4359e7104598e6b0b14e0ca3aa5c8367853d6426d9467a16752ec844c89341839204499045d46c4c22a815a881534b346a8c455025ea4305)
(u 7 9 0x6f59c2cbd1231bd664b838acd6acf22614e56af52e44c7941aa462841af451e16b326a8b2428092b8a91341616815388d11a4b9ec4fa0c1024f828f28b679052165d28c1c421b8838a2e8219483409e526b9)))
(br 130
(br 149
(u 7 10 0x588cf38c9442d325884bc2d7a3f46f1ee8d60a5442d294c8bd48ab47ba2a454f722a22c458b68f27388afb3c3e5224555f49cb69346825d26f77e8931022c68e17b5749a5c9388bab9be16b90934884ad747c92b6d60891a44b13c84ab044d85e924f616d0b12a7145a44dec5)
(u 7 11 0x19eb988b42ec2b931440922ad033c9793dad162b45c9228b11a3898a7ba594718b3f8d862a4448d7a48e06b14d89cc9ca5cbc2b5f3471667cd3e172524e8987bc8d361f3270f993a6ed62e4651dcad037df4b9d1e4e18af9919ec93a2e96242f71f251e434b18e2e663af66f7c97390c9e1731))
(br 90
(u 7 9 0xb1136488c7589c47b93a2cd9e0f6c748ab42cd9e29d224a5156089b58c3445a160ea8aa054e0cd9a9c4379028d089cd4e241d2b46d2d2367ae445a362f53628e46e9e530fe6528e2747f9ac1e9646ca3a9e1fcca839ec264b15ea6e4701)
(br 145
(br 70
(u 6 11 0x7128cb346c808ee56886984531dc7b99e49967072b69607d25582a30955492218a7125295609654fcf755d72939596c628c1315461155c97a62d2e266692b7b9ec4c9224344a99a93315829b)
(u 6 8 0x4ad2711b2cc932d8b9334f671059cac962daa45884aac582274a72024aac57a102b121a56aa480af59e9b))
(u 5 8 0x26eb6a593524a53d1e56334e30d0915e99aad18295))))))))

set_option maxHeartbeats 0 in
private theorem b14 : ClosedState 218 (0x1202000c00000000000000000000000000, 0x2000000000000000000000005fff020008000000000000000000000) :=
(br 95
(br 133
(u 5 7 0x49d0c1bd6749cac8cc5c8c8b4a6c9395859ad64b4f25295a3216a972ce4b37)
(br 77
(u 6 10 0x12c59b342d24958b042c64a1ee1a325588d6d21a2f726b0125901091c95a29d09266a251ab5039ab6574cc809ac919fef7468c50af014c91540415e6aafbdd02a3)
(br 149
(u 6 9 0x2762a67acc1c48d668b32c5822cc1dd8ab163a4ca098233e321269b93a3b1517b92c0c7293de6e6b4688912268bdc9b8934ab058aa3)
(u 7 11 0x525014943de4b4316a7f31460c64117afc0525998091afa8def2518a24ab59ac06460afb1cc3259b8cd1195a96649901465472308d3161a544cd808c1546323de4b3326a8c98a3fcde966b0fe9a8a33058a55d4f4de331b))))
(br 90
(br 128
(u 6 9 0x47b0c67acc619669d14b67a5ca58ca1ac7b22e9e26b4b838b6a3b4b8ca7ca791246e4e11b22e91d2e9f6d2971d8ca8c3fabe24f598c85e9d48b336824349fab7359b925336469b)
(br 103
(u 7 10 0x48d27091a4851d6c2a5474968891a7c414f62351d45a5d732b04ac8f4148d525066b0d10b49e0a57d35918afaa50b4d697250d69395749d4f8da5653d234ae2a85a662cc41a8c4ce968d871116b995a5e8f19)
(br 88
(u 5 7 0x10b3da3c41a7c225528ca8c8c826906a328f538688abfc68b2494c8e4a9b)
(u 7 9 0x12512b688c18c891146d192ccc1732b2be3366b0d18319448a0aa4913fc54495361229ba78752251e26ea7c94ff0b1726885152d4db44b99589592b458471ed376d2675f113358683aaa481484b8927b0a4425d234db464af7))))
(br 100
(u 7 9 0x7b3fc9304aa2cff12e7f54b0c3056218b2753c62962ff0b14b9fd529b20253cff638950ad3fa6d9a42c4368eff162859258a9fd52b30809827b97e7e46525045aa61a92cfc588ad368f6455674f3f8c518b0d22a99c948ac65fea3)
(br 130
(u 6 8 0x28c16c8d5cb344558ac708d5c86f62b042c4b951841ac59a14f58ce42ce173763c9451d2b42d6242c67d1d8319)
(br 140
(u 6 9 0x4cc84a310b4bac46196643859b3d4621d2128c4991e4f9feb1418ff4cca391b7fc550b23695a4e2e68ecf4baa445467d9c80d2d462669f33d062669f3fc2c4a3a3b3d2ec1)
(u 7 11 0xb32544f936f7152405662cc9f5cb3431d5a152cf4056627c248cfb3c344fc0582a30b13d89b49c909f3356092b2969596c2e53e679ac9b548bd146b9305ee0c7569a32b0589d48b54860a6c1ac9b3a916a9af8c19ac3421759548bd7bc965a97))))))

set_option maxHeartbeats 0 in
private theorem b15 : ClosedState 218 (0x40001002000c00000000000000000000000000, 0x2000000000000000000000205fff020008000000000000000000000) :=
(br 123
(br 104
(u 6 9 0xb10b125692af52e0cf4dac57e9d02464a9bb5892a6c7bad8ad24eb118a7e8f99aafe56a324a45aa42142c50b7d248be48434934b10b69d9284ba249392e5b14e26a52449a444a1516b5)
(br 88
(u 6 8 0x31c63a92ad07563b145f92b4f8649d4cd5492b17f0b63cc41b58e2f455b1d5a0ab3bb1ce22a455b1d2b2504ba6c31ce2bdabeab548ab3258b0d)
(br 84
(u 6 10 0x41c9715627f0d649dc931073258a184c90ab3b9c61b410c98688a98b25b881c4c9869d48b17a5592f25b0a44928cf2b6afa5e1a56c844b8c5558710773aa543a916c509338ab59331)
(u 7 9 0x56cc43b9263150da0856d2451e17250977ec364231418546bf17e55b1e629902d4e3414861a29c62aac31c8238ab662c912a17e95928bd628ab1f2bf568435fa4dafcc5518932f439ce44ac66b5c558e08d8ac356a91))))
(br 99
(br 133
(u 7 11 0x28f274dc4a8935995a49c4b8b17dd1c58cdd1f6f0ba22d924983dc144868eac9741dd2e2db24934788b1162acb649e7c51e426b37d7c5855a689492b4d1928c10cd2511537a2e332f15a28f25589661dd5608d92d1c99cdd26bf)
(br 98
(u 6 8 0x919ec82a2c24f474560a1155192458c957f2b1064d49fc8cff5189130516fb0e2989311c5521dc6924da21132324c24cdb251d562ab)
(br 138
(u 6 9 0x166a932c3416277162939283b889a0df6a9869c43892249d1958ab489ac219a1f77ba0aa419b5ba098335868b122e32504bad1e6289)
(u 6 10 0x24a7124a3ec23e7f2b388ff2724b190ee66895c34ea4ae4aa923225c4aceaa9538a9335624849d156b15e8972a49d0979299ab149ccc3eec256d133eda21d4ab3ecfd4d61b29))))
(br 96
(br 81
(u 7 11 0x234ca44c34c519ed12b667a8e0c54fd6d4708362912cfa586295d470734d9064351344b3e7e34441b149521aada6e7d93795a26665b0fe246c5ad8b112341b168e7707713e8918a955f8548ea894b8892551a93)
(u 7 10 0x9b27c6496aa710b598cd4d8988d69f30c4fa4c249f266a6e667f10d3162a6788d32468ad64e1f6a91154dad42d4c9ab926a799a2c38a1a117192530d448cf6892a4ac95464d1939314352908986c544190d4488368b3e7e29c711625389b29ce30d0bd8c8a90b635a7c8b86a24d10b12d8a75ea566697))
(br 90
(u 7 9 0x2a4858a95896c09732af5631912224248aa4d2ad1624a451c56961fccf0226da9754ac67e1234b224a7242cf0b6d0552b199c345188b2c469948970972da745192eb199859c9e1625c4294b4ad5b2da8c448a925cb62250a14f4734a2d9ed1)
(u 7 9 0x1d4f90753e6667f19e7c889254ea97098c2e4e9f867b0cbd316668b04ba9d865fa522fd9e28f310d15583ab25533f62a8c42e6228cbd4c842d2aab2cc8aa16ad64885a5451ab44c512bd0c925cfe51acd5225cb30e212e6554c3410a655e899a5d5225e1a89097598974fab562cd)))))

set_option maxHeartbeats 0 in
private theorem b16 : ClosedState 218 (0x1002000c00400000000000000000000000, 0x2000000000000000040000205fff020008000000000000000000000) :=
(br 90
(br 128
(br 154
(u 6 7 0x2044689b3eb04248f72c84d9fc6b3ea4426dee1b49a2fc899acca9918e0fb4993845c9cc789846a5d7e13b4b48c93cddee89)
(br 146
(u 5 8 0x7dacac42ca642fa91266c2266a21372f46ca9c9eb38f07d58885d2d224fd3365)
(br 142
(u 6 8 0x7fa46892474107d4bad60fb8d089129636d91d24224da8689be3cca2c4fa4dd212a2909f50dba9334bc58c9edb59)
(u 6 10 0xcb4105d2b66f979395064f650a4d665e4bc4fd1327a09279cdb44c8a8db51a45c9b84dd137da0c6c4bca3cdefb217e81be831b485234dc344347d4896222e9fd0451e4e1676591d251315))))
(br 104
(u 6 11 0x136971358c94b9295b20c4dc96ca09a83ab8448754ba6d6212eb153ccc60a3693c2c22d3e20a8b5391b0d68b26e9fa66834bb3c4292e29d1648c4952e93cdd36f7)
(u 7 9 0x63c7bd947b9d42dc5410491d2536b10993059e2cb25117a3d356222aa7136b13e87e8a78992b82b048d8ab638278c7534ad2eb144c642462a2a2cf3dc29b474ce32b13284dc5491136b13e844d823ed2315182cf26e4ae82f7232548fb4dac5130d)))
(br 99
(br 140
(u 6 8 0x44d566d2744053e4154e9911220c9753b04558f22acd689a42a909d4784bd1cf212f1b4195649526b1)
(br 125
(u 5 7 0x1633315a235131542c2a461a092258b142c49adf4a24d458da4ca11b49dfa892c68301)
(u 7 11 0x4a95a910a2328f2b1061be8fd328f246a24548565f224a4c5d1526f44d042c4f62c491558589ec58a4c4e512ab9bafc468bf4187f18a4f962bf234f6162c522a48a3444aa5572321642d2a131a3c2d5a0c3310f2b115a4fa458b05)))
(br 96
(br 140
(u 6 8 0x4bcd68b1134151b270a7a0d3e0ea835383311a753f837bec89a0a8d29e97a0d171b135998a0a25fa202fd3590142c5d2026b90a0a18c16c7f44dad6297)
(u 6 8 0x46cfe2029b7ba7c689339889b1375f22b358685126a65236029713f4487bd153168c1429c406da9b0df27398415129f29d1619a890cd12536b11faa71124aa7d2efb))
(br 102
(u 7 12 0x832c536fb2fc44e4f0544cc4415624ac944c8cf04dccd9efb2ad522a43ecca25e829b58c3439858aadee2ad1610293152cf26240a2431a16b14bae41268d5589b032a6d2efb2ad6226c1373fa6a3459afc1369758bed1301)
(u 6 8 0x992445fb444d91a13646a25562ad7f01028a6c8d91a0b2518aa08a0a632f117137d8989022e642cf8c89712b5ca4a2e4899b87eb1443522b9a0aadeea9)))))

set_option maxHeartbeats 0 in
private theorem b17 : ClosedState 218 (0x1002000c00000000000000000000000000, 0x2000000000000000040000205fff020408000000000000000000000) :=
(br 73
(br 171
(br 99
(u 6 9 0x27d1b2b037b154e58c1426f2b358fe2a4dec925624917190a0a6ef9358f7334628ee3364f4f0c20e297908974cc5b35cbcdeab1071aeb60c551962493365618a8cafa456a24918af933556bf)
(br 102
(u 7 9 0x4d48abe45554956890d547bd2573131525989aca52a4144a5933556854a8c8aa5c4860a8b5ccc4326430107dcfd2e7b87f12e55992a9518455f73f27c7da2e670d146146b94b87e91b3f2f8b312eb9679054f8470fc9f16c27d729728d7f2b)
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
(br 90
(u 6 10 0x1f48905550321458cf5988154ae446d9e48d358a8a733cb19992f7bc3413544c35162471b2053e0fd26a6448e7e8da4e8959c044d48db68258de4d234589f69a3dc9a902acc04909f689b3dfad1)
(u 6 10 0xcf15617d7ec520a13ec55589f43491b457ef7067b15f61720fd3a9458aab7baa426cf91d52e0b186c6c59a349090d99a5e322a489a9c4bac5f62c45997d7ec1055c9d62cd)))
(br 123
(u 5 7 0xc531ccd12e44aa452e2628f5550656bf062a8e57050ad2ad8e0ac731829751863aad5323)
(br 99
(u 6 11 0xe64b9c47f18f86aa410d548ab56d05194488ca241bab47d58c545f9661277dc6562264b155c04569522fd461446b25e35d6c1767e46ed612c6fa8d1d56c5105af8b12ccab5fa4e46c59c665f0b)
(u 6 10 0x2e9fec519e19efb62aa4297014b94b25f1b0a98da3451d9e1674b80a2a978c889b3cb10b64052ea37d8589671b20262a8d7ec120a1fc82ac62a1f65fc6d9e2fe02cd)))))

set_option maxHeartbeats 0 in
private theorem b18 : ClosedState 218 (0x1002000400808000000000000000000000, 0x2000000000000000000000005fff820000000000000000000000000) :=
(br 128
(br 89
(u 7 11 0x24c4650e9514d1c8a20e379104491a6aa176414ae4609317a5a344354a11e7f24d5a2423fc1c2ee47170bb298de1a4835b4c32f46b244091a23446966720579592e461e485b2a61499391ff213f57699)
(br 134
(br 149
(u 5 8 0x4fd935f28e9fc8c69891122651e4c962921102c946d2c1ec97438469b59341)
(u 7 10 0x2bf3b52c63cbca5c5c2f99a9dcfc253337b855e2b410c78dc8c43d2e5e46c439934b8bd3c8d9764ec9da378b1d8629a73b2ec97c6ca622e7b18b3b1338b92397c6d0767276263137b8a5d1cf7236a59fe2e237230fda6d054b9791b11b2ee46a58c9a0cbc3fc5e7f73))
(br 98
(u 6 9 0x123171ee192ab26e0e0bea8cd62e6d1fa0f479505222331d60a543f5620713dc8d4148b1c22a9191d28da48d50522bd)
(br 152
(u 7 10 0x23c5926a46e9b7307f3295a1a8b3570cd3f4ca264c14693501beaf237bbf6561ff5d04697ebb355362e9519a568aecd44cbf4d342cda0ab0a8d45955d814eb1cb4832df56923696172264cb7d5a44c9228d9188bd3682bd)
(u 7 13 0x475822f51d4cc64d31239593a5dbf45e945536068d0bb46ece669078189563967176669031724626b4f2675b335678b8952060f031823f532c72cd5466a7609ac1ef6631dc4ecb63dd9d3f5e8f707e43a5f078192342d8e0fe4edf5673362e04b81a769d12a41d7a63a4e568f)))))
(br 134
(br 88
(u 7 12 0x651227d2828ca540f740d0cc534cca18214cdb474a86518a7ba8e95bf92c546621944c66695698414c58a2feac9f40ed59a3a563261132488d332821d063da458a17655d1d2a771333183ca449524da628e77255fa1b536b9)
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
(u 7 11 0x369c442cc229cbb3898a8d10229cc530ab445d078198e9d09aa88c22ad3a20eb2a542b4c24eaa2b35d84ad672f131b293aa8c5e1629e5aa04409f48189d639c62a9922a2f54e204955dae44a830a5459d1d7625a952864d22e618583eacc29b3b3eb1e2a26a96a347e95996a558ac1))
(br 131
(br 98
(u 5 8 0x24af9093294e2b30b6a1d2a176559c44aacd1ac112d4a97ab10c34a98e5e49d16d7a91)
(br 92
(u 5 6 0x5ea9c48d36b11034082dca52a4d4d35ea4c45c91c0d0226c94b4d2abb)
(br 86
(u 6 11 0x26b511313f896d5686274204fe38da430a366ac90f65d8e22ed1a184631fc1ecbb3f8592cce3692366a4a5156992504b40d241fcbe53cc42ed6671a8a640fe46c56921767f176d32366291)
(u 6 10 0x2f4bf98431e528aa346993634cc22451a2a281252f91a607e98ca4f79ab1c26576b338c9412d6212258b4d35928132615d93a58d1c48a9a3093a34d633319a5a4962d33534cc226ac146ca66295))))
(br 98
(u 6 8 0x4c498acc5e86163ac422e634688d5981f5568d638a2a342f8c79dd74b4946fd2172d4ab0445d7a24d8e91)
(br 123
(u 6 9 0x2c405938d0ec2aaab447a8648e923e6aab929651c15edea3de51e3e6aa31e87250614a49d7c8859567d63899126b126a2c6aaa0e14469623e53a81147958cd8ba6d2b31)
(u 6 12 0xcd1f66256c2c46c42df2bca6242d673fa3915ab9152de4c67e96c2d8f2f0874a8f93b9663f5621674794c3c52d7652e522ab3f52e1717)))))))

set_option maxHeartbeats 0 in
private theorem b19 : ClosedState 218 (0x1202000400800000000000000000000000, 0x2000000000000000000000005fff820008000000000000000000000) :=
(br 128
(br 155
(br 134
(u 5 10 0xab2d49b09191afea591a4dd4491a52c50b12269a6084f9849591b4c4fe4a616565455758e4735)
(br 154
(u 5 9 0x2b4bd1229d121be848efa8d274d7552a258d555e64a246768f09d26d8248b144496ab3)
(u 7 12 0x176a541cb3bea34466b2ae8a52cc8cc1efa9d2822956723cc52cefaad20e9188152864ab69729523b38d3aa967216912a225ef2b3af426e46d34785ec2d6613a9b2941849591a458b25085a94a3b38d3304c92449190b14b1944d9d5535866af4d3216914789b1763f9371942d674d)))
(br 131
(u 7 11 0x4d53316626b234cd2f35d2c6099a4cd8eab2662665fbbac64cd0ebb2b697855d1b35918b916faaa36669b14131462b4e3a18f514966b2b1559293622abba88c12ed8a48d4b0b5476af559a91d11da58476d65b23a6bb3ad4b3aee333b)
(br 139
(u 6 8 0x4bcb326ac526b5514d918a2cce324e533aad9c5065e0c75118a5f9ad3c948295866b2ecba9557ba6e662ec5dd444d8c73597e6b5b)
(br 151
(u 5 7 0x9b91d24a5c9424693ab98f2b0c5ab88db158f4f0c74992ea0863b164767)
(u 7 12 0x19ab39dc8721a9724a23b4f0aaa6e3b5b9992524ac524ad314b5564a34cbb1ac9b8ed3c928812563b5b9d89b2c618a6b9d97767167519350919dd7cd318ab3a8cd62bf3b5d862d5c3151b5f4dd6e464ec4d69f4b0c986d04b396747847525bb9cc2293a9b62c8e56f7)))))
(br 134
(br 123
(u 7 10 0x4dca45ad562d6964b5773f0d65598b5ed373326a52e9a908b1aed4b26e53370bbb4c9ba6e5234c90a6e9ba0941324911552f99ac19acac4aef2909922349fa0f914a921a494b29ea1cb5559289b14f4ad9e8ab4d72534afc1e6f3b)
(br 155
(u 6 11 0x276a530b1c9aa764642efabb498f232472130aeca0a9b331a6628c5aac43aee2ba954dcac648d341d7730cec5dc969d90f4b498546ee4ddcd4314364ab3630c64de6cbc959324838b4ed7729)
(br 131
(u 7 10 0x33c9f97b2ad4b97a5633c4d56a20d8e939dc542878b5ed3650c50ecea8d06562872d505559dca455a766686b26d6a276930beab11a5ca6d833327e4bc4a97329546864a48cc55519d8a8a9b8b2aabba1c464a635cec5ca6e66bb)
(u 7 9 0x13531459e769589db1ccf2eea226cbb0d6ab8c7a7949496cf3b8a8c74ac4dd0e66ff26a628b16984dd9d43998c5256b3b4c638bb2eeb3a4d2f43948c118224d2225cc7bf849b0422492b1b6a0c488412e28958c9460967a0ae62b2f))))
(br 140
(br 155
(u 6 9 0x14317d5068aa6a35775116d2f646a0a4a9684dc8e0b331599284ed135996951276b1a28c19a8ac94ab13069b0b)
(br 131
(u 6 9 0x162609762aeb52ecc5adaa217158c95358acec5593b11a6b26d6a13bbecd49dcb58221c4e84946a6cb3ced7733)
(u 7 10 0x56d8f234ec63851656274305277d9db1eb6c5035ceece95aa22ce872eeaba5eb6cf14f9ca6a18f5b283679180d76fad8bb1ae9ec72864d6b7570c791a4b679dc544b53585860a8b670c7359365dd6e6717)))
(br 131
(br 98
(u 6 9 0xa52fa2fcb4a891b3529626f519a8d32561cd56c7122bba2c8c30561ad8399c45fb6c54ad8e2155bf92d694ac742c5a60abbbac7451273b6384fa457725)
(br 146
(u 6 9 0x3dcd65dd9c7bd545daee31c4dec6bb46d443dd869dcd49b897d8e965da56d31a64a5155a8478fb7924767555ee166712c491266a8a05769b)
(u 6 10 0x162f708ed45154c889455222c6d35888119e998909847194a64c9aaab45d830ad27fa18a1c848ba47452872d46b444d891a357611f2369929127615262a2469b11ea1b4e3a23d4311ea1d266ab9)))
(br 146
(u 7 10 0x2dd9c97216a5cdc4bd67438a1cbcff4b88f2ccc59baec50cc54892b294919b8c57fb1c4eebe48d36858b509b5a90b57d4a4e9aeaa1266d544aa9374eecf0b4782356a0d6a54ea4cbb2b2275fe9ba182b28352a742457a1232d5290b46a8d8af7)
(u 5 7 0x11b2912f1d4b44da16b5049b15fe3150b9bb1c42e42145b6a6c4d8aba6f4551b1646f7))))))

set_option maxHeartbeats 0 in
private theorem b20 : ClosedState 218 (0x1002000400c00000000000000000000000, 0x2000000000000000000000205fff820008000000000000000000000) :=
(br 105
(br 128
(u 7 10 0x4ac908950d75b9184516d2195bdc29b314d646292fb9997b27c339ee28cef679dbfc4d66623e57071124e49ae049a41c9ac8ca6846d7d691bcc6d6257237ec5c06140a8c51936855c851ae4c310a9b4c86b24a8f26b311412e8ef0d4493911a5a88525e82fd12e1ea3d2337)
(br 134
(u 6 9 0x27c26d9e28c9b7bae427e66256f941c977ba441cd3e14b83cccf7455264d83d936f72eea1ccd2eb1)
(u 7 9 0xb51722566148ab43da56256974dac441d128582464aad2e59e13e9162883cac49925256b92552f4958bec98a424088aa4ccf5c81e5fe990fa9f147398fb1dcfa9326c4d895398fd2928ba566d5ca5d6319)))
(br 99
(u 6 8 0x2622c6a69ce028919a24c1554e62a8cfa9904f0fb36c5449984fa202fd112c51f71939ac4398ad406a222aaba18ad46913406160968f20c1dd629313f308e69c90b8aa8d8a91)
(br 102
(u 6 10 0x26225c1448d4bacc0c646cbc7f4bad602892622264a2d4a386a64468f7558404e6f719e25e3744a5d3610585a4d46b9)
(br 90
(br 128
(u 6 8 0x22a5919418d2e891025884eac697449cc27735429620d63f965322344bd2efb44a6c1c91221b1b3dcb291)
(u 6 9 0x3ee2a912c426e0e25df68909b236879f56319040c55320894d8593fc55220e63ed36891f5630d041a749748828e964f214973e853ccc4ba8ecf3990b1173989d2c52f33053cad254bbdd36d1))
(br 123
(u 7 10 0x48b14398a7618b14db443591e62c044787362862cb436951a498b2395826a6168de48f141488ae9cc9aa5a8524696ce5a2c5898c9a9a67a14679f3390aa4acc297283158697d19492a341fefa328992451b230c54d97222ac52ac9548d0602a3)
(u 6 8 0x13162a02c310142a6c4693a1746f4288505d429a53619f0f45ce6d10855388ca64b4a328580ae46783bd1d1721b3762859cb3412360291))))))

set_option maxHeartbeats 0 in
private theorem b21 : ClosedState 218 (0x1002000408800002000000000000000000, 0x2000000000000000000000205fff820408000000000000000000000) :=
(br 157
(br 134
(u 6 9 0x2c51922ac50b1a18b1699514de3229452962d34672a610732454e2be7f464c5528d30e6c546562771158c8c1698bb1227362a8c185920da30a95a21cc519f430a9582484c915d94cdd228d)
(br 140
(u 6 9 0x1b566475624ea1c29d82589cc6096216469185a222a9d53426cb4e2a525692a6a226929dca3236fa1de3a2ed0b4569a7d)
(u 7 9 0x13591a528d11d39b150b0f73fce61c4369854a4c4859774331523250e62d2c5259434d4c20e75d071256464d55f92aed1546c1c308712357628e9fcc47bb466a4dcb7aeef717b61e633f8589d27f2d05da746db494646d758b13)))
(br 164
(br 70
(u 4 6 0x1678a9f2c11f22964ad11511ca2a4dd8a91)
(u 7 10 0x2d5768712e8a976a53341b58a388bb32a44389a64963225aa52461625e9bc750d6285909180994529c4951629b87397b16d24b0791b5322454e26439a25563e5253354a22686924488aa0848592cdb25589dc254e6668d1528c548830493191f266c4cfaa3))
(br 150
(u 6 9 0x31462b45190c1466570d3e4316268c96b2ee1b0f3342ed15b48ee0961b4eeb11c54a668c918ad106d3bac4e64c468d0d0d3152325)
(br 178
(br 134
(u 6 9 0x2587ea946b69236959dc4c9222265b44a8c4868e4bd3f8d929494cd959349587383a7e2ae1f6b1121dd6219a3e92c874c92351)
(u 6 10 0x29c490da4e891a447346c943fd223984eda4962a3253084916b98c3c4ce9a9fc951b07216b590b929056888d9770f62c4c539214ac92162ff13aa6cbe4a51d3587c6424b5d368497e99b01))
(u 6 11 0x1cc62c1c95c643693b011a2329192ad130d12b688c50e6fd8092125f2b8c91b29e53cbba9e73c99554e6faa8cae1a492463151b8988aaad1b86be41326186a02cd)))))

set_option maxHeartbeats 0 in
private theorem b22 : ClosedState 218 (0x1002000400800002000000000000000000, 0x2000000000000000000000205fff828408000000000000000000000) :=
(br 123
(br 134
(br 157
(u 6 9 0x182a314628ea2a19fc25ee23f9711fc95518246e2532557627c9bcd490d7d828d16a5554160a6c2564a59c379097387a665e5212de5b4de56d3)
(u 7 11 0xa8c86d658e97071379885f496431324b3326644d29495332d833687296493f4ce43651370d2609ac8996e961dd560e65ad7b2fb0494a26cd4dd5c8794f999414d62652d6b9bcb44d9a6908a0bf592504a7cd47ed1e5a34c7e98f69ca47e937470cd6489b9bcd6af2b))
(br 104
(u 7 9 0xaa8a4cd6ce9bc8c1c413ece4fa3647071233b93e27723bc92313f3ba185f3e42369a13a8d96cee63131762356a0f3551234b1364c61627e9b246872d09b7f9434c5233b4ec947e91a04346a147ea5d6a23442c2c2fbf5464d4a2a96aad94859559acec5be8a4acb53b2b)
(u 7 10 0x4ea6c26e7ebb09b4e9a72b136958c19aa7c2e52d11b3591a424d4d392be44e9821dc4c6773f5d8c10c226f0b9ca8c7eb365613b5dd0c7ecad354f89aab47eae4aac949c9766693b317cc4c2ecbe929319d855dfb319589ba6c69cec609233515759cd65066247cad3f01)))
(br 75
(br 134
(br 157
(u 6 10 0x3049b89baecb5a88bba19fc244a63f87fa88824dd43041a5d455f5a92b1724150c35d7d828d19e999812962a4cd155a851eceb94dd771909f9792913e3bc066ed3)
(br 171
(u 5 8 0x7f8b61cc873fcd74b137c5c6c1369218d725392f80bec6992f26e9797f161fa69cbeef2b)
(u 7 11 0x24b0726f291a24dd3f3314b4fcee5993395d1ca594b2ee8e25e9fddc59d1df634c2ce4a5caee0e464d3b384a5834b3ec5caee8614b34e5f773fe576505f9787ec6e6e27e99976a5cbeee04f5dc1ec62c6bb1774fd2dff49)))
(br 104
(u 6 8 0x14a2953a09b3b17d1a4a4fac1099c64c64fcb33f8fb4ac32c05fa19e949a51ab5065439723f48d489492925f4ecfabb)
(u 6 9 0x2ed73190d7010bb5c8b98c85dae5f63fc359f73b80cd44bd073fdf68c8ab9acb3bee032b06327e524949f93e31ae5f6f915a9281c50e3eaee0e15a871495d9f632036a256a8733602b3)))
(br 93
(br 131
(br 157
(u 6 7 0x254f93444cc4fb398c2369699a1e9f11927949434fe1fe9687acc456a20ae8d62868a44244ae8d2e66b3f)
(u 7 11 0x34421a9093d2a13da36729699a1e9f16f43e8ea187d21e96b326a628c5b19211f7254d8a3c953189cfc59ade24413743b393e732869ba6679278fe2a2afada9b9fd244cd0f4f88cc9443c3d661f292a6e7f2d))
(br 155
(u 6 9 0x254d11a2434d196cfc60a7c2f99a5a48da490d1ecff9dacc07f31a7f0d4a93f688ff4ec2599f4959a1c28f0d878b348448b446897527c367610d278ff1b42c48e1b5110d48c069277)
(u 7 12 0x525634ee7f2f057a7c3c0ff0d3ed8f1dc3facca19f73f978f944cb6c361e09b9fcbc86c3c4be7f4908cdbd3f979ff3bb3a1c3ed0d1f63161e9525ed19f82fc3c239fd6612b0f10f27d9c1370d4a9494b5a221a9587cfc1f67fb788d93dfeb32b91b27f132432f21a968899fa46c36ea62c3cef47)))
(br 105
(u 7 9 0x9bc04b3c1c43a6e13cc98bf5783cac7da029093795a7c29e36878a797852d9d2b83be49d9578790f2575710f58d9d0e253572770f538525024a52b6716fb2aaf2b838cf12b27eaf330b48c17ccaeae2549f256779dca452c7f13e764ac9f0c22b59a77abc066f0d)
(br 81
(u 6 9 0x12b2c68990d87cfc304fd5c8a4bf52266cdc216817c9a24adfa13c3e4fa63296464c5abcad82a710fa394b5266e3f415797c362b1926ec5609353f47cc2d9a77)
(u 7 11 0x4344fd372b831c350e52c9aa160ec1077ab877a384fa9d6a13e29da2ff13e9d89fd1ca7a492b3e49f2563b8d2b6c36af2f6090d1624f9f2b5879cc0733bcbc67d1c59cde362cc58c361e18c435f246da33f26e87acd6a12986c3d9a7f))))))

set_option maxHeartbeats 0 in
private theorem b23 : ClosedState 218 (0x1002000400800000040000000000000000, 0x2000000000000000000000205fff820408002000000000000000000) :=
(br 157
(br 134
(u 7 11 0x4048d82da0cb3879191ecb326d2ec10c626aa8b3ca74693627e812ccfeb514a409fe29e1e0cf4fca46794f019bb4c4d47b26d821a28d5a84f9ec9b0b72b698d331440a6c26aa5315a2691a27f25546f71024f96614f0f3b8810b6439dc4cece9f2ce7213e911464f9ecff18a4fa9da2bb)
(br 104
(u 7 9 0x7f0f64d966970cf2c69a2f24d5565ab529a06b26a356a19e46a94c303746a6d3a48c9a9359898b1311a4d65a2473542cc5aecad46f714e46489a0f354683dc4c9d18aaaa36ba19313464465fe9d2323289a8da689ac3c59a63134665abb)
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
(u 7 10 0x2644dae44093e11aa527d06405661eed14dad49587f8d96621f4b4ac3fc6cf63350f55899a5c398ff1b11a5cbdd36c1162808b14a8ee14a9114ec12b2bf8ee67ac53ed314e808b96999a12a9b2ac9bcadeea3)
(br 104
(u 6 9 0x12b418a54d92344c9692d9c935aecad46f70a7999ee136973dc4b9ee33b3899a5c23536f746cbe1ecb387b0429aa53587e91aa73d852b3d661fc8d519013dd36b5)
(u 7 10 0x1192a2668b23366234ca335c048c8a31647ecc6022671911b1eece66c062e34c699ee3df265f0a7608fd699476733656951ee628c589915182c58c846c699eece590a34a88e59ccd2ccc469946c580a7c45582628c58c83f59a9728e02b3)))
(br 104
(u 7 9 0x22f470fd519135dcfc60864a1d77332f2194c598a1af7062a8dee146f7be924174c12d6664bd375bc4fccc89b273f5d97b4ac62a6286df445d13b892aade4dee5f1193d8b57da161922750273081a7a1d770f)
(u 7 10 0x30864bde267da542fb2b183354f860aed66c51829581dd825da564234c5f5f4a7ab70f8bc642068212a254c240aee621852990933124699395b5765f1770f489471a65b5765f1214cd76cd2522f329a78439fc8d3168f0f60839b4c6997c1fa774498b7d176176957dc3d630d)))))

set_option maxHeartbeats 0 in
private theorem b24 : ClosedState 218 (0x1002000400800000000800000000000000, 0x2000000000000000000000205fff820408002040000000000000000) :=
(br 157
(br 93
(br 134
(u 6 11 0x9f21d72589f428cf64390f4fa244f962952322a30f69856b34fe812320f27f466922258aa505cdd61e3c9828d0ae3dd435451a6998a91)
(u 6 9 0x4695f3153a9115f243677b8d14866e4865f010a63d846bde8629a529fc5269a15d4957cfa8d9a8a783da8ebef712fbbabf3f85c4c18f37a483dcdc85a8f0f9a853cbca3aeb0f4de4319))
(br 123
(u 6 9 0x315069d0d3908d1918c534c9595c0416e861314ea0c574c28aa8e1628629aa52b662830c23f87331a8e6b1319a26a836089f162ff0962dcada6256358ff350612d8f6d315d308e68ab15470d)
(u 7 9 0x4653f0e63fc6c6791928f0d419670f0fe1ff158c8529847362a8c33d0b89a1a42e02cd0a733d3e7c84a66ea713e53b3e1ad31a61a6b126e97a9e520d653c652f0ff3f8a83eeba7328e56ca787a5f3927e4be1a8cc558a0894094aa3058cfdf68c9ee16c7)))
(br 164
(br 93
(br 72
(u 6 9 0x12397a2e45d3f23b37b18ad13e8da7c043465efb24652c2290f4f50e2e978314922fd1c2fc045c62e91d466f0d10b235021628097e6f13)
(u 7 10 0x25c4f9468112eb10589e51e4bab4268cd2e8790498cb04fa25ca705d559133da8c5ca7caa8919a27c813c8a327cb160a54449a20ce4bbf5720ceab0e69f60a3408d466028910d40ae463ac4aa4042c47227e0d153c88697ccd3e582a5))
(br 123
(u 5 7 0x14b8b8ff918ff95c0452e2f0d046aad82669151cd4713)
(u 7 12 0x44cd113301091278e6c5101a588cc0439a7ea5b154618a4f14e8b956519cc2037d7fa5c25c730934f20313be9f27f8db0480b347f886c066e14b8ac348d9512464933697018bb4c3987b12d2e1ccada8f396292b18b1b4fc19b4f8dcdc466724b99b2f8084654b1b18a3fcfe2a4bc44e2a4bcfe16c7)))
(br 93
(u 6 9 0xa78e75f314979475dca3d3e1efb16390a2f1910e488954dc4aa6f8b2083052a7321ed0a1c912b83de9f0f62c348798b2088733458a44ae34525336bf13)
(u 7 11 0x21ec542ca582fb15463147da5e1ec110f89a1acd07a43ce61c4fd4641ceba1ae72c5a382ab4787bee523121bcfe2a043d1df68cc3c7da273f85b1c4c9175887cc3df686b4c494d11fa45c68d7e17318994b062a9546668d348cae1af7))))

set_option maxHeartbeats 0 in
private theorem b25 : ClosedState 218 (0x1002000400800000000000000000000000, 0x2000000000000000000000205fff820408002040800000000000000) :=
(br 150
(br 45
(br 104
(u 7 10 0x9c92ea587862c5c4dcdd46c1052ce473518cf4bad4398c59493985b1c0cf4192b4da953a136975a89512aae984731fa9751bdc7ba2e13e9d8389d1ec4a9950e4fd1722e45d37c193c5a8814edb53625492a7483a2f3325d22bb)
(br 134
(br 88
(u 5 8 0x25f153dc7e8bb4dd1c8a9ee4ae8f7f1195d895699844cd2e638c12ecc7a3bec2953e34d02cf)
(u 7 9 0xbb4ab241fb29908cd10ebb3087b9771540a64176653154a0cac54c861252a3aed2ac1032a7c94a557628c296667fa7d8a910f79893109b1fdee0aacd5da05321769527d221b44fb3c334ca268bb15066a04ca2e9474aaed8289))
(br 140
(u 6 11 0xc729245c1b5128a8c74edc50245e622ed650e29d90a641029d389491022e8db354482968ec522ebb4ab04184ad0c2959084bcdcff95830c3e2eb1)
(br 125
(u 6 8 0x3e458b1c32a1e898c734d0b92a240e2992c58ead0b163b1431e163058a21ec758892a1ef931d7695)
(u 7 9 0x57cd315f22b4334e62890a3cc57695090da4fe5566a245a6ad0bb4f9663058ec50c714a50d0b40cc5122ab35025aeca363c2d5a0ab28d8f0b149a1aaa29ac7a94c998bdd2a0c19aa7cb318258b1d8b13)))))
(br 104
(u 7 10 0x25c2c4cf136f74bad448829cf6315570f14f3b398b14bb1c45e96308cf3dd5d52ce60d733256cf0fd95bdd2ea30a7448a34692a25c9529d0e0b51cdb40f25ac9706b693ca74d88d1949520e92ccc8ba5d22bb)
(br 99
(u 6 10 0x9d913310737ba5242e262ba87ac5614c5f6ad26a909219dc64949ee276fb58c3428e72399762ec21d22589ce76c5)
(u 7 10 0x4348698c3dd124c5f621f198b826a89538d358ccc58912f786a04489070559861aa37b99a2249912b36ac40e6a595a45a641c838c60f6f7287079fc8483a27175da543f88cc2d2e3054621f4709fc2e6e8bc4c43cb51fe8f071214c92158c6576b3))))
(br 99
(u 7 12 0x21662d749a85dd144cca73d8bb46cd6463163b071314a451bde6a09123c96bb28e1628a5a48d9ad758b130aeab65285894d751d62bec948d35886128c544d3258d68d7b8c89e44e4c239a358b0d09723abb4c846a3abb688fb21aa6984979f7390baa3a5c3daed6319)
(br 89
(u 5 7 0xa32169721667ad485a02cd08cd1e0e20f993290115aa6c65fe26e6711e4c92b0721cf6bb)
(br 104
(u 6 7 0x25c5292b5d09b26a97528a523546c10a7398634fc67c749292b539070d4bad45351d2788d474c6bb)
(u 7 10 0x30499ac460b3d010c26791a4e49751bdc8690d59c9e314ad1eea32d67e3de562b4275077bc944adef0d40862bdcfb1ee4957707182628a52d4a37bc34c6f910126a62c35462249d668b989f7b2423de1b67157aca6e48d0d7bcada609e31c1c4c6028cc857695)))))

set_option maxHeartbeats 0 in
private theorem b26 : ClosedState 218 (0x1802000600000000000000000000000000, 0x2000000000000000000000005fff820800000000000000000000000) :=
(br 98
(br 87
(u 6 8 0x324648ab388c91c696791f20f74b54a1c1850e07538d0499a8f315485b14a711768748a544da56b98a5c36622072d2f68eb1)
(br 94
(u 5 7 0x1629b048bdcb14db3c45956c715298a020f2ad2a5228f)
(br 129
(u 4 6 0x2ac1ac5f55b1ccf1ee9795138a02295228f)
(u 7 10 0x2ac4d7024d6aa94a9c5758e575f23049118eb1868868f9a5a1c53a5429e1ab1aba4c4785892f4aa9e2e13653ac43dd2207aa758a2c47842ac4c10d29153a561a156953dc4561ab16391731c8791e63a545398eb112b4d4d231ceef7252a088b9aa2e2b2cf95a1d532d))))
(br 92
(br 87
(u 7 9 0x334a3c845e9214a83ccbe2a2429594a4c909214da9c33498a1b214d87d4c50d95b3c5e88e29abd988fa4a426d033386ac4978cd7c98d0ee2e25e918192f2450f12a0ed033386829d9c8ba06318d40f34381a66a593e42bb)
(br 94
(u 5 8 0x1011654dbdc8092f23dee0fcff58a5c11ea94983a8ee22c6f6b134595ee66a3d36cf)
(br 129
(u 6 7 0x86cbc17e86242f786a5c14c875d90d49b3c5d8cfa586d2d59a26ccf53dee156f733c5a922bb978bb1772f1265db3e428f)
(u 7 10 0x3fc4854f5da3cb694b9ba56cf19e41917436da11e21edabb0b9a1e5e26d9acf21af713386ac692850fa4852a1f5f224497c8445cce1a10633c6b210a7458f7b69070dab813c3545c8456a3aa93e44cece50cfb45c369293))))
(br 86
(br 88
(u 6 10 0x91a9e7f3fccf18e4ac238d72145c9489e4a4d30d3bcb4930c73f99f03048a6d9e1228b6381f88ba1bfd2ebd)
(br 128
(u 6 9 0x7bb1c9319a6392aaf121488cfb38679ac48de4a0d9cfa53c7f24266abe862469bbdc2d6bf212247ba429147c0c9192a235ee4488d50522bd)
(br 72
(u 6 9 0x999ae424b5ef79030c859e185760774747349177037bd44679712d429b25b8cb5ee89206988694b61b29)
(u 7 12 0x46515149184359c6075112b411ee66cc48c9252325f559a4e34ea19e292815dc0ea215f8b104579c6532112d40c938a8af5392d40deec917666949262204611d52990cb467c0ce625aa761894c847114e2f59e814d8a70cd4db3c28ea5a664f90aed5ea9))))
(u 6 9 0x10d21a87254b1a4a145a96293087d652a4356213345c365f2d29e6790a484c749892a3a58a555f01))))

set_option maxHeartbeats 0 in
private theorem b27 : ClosedState 218 (0x1822000400200000000000000000000000, 0x2000000000000000000000005fffa20800000000000000000000000) :=
(br 94
(u 5 8 0x4da33470cf979624aab499a5ea73144668e11b3347808d8f3eccd3e4659ed1)
(br 150
(u 7 10 0x12914ba4838c35259fc545ed529aa334709752d2a0ef0d97a9c434f92973f439353e4d24c49fa44b64a42c61a7cd1ceead0914389fa593513f0d97b1409f32a56b233c9fa592f6184a549aca544b93f2f488b693ca590fac93343cb59799451e5eaca450ed1)
(u 6 10 0x25d3f3386ae45c8b19292ab32464ce3293b44b686927d4e16c6361cb4a8a5adb46959927688a93e45a92f99c3493a3ad128a5aacd262c4afa5ea724e8eb44ef49)))

set_option maxHeartbeats 0 in
private theorem b28 : ClosedState 218 (0x1802000400200000000000000000000000, 0x2000000000000000000000025fffa20800000000000000000000000) :=
(br 135
(br 98
(u 7 10 0x2da2a682b2abcbd12a7ba272d0c124565578915e95d4fc97c344c627359d93514a871829512268bdc9f94f3de6b1396a3496893638a0cec48cb448af51e282a92455e7915d3448d2769d9a94b24c38922af8683bc353f44c2d677868a768bde5ac9)
(br 104
(u 7 11 0x14f3526b5d25229e330d18d9a935aea3a690f2435925144a6267bcd51a7708f2a4ad29cd229d0a23c4796c4794e85156469dce613e5b262a191e6913b49d2e77488a394764dec51e1b1949caca9eaacd44d5ee1a477a3d0d0f2d23251d1a49c7f23522233452f2256ca44cd4fabd)
(br 92
(u 6 8 0x21a710f2a9059b2479389521d490d443b836b6ca51b731f2112a8a53319a94d1235156c54d761b3b)
(u 7 10 0x2827911a3cdcc4c66a4d49a9dd8e29a8d555f2162469413c9de1b3b08f9f98e1ef317c844963438688d2a52903b1aed622c77a1d1ca1a335b90cb44b91a23c90c650d3caf49d91324e9acee52135a5c943cabc53ceea20979ab344d6767d25a1a49b93e7687087648f2494b2c4c306da9546abe8eb3))))
(br 90
(br 104
(u 7 11 0x2354d29a86853a351d2b4d33b08f46823d72a90f747a34239fe762a43e9fc1a5661cd1e8da4a4c9b88f9188f5c84dd1b4349d193e847cdd0f031224647f13e4ba34fabd21a22e8649d1e15b2144ce6206449aca7252b31262da3d0f2d)
(br 92
(u 6 7 0x23d02d0d256d21a8088d408536428db28a09049108fa5a069293038cbd2e48d9e19b872329b93c7b99b6d4f87b464b6c8c4849eb6d051f03)
(u 6 9 0x4090338832c846690a819c61a2a2412043490a819c63210e990d68980acc409220fe47a044a642699688b2cd26404a094180cbc48a02f704da3c809fd325490148c8606ad)))
(br 100
(br 89
(u 6 8 0x9da5a8f11aaf08d528fa66b1c47a0612b47969510fa5cd1c5cd6546c055f210a53085718c933b8919f4cd9384ba6e91cbc96c842bef690d2d1a7f)
(u 7 10 0x10d9d84ce1a8111af95784365e970eeaf81ae41fc296af86a44ee0c293ccc9287786a455221b3b40c3f89d435232d4ab1408f468489de1aa929a4bc7f3ba9c29a913ba767625e060ee5389f2f13a5397c7f09d29ce64389d48a3e5ad1))
(br 85
(br 98
(u 5 7 0x1dd8254abc1f5a2bd1ee4de5f0312aa0a624c55221d8213e7321da32d)
(u 7 10 0xee4c42ac6440d3f639c4be091939548d4781a58e3bcb41ac5f63c0c23d22bd3fab413e5b68a909de9217c1a897d0519b6a3e062a4a68e38711b6d24a1dee72306ab6c655eb907f5e88f8189f23e4624c47c0c154fabd8c8a1a2c5f09147d1c0b6339a919b486190f2f46cce5ad1))
(br 75
(br 140
(u 7 10 0x10e31cbd4c8868fc97d0d62ad25e2427129c21ce2b1a89211fe57b043fac68e2c6a1e2cb1cec57d2e02b3086a389561827e027713b473e83fe8e80acd0ed112a15f4ba28ad28f0d9989340c56d1468a1642b9)
(u 7 12 0x2f4809473e53250d62254406823c91abd2be578a7979dd22ad071234fa0d69f48b443b847cd6b62e6afa188d15e488b6814dae424f6125e7780a8e15f6f3fd2fa8acca18c78a87f4d490d0e8e0f798a4299286b1090cc50d2f92792a455a11e9d24e87129568954fa45a32d))
(br 145
(br 87
(u 5 6 0x1dcb9a4ab90913bb1445877258f73d897dbcc6a7113a28c13f9432df471015ed2e42b3)
(u 7 9 0x9795159b1c4d89b568936884595c771fd66cf0913597216c911226b689211a25b1fd669f080a64399855a26c7d33566292818dd721f42dae47b92d909cda28f0914f8a90d627a465e1746b3dd0a3de76122771a2699687d26d7aa7))
(u 7 11 0x12aea4ce8a5b1414ed47a492d8b96f9ac4c63a6e2a4b9187bdacca8b44b72f21a3466a52468cd43469a439677b3f91701996c49b38239fd164067735a296b08b86a2f470b9344f24a90f3599d2cb2a1a51c8e2e43324e47af851d1f6f26a96a7d0d9b8af5245ed9468cb69721)))))))

set_option maxHeartbeats 0 in
private theorem b29 : ClosedState 218 (0x1802000400000000000000000000000000, 0x2000000000000000000000005fffa20a00000000000000000000000) :=
(br 99
(br 98
(u 7 10 0x4ec4ee4e8b08b97a2624e8b8788188996d672b0af7b9ec15e61aea4e8b91a34ac87958bec5964e2c57a5151914fa28c19acde061532d25f03528879c55740c5898f229132d9593dc49c4d2f38cb4e62c55eab)
(br 89
(u 7 11 0x264d121f27277190f2909035899b5112f5399e4d467c8cd20c354c3449d4ad1968cf8184cb3ca75796b4ac6496a4bd1b3b12aaf2d62365649e767d49ca415b2d4662610298cb4c966855cb449ceefb0fa52c6563150919c6560e32f1fd5701)
(br 86
(br 85
(u 6 9 0x1fd153dc39a2a7b935466662d858c54f73bcb45887f48af429e713793e484be57d2f29e830e21e4a580927b59ac6697cff03)
(br 69
(u 4 6 0xf71ee7703cac4fa49d1548af41fd22af)
(br 61
(u 7 10 0x1eeb525a81b2433d9a32499a5d620cf9aad42a51ec90734795e8d7bcec80ace4cca71928cc049bb3e4254467c850166864cd4669927f0af64aa41cd1e5455e8d7b84b9fc4bc65635b0a725d6233cee0d2b19697afb)
(u 6 10 0xf73ed5b2f50335a7c4ed927da9c359f68f0c3998e62da065e84b9a43262a7b9196796c9a84bccc58c56324b9d8c94d464aa415ef7919928d958465626919b2d2f5f683))))
(u 7 11 0xb50e32b0feab0acc345661b2d1dcbd58bec54a027b84bac48e8f78688b46a9c679ee779d92f2c44ed4f2914ecf152f719e7b96c575272a6527b9de5a0b13dad49707f80aae0612ea51924bac42326bad8c995846c8d1911e4895f39b2676a9035b3d5224289b3c35ca4f746ad43e929378833faad26d1))))
(br 103
(br 90
(br 89
(u 6 11 0x10166cec2d8d74b2ca20425ad12ad9449d4501a5a2c466963ecfe4ed210f243d2d170f04d519a5a4e714c84c9c416e968d5cabc909239789dc649088780cd69703)
(br 104
(u 6 9 0x12b9086b23e968b17a42a7c49c9382d9ae96f706b2b46e23c0d1a0d6f711f035488b232a5c0cfe93)
(u 7 10 0x1630f15f0108b538a91892a9029f07946a2d262347c9f48cc355e08b4f9f4486830d05b4fa3e06b913e17d5e02dcd60657a7d0611f032bd8627c398406065b1cd1a3fa040b6871cd0224a6b48aa526ad)))
(u 7 11 0x166a90a9314b949936c105cc0d66cd14b5980d4f2b931516226bd435214dabc59a422e58244c26e4721116538898f25b59d2d5e0b30f30d5cabd071919a2b445b14498f64656145ae55e172c1166cd0b33d829ae4b345abd1a09f29da2c13342455a4648d5cabd070f16222d9a1acb13361efb))
(br 123
(u 6 10 0xa9054c35726284b94e6f0de9aa7e6e3165aab12196972b507b2ac979f93b9783dab455b155ec9035dad1615ec555846cc4b91354e8539a552d115257b16770f)
(u 6 10 0x9f09d1038cc053e2752e3ec90a5e972670f53b048095acd11e4b881ab53a0ad2e51f0380ad44e9191069d5693b4ad4e2ac911562ae5e89b258aaf))))

set_option maxHeartbeats 0 in
private theorem b30 : ClosedState 218 (0x1022000408000000000000000000000000, 0x2000000000000000000000805fff820800000000000000000000000) :=
(br 94
(br 98
(u 5 8 0x4053249d15589f4161b1d04c280891a2c9522562731160df150ad9dc5137c8d46046c79bd3e91)
(u 7 11 0x134632ec22626195464ab0c44889c642fb18a392a58a269a43e167309951962464321138cb0493ac69a2366e33d0f859f44151354846912c320a730e699308a940a02224449052552ebb226cf488464da3c9f41fe9769a169121627da60c6959b4558c9cd62ad))
(br 59
(br 164
(u 7 11 0x13f4aaac67a94a906da6a3a22e5ab1147145768a90111344c2cbb0be3fac67e49c9dc544c963017f8368f23291aa967acc2455213f55d652a8292712737d3c414df3f096b068eff518cf12daca0b3f14751bfd62c50de1be6e44d376796328f1b14658c9dfea7)
(br 157
(u 7 11 0x2a433eae7f89512f5b3dac424f47588ff21a92cfe2a85899086334b6a967acc4aa6292a32948ff2b6494ff3f8a93f095ba937acc3e1612eb107154a16cd10b9fc4d9ead07958905152b15993f43c4968eff51b144dd136788ac9dfe2ba86ac44a6aa86a335944e1ea7)
(u 7 10 0x4a48a82f92b6da3c9c14f7b95894d8e6ecf1278a8a90c595c9e8eff163316b60de4394b37948bbcde16314aaaba2baa98695d436eab12324654e162955697568d6456b368f0f24a226a9868a926442d154ca0445626912c55a19e44e166d20da2122a321c7512a8b3123fec292c158b3f)))
(br 52
(br 150
(br 104
(u 5 6 0x10512942e4e8b24e3167e67cec6284aaeeb219e62ca62621c32a95630f)
(u 7 10 0x42d13311629ac3443d5258c64899314a8891ff2b8687fa1ea927654e1eb18ca9c22acd548719889d3e50220b3115944e1f614884b3fc40a1acd322b8a1a8c915576633b2ba86c3d62ad082d85220ff32912a36084b3fc5194f3b43c52a2d62c5))
(u 7 10 0xa6cc4a8c342c61b190835886097d462b30d59b1428d123f8b36299e534fd0a98ca530d47562d10589eca31ac4659e834b8971463da1c2d9fd6626e89c2c89a7e9bb3c4fd0689c551ead256898b7a3ccf9b88ca3e4e2c494a335944e1e2eab3a8c5661ab1415fea7))
(u 7 9 0x33c54b344550258a9429582112a50be8758b14448a922666a64e226ea3b3c1129998c2c11f7f939139fc55022a6a511e8721e9f9cd62ad26e56d9e26a4394b372db2794847c9c4deb30f0c329487ac88b89cfe16d1))))

set_option maxHeartbeats 0 in
private theorem b31 : ClosedState 218 (0x1022000400000000000000000000000000, 0x2000000000000000000000805fff828800000000000000000000000) :=
(br 103
(br 75
(br 104
(u 5 7 0x2a60ac10b1a484d9684d935015eaec106411ae0a17a73589371a48513f23a4d0eb5)
(u 7 10 0x1371c61ac105ec35826b1f2082895ec1408945cec851de1a26d7ab109f2d6762c65a24499a8e2c66e24c7326e5ed35eab4408b526df2204f927c524d653866d253b23aa5264bc257478294758892d1d3597b4c9884494c8f40895b4d620a78711ba3a7f711032f4db357ab9))
(br 93
(u 7 9 0x43e5ebd5241a32fa484fd52ad3465a27f49b3a1c499a22a47f598d11a234527491a32d439492b444eeaafa92d13bd1c4495a4d51d689311a31d26243e3a77c785ea1aad0be45856a1e1ed19688929f0d4041664749ae45453e21c77548792268d4db469337)
(br 105
(u 7 9 0x17a4fac4338b13b89b8a44d093869c50ea90bd15e6e1630d2f4eead0b9a1d3626d7a152256a9a399c256cd25f0d54a1d26b913b5884b50f2b11b82be68e2d54b21ab19b886cec9592b86a142a65646d257c88786a4e5ea7)
(br 135
(u 6 9 0x1c526c5126b907743acc98a1aa717227da244c32a2d4ec115a6888999c42a1d662328b0b1868919a9cd4eb512612d9b9fc5499d66cd)
(br 141
(u 7 11 0xc53344d94ec10a71829ba38538c14da2e6e02a656b545a9c54a6c21d6a66aceae8527e2e4b3a38b5538669822e4b321ca75ad1c3fcde921728b3045990e1cd4eb50cecdaba4c26cee304b553853ad4cd338770b33bd1c3bcdc5aa9d16bd)
(u 6 8 0x96cdd829b0879ba4c0a949ae49b43882962414cac12562f5478cad54e0b982962c108759ad45246d59b367e8b))))))
(br 127
(br 93
(br 94
(u 6 8 0x31459933545a3270b39b844b44238aeb393a3c46582588472a337448b12a69fa455a137514d51918f9ba932768a5c0c659a8d324545260a895486f19582a7)
(u 7 11 0xb315335133a3c345364ed10a910e4bc357225da225d451695ee4e7f598c51518eaa44b98a53c3416ed225cb9c9d46a2acc514fa28b2f4151ad142d242933f93853c342385264eb12b89aa326926d2e538a921eb143ace8e15a53c36672d))
(u 5 7 0x4b99a29cb53357b011315e94993c5427c45aa654d5a975e85e926972028aab443b161ad3))
(u 7 9 0xcd218bda5ace1697182a70a5304f96284ee524ee670d262b08b9448eef953b4c59899b444be6ec50875993310f4768a5c2b5f2a796937125a8c9c448fa568951f4c368a5c9898218c5ce8e6f6188939a9d7abb)))

set_option maxHeartbeats 0 in
private theorem b32 : ClosedState 218 (0x1002000508000000000000000000000000, 0x2000000000000000000000825fff820800000000000000000000000) :=
(br 129
(u 7 10 0x7b92f2546412725435224395f53c18b193dced0b12e1ec9191aed1f3706f978977f9196785aa9410b3dd7e6f5b030eff478c94782b3c9d8cf12c7ba7c8d1f2b20241443cbcff9289388724e7da3c14979ff239592753c48c83a3b3c24c9d6798a25d62ff8c889434416de8f53ca892585cbe6eb3)
(br 73
(br 155
(u 6 10 0x9d89e4f99e157131572737a9c0de9e89a768327627ccf226939bd4e44cb1598c928eb547a9493877898b54652b44e922568f0f695acc839d9f413b54cad1e2ad060dac916254bf4ab9856687)
(br 137
(u 6 9 0x49c7e845a774d3e8a4d354b2f05351a911667d9793120cb39fc145be5e9f92127e92aba772310b9c8e642e4a42cf74592f4fe772d)
(br 149
(u 6 8 0x162a50e2809f45592e870a9488cf3e96753d0e830ea324b51528725a739283dce72306d649255a96c839da3c8ca0a11ab5184468e26d5290525ec94884bbfce6a7)
(u 6 10 0x49552c912546a4eb50972465e18a86c8c9d94a39c65fe093cbcdaa525a911ce860da30a943899291246559ce9ea706d2363225e6b2c54a48c91c04458839dc64fa25a1b6332f49d0eb3))))
(br 59
(br 150
(u 6 9 0x22e5f472869bc2c0bb43acca7878a709b434dc21e1e9dd6e5f0d10f4bd4e244a514743ace9e0a7a3cbcf7a19472a6aec2e6f2510d2ce1e1770f7b8b31573f85846aed9f13)
(u 7 10 0x1130115644d1b2310b89c1446dfe50e4e2871329c2c4a235ace5e237015450b9bc645891a6481eeb6b34dc4b99246a9e1e0a77ba3453967052be41b264a1ec3dcdc56cca33eae3d8c533dfeb31064b8a546a9e32414c912253c3e273b))
(br 150
(u 7 10 0x13725f3b11e59839d6d4f0f0cf5984baac1ce1f5b15256d374bced4f0d19e1ee73478a3a172745cac9b9060e6ad9acab0e643aee1e49cbb45c4c33e563dc872943d94b372167bcad1e252a559855a9487b2e471a12b8da156a562dfc52acc39a0c868f742e625986f0de87156a56297e265b)
(u 7 9 0x26e8f19e62acc4859250c3dd6e1e11b2191a9c26e7b4787fd245492f5b0a93dcdd66254b520c3f458c368e9714a7fa354f1912e46458c1458b251e314f733d0620c7b28c64ade9392e8b02f7f9cd4f2b17643cd65988d538a7574732a50713)))))

set_option maxHeartbeats 0 in
private theorem b33 : ClosedState 218 (0x1002000500000000000000000000000000, 0x2000000000000000000000825fff828800000000000000000000000) :=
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
(u 7 10 0x11924b05041a364664e8b28d6a1ac8f0a387c3418c609dd2e18d4719ada9c5481dd1b475d94721e8729d6a24e49e46b50a5c9c875ac944eca343d035a8b50ae3b90e8d5dc66ce0a312781a1d6b251762f45264e9324f035ac669eb3))))
(br 93
(br 127
(br 89
(u 6 11 0x24b052421374bc0cbd928a745d4f18b6702ba933b40c8662cde33510bd928c55245708d34a9c6288da4a1c15d49ada5e334712e0df1924e4f94f23b3a6f01)
(u 6 10 0x27d0a2b4d33b1120975b0fe4694d2ebd1514ce4a12f5b8cc0c2f480a3c5f16a8911ac12762f28f4c50d5e864c3606979ba6c234c64588b27d4942848e4a236335b12e348f74dcdd7aa7))
(br 123
(u 7 11 0x2e44ee470108d292b525c1b2524e9193115cc5868c595c48b164b370139124bc142249792c8e86414b5081b165708f5f92a1a979ba6c293439192d11a7716abd92846c3cc586a9c6492d878b532464d3c3ba5a5ec3d4e26c7717a6b09ddf51b0f12dad89ba2ad53f13)
(br 135
(u 6 9 0x4dc7726e59a272d16689af45cd2d4ee6e23241475669712e27cb34690d25c43a34ee348ada1c438a316a8786a26852a68ca26699693112f4344c225565a9cd7aa7)
(u 6 9 0x80ad5191dc4648cdf4de2cd371671cc666a2276528b4991af47ccb48c8fd043acd238ca350a25cf99688ca5cab1135a9cc2256a4ba6d7aa7))))
(u 6 9 0x4ba9d0f10f53a06a92022ad4e0974297aa7879fec120a20b2512d2764b4353892aa48683f8eea982a6c13abd9293b86a9e6e4b4468a941cec53b2626f7)))

set_option maxHeartbeats 0 in
private theorem b34 : ClosedState 218 (0x1102000400000000000000000000000000, 0x2000000000000000000000825fff920800000000000000000000000) :=
(br 89
(br 99
(u 7 11 0x9705197aac2d4c9a089fd5495c86461f632334938fe97aac33d12b525f19a48b532422c93c865e56dff19aba4c4799e324ab48c2570b6190b43cde5f03015acf8ca46995a893a4c24e46a518737ae63f646992b592af)
(br 103
(u 6 9 0x5793aeccd0f20f2774cabc057b3c9d375d80db474ca355f1910b15e8d959038c846a1652e4f2b12310f4b57ab45e9472cf2757c653229c9914e4769611e6ea524e4592721d76932f493c0d12b5)
(u 6 9 0x14b46452e56c90a54f8c957c5c12b1957bfc46921121b3a5e32484fd64846846dbe325aa7c25e3227e81c8d92af8b891a7ebba5c91c5c4ec5b24e6f8c847c9ca791d9c2f6329f85aaf53b93cddfebb)))
(br 83
(br 99
(u 7 10 0x3ea46970992c4da4dd82ab19ed325ea18aec6e9e2ba7d434fd9589734c25d2797aac5292249cfab5a4849e9f1b25f0b12f8994b2baba4c1fa89558609f460ad66e089559cc5a9f64612ec3132449cc2248aac56a7d8caf4232127459c646b15a8b142d2b6990b127a7c6c4c5431f6e6294fdabcad92af)
(br 105
(u 6 8 0x1374f9492b290cee1acf091d7d37908932161a1bc8f10a49a7e56f70c12ee9e58c5f1774942858a8695a0491a555f17)
(u 6 10 0xbd17343592af045b052b4b8c12be3227c4fa4caf0fa2327d58912bd5ab3c2349520444a2e2e12e55c5cee434868d2ff9d850e432325c86b255e0f628c8c971199b956c112a3f4b5899fe7ba257abb)))
(br 86
(br 99
(u 6 11 0x119089a492f81aac276e62be06c919e57b4c4657a5792f8184baf4156bbd7cbe4383dd3523a7c0e6e831a65252b5789734d7a4648c8f769cac85890b4eb73781a3c5597a3255f13)
(br 103
(u 6 9 0x21a5eb4c579768c96b1309b4ba321ee1036d20d1f035a8516067711f2713623c9bb4871a5bdda72b02c6929db4cee24d3e12ebb132308a33688d48b4d7b37)
(u 7 10 0x9bbdc0c53bcac86c4d92af12e8c89ba6dfe05ecdd4347c8deebb20650d36958bd40c31656af8b82f51f4313652c4c6433b26d2e4ec36af51f377f89f13f2b2be40e6e1ee9e0f2b14f8ff4ba6c2eb6917b23a1840edf239583b8d33b2f5039ba3deed3)))
(br 92
(br 103
(u 6 10 0x11921ad30af5ea325ac4c3dd8216d5e1169b4b90318aaf8c852ef240ece86a0c27c46a5e068f5a89b16b23d7b470bd4dbdda72b10d4d9260ee9f09b69c367607eb34f712f214db4d7b37)
(u 6 9 0xff3dc7b9039b9173dc7bd3c81cdd3624e247658babe26bb1159587729e9b8b82069b2fd3c959478184daf44dc0ede40e9e8f7b82f66e8f1174388bbde864ecbd9ba6dfed3))
(u 7 11 0x192af18218257a6c8f9195664aec4da5626c4dabe2e0bd21b75588bdaca6dfe23c1dd3f2b0f6488a79fc3ba7d622569ba7d829b7bb4c16d5e1373540d0d608af3063212758af42644dac57b370bd5195e1dc9b58cada6cf1032bd8258858cdc58cada60af588992c4ef2b0af24d624cc4d56c7)))))

set_option maxHeartbeats 0 in
private theorem b35 : ClosedState 218 (0x1002000404000000000000000000000000, 0x2000000000000000000000925fff920800000000000000000000000) :=
(br 137
(br 99
(br 85
(u 6 7 0xa51a40ac98984449cd62bd141388599130f5887f0ff574b58293095589311232f8dab110e38b0506af)
(u 7 10 0x21e62a92822b6629115b51e82588329225eac456a9eaaa3341879e446c53a78915685f523bdcbc24eb665e8f3f9591b0a99892da78911cd12504adcc55b3b87854cc46107d49b048a8bda3ac632831314c8af53c29e472b1375e95ead488b34b459a4c24d664ad1941abd828d))
(u 7 10 0x4c5463250f54bdc0de6141830a0e622b5191c4288e331648ad4ad22af0fe7e8c9488bd1569f15664abe2e49c59d1c9f0b3ad845abcbda3a9e1e26d3130446c3c17a8f448af98982ab29ec97baec579828c8a33044ae7e5391ba387ca346f93abe0a0d74b06b468b327d073b46e1ecf))
(br 140
(br 96
(u 6 7 0x15e8d0af46acca709b4f8adc351753b4c435365383bb4c8d20e56cf09a4a8fd10f3741849a1c2551aaf598474fa932bd4ec7)
(br 88
(u 6 8 0xaf20c2953e0a341b3e563fc36abc86a56cf4d887c3491c5d4ed316687845926a7698a70933eacd562543492a44aa44de466787d599e4228c221d669b9b506c7)
(br 152
(u 6 9 0x1a6435762758e9908f26e6e3f52d4a8c953aa42f5a62f5762f58e648bb2bd72256fd0d3326770d0835196582af4a5cb5525110d9d94b96857c357218e8322ea5cb44ea5a86abd5261)
(u 6 9 0x17663af42f46d57ae4076ce33cea9d90a1a6cf5e8b31069d57aa42b68a9de760a74e966a9166c95786d14628d330d21a434ee28d058190521a8757aa6a261))))
(br 105
(br 155
(u 6 10 0x10ea37b99e21d8e21ca54fa0c4ecc22e68211630aa6623dca8ab6ff48a3c2a33b1832d9595a4ec48e929dd4487d6cf73ba9c30dfe4744fcadee4c4c12c59e9b)
(br 149
(u 5 7 0x1468713b504e243b1c578a0aaeaf4b54f1713e26b03b48b14c65a19f2d2f682f7)
(u 7 11 0x31c549764fbdc27caf8b8ff22f6321dee3fc57c5c8b82fb1840ed23b9fccf2290ef7a7a6c2be2e0c97bd84ad878f727625e651dec23255b0fad8baace4b5ef0f24655d0a57a5b171815865a49812e365d9c55e1949b42cbe9ea7)))
(u 7 10 0xa313729dfebb0c159d463049197b1c2ecb917691538c10875dd2c60cbd662ec5d8b163accf226ecf16b458af8d8b13dd2f9db1d070f1525787bcdc4297aa75d8930b1578b13bcac24d0eb30e6a763aac3dd521847b9c495a455e13659abc9d8f757a9d76c9))))

set_option maxHeartbeats 0 in
private theorem b36 : ClosedState 218 (0x1002000400000000000000000000000000, 0x2000000000000000000000925fff924800000000000000000000000) :=
(br 134
(br 89
(br 103
(u 7 10 0x226af28cb913b898ad90aa451d2b4de4226ea997858b1d0719089b2a8e19b3b13ba891abb9b831cb622546fd07715f5154877225fa4e49baec9baa6327915e10e995d92154a36b70f26a8999a082a92e6422069910a81aa4e23f54714eb89593368219b41a3a251508787a9e9593b51cf99bd4502b5)
(br 93
(u 7 9 0x1033fdbc81d3c91cfc64a2a26e4ba1e8f2f13e3ba5a2a29f5e8649fcfd57c5c379519184867697c6523ad9191218cc0ca3d466eff0afb693753dfa3066a234ba904232974997a990614392e2a4186b7193c865065439851aafa38baa3a12e53a15333b2f452d213cabea30f)
(u 7 11 0xcd8bc54574cd3b8618c8a8a3261232773f8cd2940c26d388614aa1d522bc324ee1de5a2872f81ac460e46324a1cb65e4ac1fac93e9dc3b8c246a266e0ef3b061335fa1c443a25535b87a4e520651c66a2b4979c686c92ac388ffbd832b066a16138cbe872d2a2334e2608a958c8c20ca797c662ac7)))
(br 103
(br 155
(u 6 9 0x237513dc8c88387929243511fef769cec5a9a634d210ef0f2d67629c69a6eae850ea44aa221e8324220e1e5a93e76242a71a68326eae9319a1069715242a6da6bd)
(u 7 9 0x3fd0f1a6b10774b86369cbc12657b4e5e46415ea7979337bb4d374f09ad056a1dc54af45395a234ef3b87c4c81825d833f11641c0e46041c0cb2a5e8f210f225e372f8c881d9c9729c9ad5c4eeaaa0bdda72b))
(br 93
(u 6 9 0x147b9a770f1a664a1ef71fe7b8ff262f79d88ca46ff81cdc2ce9753d5e14781cddfe4dc40e6ed37ba6c28f0f579433f5ef1317587a9222c771ee25dff494289797469a1e873dd5ea7)
(u 7 12 0x3254660a9c539374dbdc129aba1455e56af5389d93b94a9e1e26c4dc55fe25c2d25f4de5e24c7725f03a788bbfc7fcdd2e9b09ba193b9ba3c09b40df4a542897d3d26a70bead69b2f9574ed4e0be9b13697126a7978bd40c5069f3b47cadeed3))))
(br 103
(u 7 10 0x10f1355d8bb8c82a67ebb82d24aa905166b5a4a142be8d20e1e27c90accba941afaa56a2ed191770507520922b5b28bb0b35dc645dc145d8a97bad692930e67b90f66af45aa1e2530f08d549f247aa820d6af9106bd3e82ecee48d368d2321ee1e839889fa1f670bd8cd1c43e5e247658cc9d66af)
(u 6 11 0x21e5393ef7085538325f243e433b0775596b497b894c8c8c8eeab324b995664bdc598ab232c9909fa15b213f423df37308f55d945a4150f271f26353f1f259e049088d7cdce8e49d3594c3d5ebb)))

set_option maxHeartbeats 0 in
private theorem b37 : ClosedState 218 (0x12000c08000000000000000000000000, 0x2000000000000000000001001fff000000000000000000000000000) :=
(br 138
(br 140
(br 151
(u 6 8 0x12f3b2b37b2775715e9697b52d3b251134ecfa15e411827dacd04ab88b14f3bbd85e5163ea4e974f0cb21cb09ae9e23ca508e30e06b333)
(u 7 11 0x1bd6f1567da76141acd2c4bceefe3ef1e9f16fa0a66af13d35853bee0a49447a9d475f0d6828973ec90a0b5f3f92d0622e9129d24a998a97ddbc35a0a51d7d1e10b4ec94fb5f889d2c484b698489aa697254cd5f4724a21e664164e29ca5afe474f))
(br 125
(u 6 9 0x81282914942a4fe4f54e15341282a8a45130d07fa1a6a112bd93c04a09024ed8254b142a4e240865cf52548ab44fc8208b9ec9e0a53c99cfd0e23d4627462a8d7ea1)
(br 146
(u 6 8 0x4eafc91aa42b55642d7e910bf3895ac905fd2c3ed045b67e7bc8cc215aab22d0b48896cf5812445f9f53aa1)
(u 7 9 0x31497a46a730ca492f157279e9494f58b41122227415f8c117e9196951282a915138a4416e763db064660446b046693548d05930d14f919231fe86504506b2b6a9f239a84ea858a16b82a2c2833d53e0a224711fd934b08938aae4f01))))
(br 123
(u 7 11 0x4c421691112a95597f0d12d8385fd1450a0a5fce41c4ad489a22743a9039ea45432d85c9413d53a861613b82c2e4a40e024d50b4fc55ccd4383c84559921fa93146344b73b2970b28292aad7f1306896e7618b052aeafc1cf611a629530713f9ac4d5723)
(br 144
(br 128
(u 6 10 0x5088522ec126cf4123251431710b339e882a643f93e57a86ba7d0ab48b34215324152217e9150af44fa460fa50d2cfe1192fe969f48ce29d)
(u 6 9 0xf514145dea2b61ad570799a749991345e7aa727a4f55a8989ea449d17ea19893d24c752a4a5a0a4f65a910c928462122a12e85fa86729d92892d1d1724c2ac974289754a9c92917188a12ea76330b))
(br 126
(u 6 9 0x13b93c65172de22cab97c4c868a751ca7a4e3329117868bf27b05050cf60b271059e8bfa3cc6264a452e2e1a34b81cdc51e972f08b50957278cb1458e2e0d182c9e6220b274bc49e0a9bcc6270b)
(u 7 10 0x49ca47a857ab497a26630b0911c5570117e27a6697f07918c54062e183011824053a7b25a4066e4b6666b17f24b334e9512a43db058b3b32e3245d010a5b465a998d130e6e2fe2f1924e08f2fd232d9bc961703)))))

set_option maxHeartbeats 0 in
private theorem b38 : ClosedState 218 (0x16000408000000000000000000000000, 0x2000000000000000000001001fff800000000000000000000000000) :=
(br 144
(br 80
(u 6 9 0x49ecb0799a74618c310f619ae969d817b0f41cdca5c1d16cf0ab9ba7a2455a0bb0744c939a6915e9914e53b01232699274589127435a15561359ec3e764ce36a7)
(u 7 10 0x3cab44e56627d3953a7410a4e9acb31f54ec1089ca5764e905809011438baed7e0ad5f88d87aed9620a469c4a890f9a9a77923c4e9f41c53a56cc54e91083a6f05538a794828e8d8bc650514ea8c3d76a9))
(br 135
(br 98
(u 6 9 0x5f53a84a09418ca624d4d1119c695a81a892726b139ca744be6225f31a28a14c67204f439193cd2c53cbd05a8aa446e1a273279a98d4343ed3632c1)
(br 83
(br 84
(u 5 6 0x20b5112f59d4625b3182c2c59d4613a2d731a8cb60b33)
(u 7 10 0x34d0b9ca841f48d98899a171b1a657c9e72224c8a0a97d442359252cf65a9124eb48d1224c224f3148828e4f354c519a88409a24905d50da55113d939315da465a24e9a98c18d42d31126885d50a36729d24e0c6a3416664e44bc661614f9ca172d0a182c9e7ac1))
(u 7 11 0x1f68356c98a5b37156d112d9ba8424f13468e2548cb9992d25a8d4d5279e8d117c5692d5f9c496b2ea2bb1763352d5685d632c11f72d508318d146a7566cf036cb5f619ab6bec4b5f63eefebf3888bacc28e5afbad8bf1a25f9b42b51f339b8cd46498a2e335f668cb5970b)))
(br 141
(br 95
(u 6 10 0x42ccd2168090121ac552b044995112d0fb46cc6a3175da025749db453f45c9dcde16911a2929f6272a725ad1979312a285cb62e34d0b135a8a8a29cd19cb166e9d)
(u 7 9 0x40460952c511980860a2cd162c4c948988389bd22ad5d83fd3d3f15260a7d8afb19aa587f2bc6291394d3e4e226d153e5eb324e5789bd3e261019ca8f4f09f1866faf8c5a7cde0a13154d744e90554d45451019b8c982ce457a6ea7cb65ea7))
(u 7 10 0x48a84a90a7489074dd430b26606323d3aa125e9185c9414f0b97c6441cfb85892c1d424649787382a6e0609be0b5f7dc2d4e1377dc2d13226b366c9c274a9a2a5a4dc32d439689d17147cb66f251059bc9e1628a2fd8230e5b378c8bf0c92a49da2c95292965fc64151a7afd7608e2e996bf85cb62f03))))

set_option maxHeartbeats 0 in
private theorem b39 : ClosedState 218 (0x20012000408000000000000000000000000, 0x2000000000000000000001005fff800000000000000000000000000) :=
(br 98
(br 82
(u 5 7 0x1452a45163687b044f4c88c3390c33150bf42bc93608496e26111945b054315)
(br 87
(u 6 9 0x55d044e89ca74a93f66220c5b32c8ba0a042ad0a156499f51ac11824f4bf9c88b29dfa116551a62aa1)
(u 7 11 0x8104c952b37d9568532c52e2a17e99156d17e8505333b87a4c43d82194acd04f743e721a486a736d283317e95928e3eeda496b2551a62aa112643c49a76721568517e87a4d82304282a29e49d49acca70689833d49aadfa18480a648108d49b062a7d)))
(br 138
(br 80
(br 95
(u 6 8 0x27b3509d9ac64494aa32d4a32d221574b504faf71233f90b5187d3dd0b0a2909fd5629491132a49f5273f2ea3167d2b8551969da94609f5320fa538ff1942d5f2f)
(u 6 8 0x91cbd0f2461ef239a8a713a48ab64e2832711b53cbe330115e2be1e29f4143dee26b4143c20c8e7ecb1862332987826dd4a7c6c3fb0443cae9d9383fc8d252163fc9e7efb))
(br 95
(u 6 8 0x13d434948cb2be6b1911e4d61a126bb32e86f710d21afd50e4690a4b3f2322333b4997a28299658598c1183573ec655f2f)
(u 6 11 0x558ab828ab91c9c2be5f1921efb17a22d5e1dc48af5f6ad0879c682609494edf629252d5f2780acca0a020cd91cfcf742ca0a4280cd5194c9215483de96ab0af56ad49fbed22cb)))
(br 126
(u 6 12 0x43d392eccf42c142a79ea1614150cc5eecb19651d764bd214c6161133143432d4a0f4611ccfaa17bafc4294209f89f6d2626555e6f0b3dc4eaed0e2d493a0a49d319bc2c2857e5abdcfad1)
(br 144
(u 7 11 0x1570cf42d43651ee858915e8a5c2d5ead0afab9374654e04893aa193a333d01fecb4b4895f3556c0411b0f9e92921e508a755cf5019aa162be32cb048b2dee5d87d14e3495e4a596ad404504917b94ea19a9018c85e96a66d5427f65838bd8bd2e16bf)
(br 123
(u 7 10 0x496dacb139247459489ece42fd1b4598848afe4b430495561232549afe964e5319bc2c4055a18252d6b4916a539454e5233b688ab0b50fa914993950d94336963368a9cd24328cd2d43eb06da3054e1264b2ed233b5f82d5234b43d254c59735)
(u 7 11 0x828c92767b0115ead1f65f829cbb2ce8efb3459e0a2d5ca2d25a3279489c8b313aa7a2c9e031b13586a628c8cd23248a7249d1960a9e7a119b2a1ab30a998a32fb26ab29199db459e16665c345095b6d1655095f27182236621228d32da2304391264ea4460a9d4335052a85696083eb04d1a2c66530f))))))

set_option maxHeartbeats 0 in
private theorem b40 : ClosedState 218 (0x12000408000000000000000000000000, 0x2000000000000000000021005fff800000000000000000000000000) :=
(br 102
(br 128
(u 6 7 0x81c8ca7a5f1519632d222b593210b56588ac0d5a206ad38d0c2fe36192b32fe430b1052d45295ac91922d68a8aa256727)
(br 134
(u 6 8 0xf707196bec0e2a5449414c429f418a9c552b3028a6662132831ee85cdcc222a7f48afc1c6769884ee2a715485aa7715056d8d56194ad5abdd22cb)
(u 6 8 0x13ab322e5999731096cf522246f729327a8825e176324f3d908c345c879dc64906af2167bb2e62ad0bf1278aacc2172d5990b65cc512454cb1512a2812467a2170f16ccb98cb55afb)))
(br 97
(br 104
(u 6 9 0x29e161f68a912765089eacd0781a7443e523ee369385d5430f40e32c120e28d058d87d947594148c9f73d87885c1def2d14229e32fd)
(br 89
(u 6 9 0x50c3d9e2862a8741414ea1878286b2cf2b3154390f82c341e61e828cf42e430712733d4249d5e27457e6f590ab9ec9e0701)
(br 86
(u 6 8 0x13713aa707996a0a26b29495ee2eca91764e95331125b9a86284d72790c1c5097a10f594f65a19f2d8d90f25b4f49c93cee2afb)
(u 6 11 0x21667cb427e021528767c6c4f61667c3c43eb216a54a1e9e4950193c545797a42d1b50915093dcd3b4b5430f24e24f15478baa7b3b214bd23218e7aa187a8c3246f93c15f6a7))))
(br 87
(br 131
(u 6 10 0x1e4bf1ec5399e3058b0f10d948c591a4af7085afcb38c85fc64fa13a3ec86022a58b45096904bf878411964f13abf90862a752d4844b596a97bcc44848b568791830562853c3c2bb01a5c856727)
(br 101
(u 6 9 0x12f50c543dd222fd3d50c34ac85fa9e1f19216628c58c8991b47d80d148ba163f43f542488ad54bde1a4860229e3331)
(u 7 11 0x82a0e774f0a3adc6409f278d91b7bc046095b11a455074f4083d8b70f21e51cc42372f0874994f0f9dd3e1a2968dc9ca2d6e02b32727e88da0c4996641d3c1d907739d9312772f28240e2e081b7c550f9da635b2620971543e774f8c82c98a9d09d8d89d90cc602bf)))
(br 82
(br 157
(br 125
(u 5 7 0x879693a4a519628a3afd4f0f17e4292217ea1c092717ea1b88a32fd8315)
(br 131
(u 6 8 0x17f194944cc3c8d729978c50a7baa5f295f92d4cc96d767b0f0bb4695225b0d26b0f94829e7a9f26a96d7e4616b454b64af7)
(br 134
(u 6 9 0x97887b45eea72364565e264c587acc4f61e4565e2b32f07196c3deecb11ba8894c3d1b2375d6090f28ea8c6e721ef5f0f7689b47ba665a0af98702b8a8453b062abf)
(u 6 10 0x2765a1ee8f2fd6b0b08f2fdee2862acb27a7e84e94f0f688143598acbc2666b979333ca430f658b6c0c16da894f9ee3c29cb5496db598acbc6893d0832da7c3d7f19))))
(br 147
(u 6 9 0x97a9c29e32d112f4854e4bd4327b3759c040c162966799e87925a6b9789ea4aaeacc2027f2ecf2ad90c1c5383467a85a486086b8acf5425255922b4b0c18acf65afb)
(u 7 9 0x16653a92852323f61a4860e19468b2519b285fa44fda4a4c2370d4290190817f5730c35faa127a5f8a97b88c9233d909facb12153887acc43a42cb5d90f20f211f6a321e878582ae1a83b2dee1515d9077b8d154483cf48985a4420ebb448f768a757f2d)))
(u 6 8 0x7182d3c8dcdd4f0109d4f642105b6c3da22624b67b0f0bb819432156c1c1469ecb61e1dc5daf55a4cc69c2d011494954715509151430f11e25b3d87a8c50c154efb)))))

set_option maxHeartbeats 0 in
private theorem b41 : ClosedState 218 (0x1a000c00000000000000000000000000, 0x2000000000000000000001001fff008000000000000000000000000) :=
(br 130
(br 81
(u 6 10 0x127065ae94e68a6292c8c11a7e923629eeb63f4c55589fdec40d7f5b0579fdad3630461c5493c8468bf6771f1829391f7e8fd4558b2b)
(br 87
(u 7 10 0x53d2129e90c9d232525764690c1ca3c34a0cc4277595acb59be82163a7df5231964ddad3218c65d4d4f1f05fa465a49c9d97ba3c2e4325028f3b90c94a2a725f9574f859414964e4558a06fb5a9d411155fd3dfb2b)
(u 7 11 0xb920247d0b3f572ab040a648ba7ab4131a7c2cfd5587306f93aac98a2a90ab58642cab1023ba857e284a192122b3d93c0434883a8523255e91562a7448da23444f9261fd36bd50824cd630cb69f5c827e769590c8689b8f89726c4b9ee577b23e48c97959cd4ec1)))
(br 100
(br 87
(u 7 10 0x4050d0a148a560cb50aa4838f641a044acf65588d659de826f03dd7e3e434419968118e6616ccb18a7b0c53d9dc4898e827d113a989e0834f2a73d31885a5c499be56a713d4ae2a1032b868bf877afd06268b)
(br 81
(u 6 9 0x16dadb0cd18fc0c0ee81d7ca78fa571514e0c63bc7d864e4fd68c4c4ec5fcb65627e2d93b3bb0c34a9c7eb463f0d)
(u 7 10 0xfa4b46124d16ab14a256932854ec111656868a4cc35f8969a48592b3d916a15389ea622ac2cfd1428fb15569d22a56831448c36826f22686a2d5644c2b47745a9e6f1fc55c7d8644c3295a95c354ea9)))
(br 95
(br 133
(u 5 7 0x334272a2a764b4b25652d0394a4b370912655e0714894268c953b2d)
(br 81
(u 6 7 0x6093b3507d4d89b1876d8fc0cb5a7625a9729a9bce6570d06192987150c11fc9ca2a8d9a895b0515628a0cadfb13)
(u 7 10 0x24557412262f24558d3786a640f2992465563ed15285b09f899ec8aa6d42c123e47c55c4c48cac8989b8f8fd959f6822ac86a267b2069b4c92145457d369aa464aaf24a9a89b13d4dc8606145a09a3232832125b258384b07ea4cc3a596ccb89f1debeab898808fb4130c3890250c962a9d)))
(br 145
(u 7 10 0xa316c4558a27b5d609ec05d37a757a15d83cf51560a6c4d84dc7e061ac7b0f6af1255ea6e0e40495a9c5cc962a9716d81816d269f24a4acf6af0d160a8e2624c9b0b63d8c131536af838809f4a7173258aa344548d2a57224b0744c92c557a41c54c4ca0c558aab)
(br 85
(br 160
(u 6 11 0xb922a86aa417a9b3f4c54e90d548c53345e98a9d032a461aa9ac915434afc4c1c42f64e9b2a5231fb59bc2bc1c61aa95e8acc9c5ed5186aa57293050a74a913a15c869bd52392658622a9d2a58b35)
(u 6 9 0x2d61725ea2eba61c4c2e59a5453154c344785caa4df0b02a50b30abd9624c4be0e869bd7a27498a4a86aa5872d))
(u 7 9 0x4d643030c14866a116a9304a37ec4c7e8fd549830b0914c5521224a86f38b2d5e122ad10da0922893457a21aa96188b1bc83a2a18e16af04d9a48aa464a1373d0d226d23254eaf45384dc957a5182e89137c9433e173154b0d432d))))))

set_option maxHeartbeats 0 in
private theorem b42 : ClosedState 218 (0x1a000400800000000000000000000000, 0x2000000000000000000001001fff808000000000000000000000000) :=
(br 137
(br 102
(u 6 10 0x4d422b1f4ae6a811498690db8a442e43cc35324362ec11370113d4aa0250d721378da56fd2c69b86d043243b89957e1d5d619558b82466a7eaac1f5325cabe8331)
(br 126
(u 7 9 0x12b14191a571509123ec1868a5244a4e054232c87c7da335095c352223ea36882a98c770c648f0218cfaa307d9ea75433905ae04fa0c3555c8771769513a1f4635191557a867b21046e3e61ae94947e724e55e4e53a5042451aa0b457731)
(br 138
(u 7 8 0x9ade44eb0c629212c31f9ac3c959359483fad56192d2c46ae62bf3d4096a274c111a305429911a4dad6ba50c48b02a15864b2311f51d3656c3fad492a741f4aac1a1850cf5014366a18657d65451f58b41)
(br 90
(u 6 10 0x1ec2427baf87b9aa350b17b16e7665a1620345485362341f6773542cc35d24a4689322f25858931fc33c9da928d4993cb28b4a4e76619ad2c46824e7e6d27d36bb)
(br 96
(u 6 8 0x28729252406434d10b9488d50d0b90cf42754e1433b47da22934518b390a19d8c58fd74fb3512b4a6d24a6ba26c47c5e4ecc6a52441b55d949f6730d)
(br 144
(u 6 8 0x42c26cea9a9cc9aa166115d46a161cc369866aaf15a28292a352229b17574aac94dabb0bb4d89b11f38aee86858912768fa9c92d066a9d)
(u 6 8 0x13113c4098696af2629e82ccc51abb21642d461a28d5dce48598a5b54342e7a50d4b18aa1d064a12550d953b146a0a1f1f9a880a3c68a4b4315ec50ab97d071025157cc68a9d)))))))
(br 102
(br 134
(u 7 10 0x254ad2ac9b0b93ed042950244b0c47e5215e9526e9e98c5c405121a7871fd02b51514088fdad176091ba09412a2810b94990b57b069e26c30652545418f9fe76415410ff2d98a64498ab1c84f956397e82da7da60993bab43ba94ab3f9691573d20a5aae53691)
(u 6 10 0x38ab48aae487a2f3111f9e823652b9ae9291371f6196b07246277158f82acda57c5cb516a47c57cc62f5f4691f30c44922b515544923171865a94748d558bd44988b52363f5f4d9152aa98c5da701))
(br 97
(br 143
(u 6 9 0x913fcd4c529e98bf4489fa2069b31448bf6b20ff159da8c31496a9a7a18aab18b1b2ca7ea6eb256d1b98921456769d09ac045c8c2cbac8a99fe76b5)
(u 7 9 0x2d445d0b4eb4406b9bc86764a494d15318b8103394eb1637011a613f9ac2e5210b9dcb49dd164a2e4a12bc9d2025cd144ecc643070af28cc22bdfa26c7eabc45e721438125e5ad34888326c8dd649a94a40ced6b0d))
(br 92
(br 152
(u 5 6 0x7d0bb57a3423576405252035d36c8415f4f869a2fd)
(u 7 10 0x36abc949255da442ee1afd20247ca394a49ca52b86b04958d11b6522174b29a9bd74a6a171592ad480869c0414f0f0d8a90711b0108d49a8eb5c3582243054548aa420ea9b34ebb252ba61cc18a8a3ca6a30d5acec1231742d1522ed192848ca52527b21838d3242554b2544486ab5f358b547a360345))
(br 87
(br 152
(u 5 8 0x2645152183945486029d3f4a889dc3486c5d259c83bc944dc5d2e2350d1c442e5aad2557691)
(u 7 11 0x4952a62c1c554c58d88f31657012164548ab163e0c64952618c931387f7724b478389126a6298418a27bb87e47ebea711a4d8afc8e6a990bd4d91ab580842e4a4965a9130e266e23fc544c94ec10c13687f4093531ad61b3b))
(br 82
(br 157
(u 7 12 0x3045a52d258c61147b0f2b4a5a4bc783c94296c368e57463afa64245760d3014e864aab0d60a9c368d328cf229c41e5a61489014ec9424d1a11b354f49c929aec358228a8d24a83cb53ad1083cd42360f2d16985c95a25b6024543f937b8cb4af87e1a5460c33746d461ab5)
(u 5 6 0x15d0a186bf46890d69853a352d5da443f4c98f885b465a9d))
(u 4 6 0x21afd0995da4447d2d3492625d429d)))))))

set_option maxHeartbeats 0 in
private theorem b43 : ClosedState 218 (0x1a000420000000000000000000000000, 0x2000000000000000000001001fff808800000000000000000000000) :=
(br 87
(br 100
(u 6 10 0x9092198c4c0c2a12e69e4f62625d0f13d31d7e7625a85244a998c7c256c54d62a2be8d4d6430112b898fd4b5150fda0a46762a6630d)
(br 135
(u 6 9 0xa92632d4842866a4f44f66b479089ea2c8d52ca0d1e63131319986fa78a7a0e4ee7b7b31c7caca261dc38a2e763f45751b1345c9dcb6630d)
(br 130
(u 6 9 0x8fa34284bb5910d468f643490c94ba05bb992e9925d1c51e621dc8b2557253c8f8c5186faa3cc5521734f10a2b55331509bc4064216a54cee4a267312776b167c3a063fd663e81)
(u 6 8 0x62cd44a8cd3f438c35526f11a234cf9a90d103010ea4dae49a9faa1a0ad418441e62974a883cc4b55685acec4a8a555cc61a53c86cec8bcc5432d))))
(br 90
(br 137
(u 6 10 0xdeb91f40d1a29be9e4863e87a9c23f872ae82242859ba96870ca3f6565589ac068a8f2828a9539a86321e8b9485a67f4b92a427f)
(br 92
(u 7 11 0x930c3ac890a4a6961c5491636dc464cbe760d68da2a5c55469d04be555434349e678436b264cec3ea87459791504f859a725a789b20afd8fa1c06d4dc968a494d126c0f57b2191669cae7622b1f12b8ac043e86746c969e8f)
(u 6 10 0x5f04f97a3e87a9c404d1278be9724a8092d86a3c548fd26d0e2c26526c8fa243099f3b5152e1538fc050d3fb0c07d2b6a2810569fec6aca461a435152042832f8aa2602cd)))
(br 84
(br 152
(u 6 9 0x61d74fd186574fda0aac86b4ca8a425c9596191f66c145287f61b2425c4ba6d5a2245952a44df4ad61cb4a78c34495a5455d4849dcb60e5752d45e1a50450d76270f)
(u 7 12 0x23c12e6192925458a0a4a8fa7ae426a52ca61a928978f813745a849767c9454d4e2a70d2e52f1fac91f14325a7b0c2824bc7d721567f18630e76264c3b1a5e1acd030e827f5599223ca726b294861f13))
(u 7 10 0x18aa510a488fd2149147897c553124b454bae469857d0f48b2626036a1c8f69a6d722971724ad310f243134c59269a9c25a9929d259d8c94b6629752aec868498289730d4a0993fc142465a87a5d5a06f5ea4423c973787749ae556cd))))

set_option maxHeartbeats 0 in
private theorem b44 : ClosedState 218 (0x1a000400000000000000000000000000, 0x2000000000000000000001001fff828800000000000000000000000) :=
(br 97
(br 131
(u 7 11 0x22643d4a43e8e142389a30f9aca44ccb5ae8b5a2c94a096b9b9374161616b5d16b4592c9c4d99a283332d454c3eba3242a66648c150f2d6a31f136698bd534489833d5c854d649bc9c4e9533156c843349d388a14d8aca850d19a34d54509933154841a1caf29c509dd2211f9aa4e85a75a32d)
(br 104
(u 6 9 0x1425646f82a6c2764a3061aa71356087ea861e29d93130d6147590fd519826f828c114ea35082454ebb0fe3f54ea364851aec14e360c99dbf576a706f829312075996a6d2f1f)
(br 128
(u 6 9 0x11f1dcd31825aa6c28e3e4eb1447d9206f4f8cd3bc7e0a24e81ad44363ecd9bab4182a19b847eee284bb592b249ed66f828c10fe2b58a9d649a6a7)
(br 98
(u 7 9 0x45da69ba6c7e91b54a2aa70bd2be824c61e262af6488a9faa322a7ea74679fa4c61ea950c4c8a8c97e850c5464bf55e284186821dd4315142fd5181f6831510250ce53a10ec90bb648a33f556770a182a6c3993b999418da0d531f)
(u 6 8 0xa929e46e6e9b21e1bd0fa7a9c548c9438a93f6b2564812944f5fac99dc7c24f4155898bf4a9878a364850837aa4d64da1c50a7d6b13)))))
(br 93
(br 104
(u 7 9 0x98898cb64a0e28f91c1c12f0396892cb4fd82c7c4b4b5ab3058f8971fb0598a6c514fd182914f85391f43a361e0de7721d9229c53a1cada8a91a6d6b130a74688d43c46c158249c55e0b31435fa11aa288daec94544fd8fc356ab9)
(br 98
(u 6 9 0xfd98a9c34d4f4d9231a74f53c0429e4692c1c8788d0eec99d8c9037a6d464f5fb059390f27455992a9156fd98c7c9ca2a6093110e57d05564c447d0e57d061e10e57d0447c5c8f93d57a9d9313)
(br 92
(br 131
(u 6 7 0x90d7490d04609236693d90a6434d5260898c7e42a711a548d390c941d46982849a3d1f9292947e1ab5)
(u 7 9 0x4ed0313b40e869b04be2b3ba1a9c0df050dab54d899242a72d51b1f13b53d361b54910fa7a14a7abd4e0aba093d87d3c82835ad61f3b8fc34459320438f9bd4e23cad8d21de8aa79187ec8c24e4f415584795f1722a7ea9d922928509f47a4c9f869a18afd6caba0c7d6b13))
(u 6 9 0x13f4347e4e9b13b91a941228d919931311a8287164abc4864a43c92c1493a632d4c825d2277538915a838936484912d51b2305aa64914dc1602ad))))
(br 105
(br 98
(u 5 7 0x4550714e54cc414ea19da0ea512717b2b8a82854f4f13621f1553cee1a17b5d3060eb9)
(u 7 11 0x26d825ac9c4ad039094f8b849d234dd0c678509de7e40c2a36f91ad33b47cae2a564669fb3112fa1a6e5453f95cec5588f266cf4d895d5c8ad248aced4f4f8692b049a1c92a432747aac157273092697149429264f542a725223e46234a92d64a2f50390a6e0eb9))
(u 7 10 0x41926b50245028d1fd6b011368984d54687c4d8210626e216827d518574fb37252928d74b49c4d6ad10c1227394d9272be0a87b1460894c1c49c4e1e2bc8f06f57c1c2a60e9312b57a0c43454c1cde43466c1d1668a6e0a41c85a0c4351e1ae26234a983a4d6ab9))))

set_option maxHeartbeats 0 in
private theorem b45 : ClosedState 218 (0x12000c00000000000000000000000000, 0x2000000000000000000001009fff008000000000000000000000000) :=
(br 129
(br 87
(br 95
(u 6 10 0x1849909949925264972b12612723a79259f818b25404af5b1027f8b8648a7171f49911a53e7a276a66f8fa6c2724cc7c8ac969e1fc9b05d4e6a6a5939a7a0e2f0b)
(u 7 12 0x4f47ac8467a541fd9628cb332d9ea112632c629973d254a31154f602cd4689d315432324a22d175192d203156688593b2524a99c0642c9125a6a5a3f5459e867a5c4ea0c999279297450917419e642116c914723a46a123ea3a0d471914f8c80e26f1f62b4f9593d5044e86f49a663e4b48fc864b05))
(br 96
(br 95
(u 6 9 0x6784dc7d26454358da7ec669e7d216b1891d767619e9e99095d3c16d2685cde324ad0b1469b8fb442753613e1717)
(br 81
(u 5 7 0x4de329f08349e32cf1591aeb612e5f12eb912662a565614241a75371f)
(u 7 10 0xa137a2c47d3a97090c047ed3cde25c9596c85c844b9194e8d149bf63eb31214cc528fc2754a4f8f8a531452a7419d263f53a62d3c16c674998a2a466a42a54ec7cde9b04992ebd50952cf067a865a22e5b0b68d0d6979188acad1f828c30f34b05b3f4d73d0cf50907210fda7c16329f)))
(br 84
(u 7 8 0x32cbd2e45e8f511f90c965a97092ce5219b869187593d413ac3acc965aa113a6288aa2e9e29690c94fe30ccd24b218fb245169a4ddfa302a1968c318667d2d0e494832e54630d1f1598fc5499a2e8fc2cac8b94bb3e4319)
(u 6 9 0x17e31573190bf17ec3b6861a6eb31f2024048ba25665c8b32b4b98291f06f1fd36ad20225b178facd924544ac9b8f91f37d0458d4f8fa6442cfe1ad460df014dc5d7ecd))))
(br 126
(br 87
(br 140
(u 6 10 0x10544d4ea7cac53c7ca7a832f2628b8a0a4ca79791729e3f63045c14a3538c58b837c169e0cf269c4609927d0fa1f62653b16832725e14e4f1e64257cab20d4733)
(u 7 10 0x10b3143162a45e3e27aa7898c529e1a22f1f44d0daab2422e95b2495afe1a2acbf89d0429d422862e2547186cb406fa7c9e1624f0b12753c565627f2b2832f13daea8327899294f42e526992562cd2b93a9e3f05))
(br 81
(u 7 11 0x23ccf9dc4c33e273710d4668268cbc1dca162c5c8b90d456564aca3cc4cf2831589cfc4565611eb2a8464d2626276a494f3d2d729149a0c5449b3e332713b869272844bd43494b497cee333304da576b53986055d8e7b052b3196888bafd2d4dc24ed63258612f3168c167e4dd2d2569dc66671f)
(br 96
(u 7 9 0x325192320f6a7af89fa5868c1452e0b1306ba5a7620b374dc64ff270c925f19998c90c58ac1464c4c11a6b1e52650c664e8b12785a2a868a0cbd330a75085d1ad27278c93b0d18281ce0b6b8cc9c8ccce3e97)
(u 6 9 0x9fa4d568b2669719257d4b2ae3246448633333f915262455298cc9c98a1a4852f8cccd1614b96cc5151924c65b0d093a3f214be6649d2fa5c652ea9))))
(br 102
(br 147
(br 128
(u 6 9 0x26ca308b82af43246498d46b904587f37c148ab26828bacc5c89d64aac27a1ec9b8aa34ab9194f17341829332471713a5cd0592af)
(u 6 9 0x4545065a972825044bd85721c5377a88fd06630509b8f82055b491733d8a8ad22e57d16b315a7a972af85b2412b3d12b313d53a2531342c5cc5526ab045aae162e62afb))
(u 7 10 0xa320aaf085abeae42e968b1ea4f62741085afc80b255f1710142d5642d0164ccc4adf612b9fbed2e23e7d45c1dc2a64695a4e7efb5183f9f48f91fa883ec366b4108d8093a202bf3fc5d5e1f6b915aa1d2457e3e7dcf45589b649f69d864a2cafa7c344d8aba1c066715))
(br 140
(u 7 11 0x834bc13ba0cbc30e571faba8c1476bab95752e821fe9eaf12e22749458932f44592e37a294163d4929345016882a782a277b3f8a6e1c268f289d064230c3ed04fb51c9c5793d53d2f0a31a9076731a56146a52e4968a15e93b594f93d51ca1cbc3c90e35d3d1733)
(br 134
(u 6 8 0xa5a5c1279f488bfababc26e5e324fb1934f13e45cee7b331925f9f6049cfe46fbb68fb898911864fdf6a51f41a4ca3ea3676a3)
(u 7 11 0x5f9472b146fb0af488fe51c4c49e761fc4d20d3612731a9e5629cc322e2628d33147277dcf43e87db3c25cd65fa4d1ab90579471f9188b82826e4e7f14593a668b1421fd26a37db141767a4e91a1dcb32fe964bc9ea9e2754e5d55f61c9e0a24f1709b93a9c35937339193f4cc2ae2f3249d9ec9df701))))))

set_option maxHeartbeats 0 in
private theorem b46 : ClosedState 218 (0x120004c0000000000000000000000000, 0x2000000000000000000001009fff808000000000000000000000000) :=
(br 92
(br 90
(u 6 8 0x127308549861b410fb8a90da8869c368281113a4a4449e8249e5224cd32362b012c22be0e5160321)
(u 7 10 0x12e555415da6424e6fa08f541e664552114390bd50d2430745c142362644cde9985527caf4cc3c133075789922a86a2d36d31358f89b2a424e830d10e4bcc45048d49cd63612f33145a3cac60c7e2afb))
(br 95
(u 7 11 0x38d448984a9861b412826190f7dcc43ecb58dc04c11465687ad04fa28cad6183fab5f65aa442371f1f6821ea9d0658093a4aa8c8592d3fab5862cc4d61ead7d87f0d249c35015aa045692105b9ac3e0e1473712a56d1e2620689c8428e6b0f7a8879fc51bf61a99)
(br 89
(u 6 9 0x3ecb504ebee620a230bd4fba0c3c21efb9891b15f2be830f86aa493ad63d68e1ea9d3e9163d4c3878abc6ca0895276630f7d855d474de822b71ba8c344550593c056a81)
(u 6 9 0x132af698c182c8428f414ce0b2707d30e0a1071f2831387837d04c31224850d45502b58089986f61c1480a42b5838bb1371b0691fc5b619355dc3df6ad))))

set_option maxHeartbeats 0 in
private theorem b47 : ClosedState 218 (0x12000480000000000000000000000000, 0x2000000000000000000001009fff848000000000000000000000000) :=
(br 105
(br 92
(br 144
(u 5 7 0x2f49fa6e137432d72b93c042f52236bd4a693140cf5468238ba912a57a2467b07)
(u 7 10 0x26c3d61687a36a721a9784be370dae887a0707a2aa41531987919436361ea80a9d0793b048088cc3df643c52d0e82c9e0e17f3b14f1b86ad4404fb8282d6570109dcbe9f0d1679f88d1b68efb4385094eb55fc545f84397f513048ccc61afd))
(br 122
(u 6 9 0x8c84d582a785c9c40cbb60a4f0f14210250a9d3a5d8a108795d0750a757e0fb8c8a12b66b27242bee1ea760cb482a0e27ca35f84f4d6c15385e97e56d4f0f17f0308e0c4bdb28bd2ec1d4321)
(u 7 12 0x9ea442568157ad424542c30969dc25b0f4aa1416a872565a8a8119969750f594f61ea161bec1525ec664e284428854c942a717a29e1a43df64160ea96182a6322a69ea7115509532b12754c1d5ec513a46d225645ea8c3ba9c5193e40532b527220630ad483a465a909478aa8586bf)))
(br 135
(br 137
(br 93
(u 6 8 0x1a27d8fb3468e7709fc7c9abd6ce2e44cafc8d95eb30ee7a8fd8fb468e872ba618c16896b07172a993e21c9d2bd6727)
(u 7 11 0x8d1e42457e2f5a2a3196af043d855a08d3f4ce1ed5f615c89a952a123f41868a0a04a129b218c9290839f6f33511f9abf41066b3917b4568ad44f95e0b92da7caf418d12e5861423ed04b50cefb4992731435906d12fd463ec21cec3dabc31a8d4ec1))
(br 122
(u 6 9 0x1072428cb2c47d194e8688bf5b32c68922959684b4f23f8bf3891a9990aec21d461426b18a838f849d16a1839f62829925ad125afb5f86331447e5b0b13b4bc6450c9d4ec1)
(br 92
(u 7 11 0x86bf48391f7eabc5f9314ee1a12f3b4c5278f88d839f6bb09e907bd9743ee9a7ea7a9f1474d67b0d9d845c1e4ec11378c90717ea6c668a0a98f8a891ca98cd641ac9ba1e332f11a305518cafd219d845c1e4eb5)
(u 7 11 0x29c68c1c9d91f628c525e8f879256333b0957ecc5963142b4c5438c532cf23052b3b49d3183abc2057e9eab2988b31375aafc5496acb8c8bf31429d825db44152fd578466b2975ab2e3e050d650e5fad49e8a74ab05f632ca1142a9152b530412a8756aee0ec3))))
(br 129
(br 122
(u 6 7 0x9092f191964863f0509d25a918fafc2cd4225a90c7e0a23e3cc849d8cabc47e0a15e8312150c7e3247d7ec1)
(br 92
(u 6 9 0x2a4c115260a8410f4f60a0c93a3e9719668c1424532184994f982bf12547c46c04a3c650e32c3e8cb46d145fced2e4064e24f355160eb5)
(u 6 10 0x41c8f96a0ad1093ad56623249d6ab3838a2a4f19628a3c6596af1422b321196a93042a596978c859c0411950d650e90b2d6a49c0b368c9ed66f0a368854a5d97598280e7598f865c7d2e83ad57ec3)))
(br 126
(br 140
(u 6 9 0x44c46e273713b0bfaca8f4f5c91b89cbc619315794f2eb3b4c6360a965abc65b0c98a7613665a5eb2b999c7c5a96b52c796287917a609768d136972d5a327)
(u 6 10 0x1871b68cb42ec5dc6e62bf15e13141826d533137abd8a0a32ee4f3d0b95dcc5a3050b95a8c35fc340dea93058a29d722ec9ea62a36889aa42b9051cdd4b9aa72d15a89ba8ca3aed7f13))
(br 138
(u 7 10 0x26caf0872334789b2cbf18607da468e772b2b38bf3ee8e87898b593ab444e9644c97d057e24f0144e0a0995f86f469b440ad63228a87227472331f7dae41f63212e89a85f644c46a0aaf6289f9263bd1d7e09398d6a21cbfaca7a7d10580a2624c89d1ca7c7c89937278c9477da34999135ac3572c1)
(u 6 11 0x93c1489a1ab91054d85acde47eb3056197214eb506151a8626d105ccdd4244e0ac50952b30561a26fb14e5d886ced2e10e3bd1e26bf))))))

set_option maxHeartbeats 0 in
private theorem b48 : ClosedState 218 (0x12000440800000000000000000000000, 0x2000000000000000000001009fff888000000000000000000000000) :=
(br 128
(br 141
(u 6 10 0x85936b53ec7d8fb2d6be0a37d9865ad1d362d6171f051b4d864356b37292578559cc5dabebe2633715f55858af29b3108157d15a655444af4aaa5298bd44eabd3717)
(u 7 9 0x10291c5c6991785ca44e6924f541a78d39585d9375f0b559d465e1395d9034dd7c5196a1f76d122519951a4e52f4ecff518fc5434e5657e3e9b89122aa2a056a27ebb176af15e81a7e9b16317731469313fd442beab0b040d568a1968198b4e2f21))
(br 143
(br 144
(u 6 10 0xa0a2f130bb308ea275868b89d3ecc41c47f2c73d6587789ab42d483a26995d91349ae440e8250491071a0a04994e91345c9aa6576f5)
(br 126
(u 4 5 0xb095d30e631317248917265830d)
(br 135
(u 6 11 0x9cd8421cff412c2264cb12e25b3fa3bee630b0996083ec1b570674493a4f4548a9c411b4f4cb06c2234558ff5d08d4888d30e066212cbb2748912a6310e3eccba39fc9689dae9c68335)
(u 7 9 0x172fb32caba8c1fe1aaf13556941868912d572172fb45ec60fead0ff0d11ab9abaec96ab214143d3c266a36365848ca49b8bbabcd451cb5eb03113489133d51a25c7aa1b4716a22547374d8a3244a8c36171b))))
(br 133
(u 7 12 0x4344cd3cb53ec989315acc39689892e4f44098b15d124ccc68f2d7dc3c9489930e36898fd2624b51249c6e1b370579976b30cb590c1caa8fb44e7a4551b4b61a4b5ea12afb1230d196556272125a56c954ddeb1b17a658817ac3e6317)
(br 138
(u 5 8 0x4f61f4722efb097a0a5214f3fcd4d396860d3c8999626cd35cd065e52425a7fa4d8e2f0d)
(u 7 10 0x98c1c34e4248bd443e2614f7e9a70f86a4c3f61a7d83f61a12b477aa649691b4b68efb878aac0c819030f1eb212061a729879454c4f590dac5ca1ab53ee0e48469cb490a1f3125a7d92d7a92d86d4496a263f61a23448a6deb291137e8b94c5130de2354391bd6425449b21ad396cf62ebb)))))

set_option maxHeartbeats 0 in
private theorem b49 : ClosedState 218 (0x12000400a00000000000000000000000, 0x2000000000000000000001009fff8c8000000000000000000000000) :=
(br 139
(br 122
(u 6 9 0x2172d091d153a6093d908793048fa465b03151091beaa29d98a4248416bc1d3cda56d5f5142e5b0f)
(u 7 10 0xc103ba35224bc80c94db15046922af86a32fd046c043f6a269c66060ab3f06d5292e4db4d962b64b4fda7c6497ab64551ba7c044bd2381c1d5f4509157852a465a1b496a76421f72d13a86abe1f3109eabeae47ec713))
(br 131
(u 7 11 0x4cabc1b49d4ccc418d32a1a7ef50634fe6218c4ccfdeb2d0da344b9468a54c4f515e7ad153a1733b44d6a14e68cecf5608b944cf52627adac7ad743193ea72d6422d65396b3b14eaf26a4ee8629cd1a8bd65b0f0b55c85aa4aa52e6761849694390a6496b45eb03)
(br 135
(br 137
(u 6 9 0x119a3947689dc18a813ecd1126b5ab8af0ec15b819acfc464f2b3232689de8e87051cfe27a993e3049d13a4d204eea7)
(br 122
(u 6 8 0x11b47c5297748cb4609224b53ad127e51d2e09735295032424d43a6447d3211986a558203693532874e8d342c8d89f8fd4522a7)
(u 6 10 0x31453c3453d4f1907732d4e7dcc408a9c495a7a1e32868870ee318c5a289d98c6465a630d53abc3f6624d531a78c12d67615f4f1828acee1a32df61a2fd11523268bf50f4f085ddd2e53cee3eb9)))
(br 143
(br 126
(u 6 9 0x15548c54453c6d57979519ec64a38b5272d1ab8abb1e77123aba7d4f131720af53d8c53e3289d5d3226c089b199d51ab9558dae5a331)
(u 6 9 0x53ced131559c94796bd4242ab9dc4ca5c1b5a24d532877ac0c29cc0aa357368675a83ba352248491232a512e46d4e46d6ab99d87dcfc3b8871dec6283359fd1c3ed23b1a9c9e8a7a188762d5e2715))
(u 7 10 0x22b190b529e2b0d1932521a18b194354e92853e2b01a2abc81a424650d8a91513d81a2b013ee8a30503232fd08d80a32122af86c569eb924215f197ecc421c77a394e51ca755e2a077aba4c53abdfb13)))))

set_option maxHeartbeats 0 in
private theorem b50 : ClosedState 218 (0x12000400800000000000000000000000, 0x2000000000000000000001009fff8c8200000000000000000000000) :=
(br 105
(br 138
(u 6 8 0x51496d3e8e51e77191865cbec06150a9eb2102286b33b5789dc64061a0d66770d5ccbc52881ad4af5c8a3c068b17)
(br 133
(br 87
(u 5 7 0x11916a4ba8e4ad4f2f16a4881f68a98a5e4307083619011f4c5a28912766317)
(u 7 9 0x25a5c53d648cc3c8ca1b371fa24d3a25523310b520f213f69610eb5819213f52eb91259b829d824954f4ecde3629f394661e2047da847db049287753a465af523251df625625e7f2d8391b16b031314e83bc35232d9b97d0d250a06a505d4b68a98d1e2ec3))
(br 128
(u 6 9 0x16b25a2c1d17062abe8a28a9d988b913a5ab0c609254ebd66f1b05e86d276baf58d8f530e0615f450af3693b310a7919259fbd60e16757d1c28e97574da4ecc62f21)
(u 7 12 0x30454487cc5024c4f55084e61ef560887a2ea548cb43d61e83c84fd1ea10d529b50e4b8fb8788ca64b59b8b94c4f5838fd172b50775cb0443df6839ea4b50f86a454e41c296761c4c1a2a63192329b92183bd53b2907ad4636207451eb3987814f2f4de36f560898c65fac5))))
(br 96
(br 122
(br 129
(u 5 7 0x9b0e24da748cc04688466ae9d4ca2ec5096cdda24b62f0b)
(u 7 10 0xff3b3ed2e14f49d0d359cc7c29b19a591f9cb145363208e2ea5c29da27dce65b0b26a8c9194e87f0e627a6c2777b1dd2f195389b4660222e14737ae93c43917a5aba6114f3911740966978589bc646895d53cd42db0fa391f43d4e0ee7f14ea39bce58b1b))
(br 137
(u 7 9 0x15d52c39abc286ae8f82d957572af1f57c544a6768f8c5a593515e3e90ec59c8438ef571f7470f67d956a78ac3c4c96a464ee2521de2b2f47d4e0e68ad5d4918b0f22a5b6722cc77aec7e8e0ff012ba9cc7e6f1b)
(br 92
(u 6 9 0x2056b1512610e9325ea739c6c57c3c039a1e3f194993d80c0c29d5e26f1b119abc3d274515e41946236819ae021371b43d4e47d030978fa170f21e8fc55273b)
(u 7 11 0x28c86a6e23315139b3c363f1b04ba9cf64351f41853dad4f3ed270f0c5859193149ec04d64650749c0c43e3211b1b8090d22b1912662d043f88c9f52699049849c56da7d8c8454fa938688d43602b52c68f8b3c7e3687a9e76af))))
(br 126
(u 7 10 0xe70f40cacb0c2731f87c4c4641dc9729e3f596189bc351920a30e1e25d5d8dc7e62137a4a4c0c337b288acfe92a12168aaf451caecde3656d3745e7f1f89a8c97a2e1234f4c61a45431456398a15062b2f27317898154795092224d734f15590915488aace543131862454e4e5194ccc63eaf)
(br 129
(u 7 10 0x80a1c49a030720222446a4e7e11b018dae48a822633598f86054290c661626f1b28226e0e8b9459ba7602c325e42d4f3d63e47c42e5e3d63f774b8629272f08ca1e9e7ac7ece464b923209185d3c92a535b80d141fd2227b89145214ebd62e2769304ea6deb1f15d5aa421fc8ca4e8b013160eaf)
(u 7 10 0xa28fb514c628f133fcd4a89a250c643f87fa186918c44df628f1346e1c8695e61947899fe6a12ea6a433b8cc7c5c88d1864d6267f86844972610c6a10995087b57a0633151a22e5f64b4a2abc2bd02b917a8a8a14bb0e330b)))))

set_option maxHeartbeats 0 in
private theorem b51 : ClosedState 218 (0x12000400008000000000000000000000, 0x2000000000000000000001009fff888800000000000000000000000) :=
(br 101
(br 135
(br 83
(u 6 8 0x6f1ec6311a7715251502263131671f3d4830514254850bf4b5898244c6d32d65e2b4d32d6425d030aa51a12c6369865c56b1a85fa95)
(u 7 11 0x4f52f1f12b19086a33478a9fc3b9133343cc64e222e8f122771870d4f2669c5ea4141534137a2e5d132cd5c84c9e48ca5c548f28d5687ac5c8b1412582bd04f20ff0769a652abb082b4d5244e2a2550544dfac5))
(br 131
(u 6 10 0x12ebb0308954ccc5763d482cc54e3343367f012aa18451efa97a6662bb0809b662a790b4c1e4cd3f807d6f46c8c971324844cd54b2d35d98b03)
(u 7 11 0x2ec9d9238987f66c5425ccdac887a7c0c14750cf5865a8873f97610f3310ec36289192e4b10598a268d10a48d233d53bf41e4cd81869dac69d1c89b26160549e68b030a14fe26fd62837a47134cc157b9c8662d353881a2a44dfb2323e971137eb2492a62404a2b1531a7b4d7717)))
(br 93
(br 131
(u 7 10 0x1050b345c8c919234b95664c844c5720eea96283ba9e5a2647aa9c59c771333f4788d98ae642d31922cc56cb459c652e5584951eb9315a608c47d6c45825a35329b1211fd1ab391c0c3c8954c8c305f3c91a9956895152c30f260a2d8a12a5308f6991a9911a8b5c84892f43b249725e53c3b43a354f0f)
(br 143
(br 83
(u 6 9 0x40a747aa645ca4443dea9724e899fa10f3d4851318b152b61e8d04ec04464dac58a9134143d6fa8aa1e1e315fac9)
(u 7 9 0x8b9322424d1c4df0310f909524888ac1602ad113334e2486024850f7aacc1dd3a3c91a1e4414953baad5245d822730f10280c54fd64b140cd478eeab25cc216697235320e2b310219c9746a6c91a2e11348c55210ba4399b0fa09dcdeb9))
(br 135
(u 7 11 0x15b254a7c344a818ce234cee87256b6f5131095468f34f86947121a0a2f3d027663175051a3cd6c14461468953cd3deab328e5385756727242133415988d53d1dea53c47851f02466ae6f3bd0446a9d7222c5048f2721c46a9d8b13)
(u 7 9 0x3d424a4cc54b649643011ea26e034f0c58a8a753c3162b4191941494791015998a6f8288f3155628292ae47eb1593131928c83bc8cc929eb6324d321a324d380a6c43466bd592b3a785599327064cf57262bf62717))))
(br 105
(br 131
(u 6 9 0x49e1695c848084853ac35092b152c953bd4669339393f4cc22ac747909218585496b21498416164dc9c859372153ae429c77938c94082cc9e8a26614f0bae89da8c9d52c5)
(u 7 10 0x24c8ca2ec51ea25ef58593d2370d09cc1636f50f5087b3c06363d6172709b4658a80c5e9ea722a11e53c2dea31462c2c24d7262a3c62a6c2841d9f4c617f5192a3b47a9e020a292b6724f3d53c043f6320a751d9d4b80b162f2b))
(u 7 11 0x2070b11e9d20247cfe40481c1d3aad10f7aa0e207192063259b27808095a7c3deb0b404fe40481c1d3ab31272024b5eb1f8d81671f8da16f58790f7ea9c59a3e8388291329e33272270f0c9388c94089ec3c64c151950c7dfac5))))

set_option maxHeartbeats 0 in
private theorem b52 : ClosedState 218 (0x12000400000800000000000000000000, 0x2000000000000000000001009fff888808000000000000000000000) :=
(br 105
(br 135
(br 122
(br 158
(u 6 10 0x5dcb4485861234b662895da740a3dc53196a423306b93d45769129e90842dbca7ce4208e2bb9694f3ee4ec1)
(u 7 10 0x2e4b3b0c2a632c1086aa57226f2d6197d534566aa22d81429532d17926aa24bd0530c35833315b24efbb38c18289ca4ec12ba21d3a86aa65ec509d8c951968713044668a9cd9d2a4c50782883d1e42bb))
(u 7 10 0x13d126508255215dcc59625b190951ad833d4ed317da944653b42942146262812567a851460f519254c19ea85f6c31f621b291833d0ee21d169320e7da1a85ab93d043c66a63b843d3c43d0d170d25e45bee76b9))
(u 7 12 0x4365f4f13da7b0c51a5e32e4232e5b3109ea144fa86022149f0a54293d50cbdf7270619772518241577237a90520b5f2168710b82831a467a04d4a71e7754e9e6f0f582a3c5252d3d5172f9381279ebd4de3d51f5f4be4307))
(br 93
(br 135
(br 122
(br 150
(u 6 9 0x438c14ad64ada3f054843ee1653e4f3d2165654614193c7e0a90dac6090e42e0a26446a7457e4ec19ea424d10e091469ac31a66879e8c12a64241c2a48dc5a4f1f56e0b51)
(u 6 9 0x4851a91145485222428d54a2c21a46ce52214682d45315491f90c6c9e8c52a60a28a909c556224714b8489514850f7d13d43a26fb46a742557a4e9394d61a26a2764e331344e8970ee6f42d467ac1))
(br 137
(u 6 11 0x32cbd046a14469a6766597b750918a8b52368f871479d97a2d52126b393f63f1b11f7d88d6898a9d0bd55992c1)
(br 92
(u 6 8 0x12753c5a97c43636609bc3b90a6288b1de1a83cec0e287ac8fd9ea420a9aca8d05486364342fcf5831f)
(u 7 11 0x968a1cb67afb2622be778fb449684ad7e3e1219691662c642367b0704f0d9d91b1968b18a9d10e2547da1e7a90cb662a508fa758a2871941c4884ed9e6227d53acc7da212a31cf4306b254cd31f2b29ea144aaf5f6c3))))
(br 126
(u 6 9 0x28a93c6491c4c1831920a91c4d724c513658c12acc962849eb225e629b0951a6b298b0c828acb0c9ec9e5a912be546468285190f518cae5a31f)
(u 7 11 0xfb0f5649f64860a415218c882bd65b1f00bd51d7e7afb9388708cc04c5153abbeeb2c31195292321a975ccec4e8c96092327a19e6afbb1941414fb8dc4c32460c158a1599dc644eea30517248d06022c72d2b2b3a8ca0c4ca0c14609233d7dc9e3f15)))
(br 97
(br 96
(u 7 12 0x12768c7c4cc80c9e3f1512106facc147d8774acdea306f20cab3eea6598ab4f9fc4ac12c9f6751a423243d6ca39d660a978fc6c47c51a8572085418bd559fc4aa5da2464a3233130634b869214fe51cf5f60852a6a67f10635ccc51a0b0b26a25d3985cf5eb0f)
(u 5 7 0xfe4bc7c89c3c4b850b1437830c6d2ed18fa1ea3))
(u 3 4 0x48445c4e1eb5))))

set_option maxHeartbeats 0 in
private theorem b53 : ClosedState 218 (0x12000400000000000000000000000000, 0x2000000000000000000001009fff888808800000000000000000000) :=
(br 131
(br 79
(u 6 9 0x334304b5818972750166b0c7a88d5c891ae64e1172325cab172b581866b2c548a560b142db274889544d8648d357ab444844319a559f887458970ee8d60ae61ebb)
(br 75
(br 105
(u 5 7 0x40452aec10190af5eaa117a4bd76cb12748494cbd2611f2748576b9)
(u 7 12 0x40c3fa1ecd059b053a11f59a760623e87a2447d0f59a759ac31662655a2659623d1f5c818d32ad11e8fae447df6b393823d73452333b246092dee3f2196bd45989ed7c5ccbd1e21c9ed7e3f278183464ead0359f7275696619aad2ceda7109d68a5433676cb0aa117271833b468c138ae61ebb))
(u 7 12 0x9d93c0c4ea02cd0fe4d8b94682453648d56b91565aab4b3938485ea5c99b230913465a0d135c9e46ab12d66ad6062ac9d3145aab4337627156c6192d7a99a9515a62c4c908aa2aca99f916b987aec17a5da6dea1eaa9628cd4642468b251770f1525a8bb66c9ca3a7e8592612fa2c0cf55dc8572d3)))
(br 135
(br 75
(br 101
(u 6 9 0x1731f3d4fd013e76935c986b503fc362a0a3a6f2d98bee161fc9e95a93131298fe30d2a898fb34668fd2627eaa24bbb87ec351f1a2464a8bd687571a222e868fd1e76bb)
(u 7 9 0x8f21a1830b7aacc509462847f2758210485a0d9afb0b97a90d13d5c895182b9a1bd566276b91660eec15cbd43d67a30c96bd52a0aa4c63660bf572d18f849d5a09193ab6da7119a5685665ac33d5a2951593363e7aae5f6bb))
(br 101
(u 5 7 0xf53f4d3019d13378f90d8ab34898b968913b3a2ebb)
(u 7 10 0x3ec4dc51bedeac507da262a3453a34d8ac30cd21e1a504c1265ea3ecc32b6f502e8dd3a6088143c4d8a12ac32b625b1f4abd459d222050e1eb3d26b1f93c4da2146550d68b1667db043edeb1713f46c9a819ea8723e2ce2e30457e3efd689dd72bb)))
(br 145
(u 6 9 0x33431596d306596637a788fae4e63d450e027aaccfb938fd0fd469a73d4844696acd4d88d1eb272c69ebf626bb)
(br 181
(u 5 8 0x19662b4c699157d8b9334699f77740859d3c73167270f29099a9b378b5464d31a68abed4abb)
(br 190
(u 7 12 0x334d31724d8b926c722e49fab69b46aec6987dc9c9b44d760f0cd19a5119a5719b411fa66d7d866987ec6459ad465b4c8abed768119a2d4fb16a7d86c5a9f63f16a7dd9466d7cc62d4fb16a7dd945a9f75f2e996315a62d47ec6465b4c8abed76a5)
(u 5 10 0xcd16a7d8b53eee22d4fbb28cdaf98c5a9f62d4fbb28b53eebe5d32cd316a32da6455f6bb))))))

set_option maxHeartbeats 0 in
private theorem b54 : ClosedState 218 (0x142000410800000000000000000000000, 0x2000000000000000000001011fff000000000000000000000000000) :=
(br 104
(u 6 8 0x1ae7ab1c439455c9357aaec7a8f511242876ce0aa34b5c2263eb93d6a210ab91af4940c9abd4bea3)
(br 99
(u 6 9 0x126508a15288ba151557c4c2bca18b9354bc52ca52110b1b4cb5c579f6434378c3173ed42cd14e2949aa862ef5)
(u 7 11 0xcd25c526963367ea319abb2c6aba7eaf0555746093a61998d74c9860fe43aec20c6ba286bcd69ea30ca41abe2e14657a6497b0c3d5465d8ab28d9a48d4f57c5cef030a197a6e11f4bdaea32ec06d6d9795d8fabd327d897abd863d43f92ecd19a5b5417aa8cb1a267aaecb18f591abe2eb3)))

set_option maxHeartbeats 0 in
private theorem b55 : ClosedState 218 (0x142000400800010000000000000000000, 0x2000000000000000000001011fff010000000000000000000000000) :=
(br 145
(br 122
(u 6 9 0x237675190357cbc59d4f9ac7c46ece9a8b1d9c9f9089b2ac9ec6cb38bebb81cdc8dcfc5555d14f25a274b519035797d29e57d9d7717)
(u 7 12 0x17657914466065dcdc4de425cc9bd5e1a167510d3abcae3f312b2a883d8ee2fddc3690b6326f4f5c96d314654888fa9d3717af74d92f103a7c7c8f98f3f57c745a84da85462858e2fb1f5d8a358c63aac5e9667b2ed5f13))
(br 82
(u 7 11 0x7723e2143b6717c2ad8ea10ee3296a40c24efa5a876a23045592149b1d434b1032d8ee17d511032d951498c13bdf4ca2065f3c8b35a8c115661c1e9a53949b1d433722e2ec5dabd66243650af3d92757147a7a2f496391d06babc5e0719)
(br 73
(br 159
(u 6 9 0x2bc6523a792d48ed0446eaa476825f172989ae5563b5115e328b32aaaf3c96a750fe5a8d75192ea1)
(u 7 10 0x35e9644d2ba0bdc9ca624ce3a949552aa7da866b1f0d62bcc79882cd0e3bd5c57b1e362375b15e6bd5c5c90e6bd2d2f2f26214f8de3cee958bb5991335d8e3d4d781cdc3dc6ba8cd33b9451ef1312b31958af35d8f47))
(br 55
(u 7 12 0x51af42fac51969e224b51774f439034dc745d850a8c2daed3617b7d1d523130d12563e5eae42ce0627f1729e4f96b9ccdd46698a7d9d76f50b35a903608559675b17a50cc58ed723e456322ecb356ca3cfc5da9e4be7331aa83f86d3acfd154c682af)
(br 154
(br 37
(u 7 10 0xbd2bcaae049723e7a95e47c6b922bd1173dbd4af0ed9c5d91da09310863bc76aa2e4d79b897c748e981a7c5c47531aac7c0e25f1d2b7172fa4c6ab1f0ed4427e28c4c626b717a091345eaa3d5039b97c25cd6448bd254fea1)
(br 28
(u 6 8 0x5f7aa26912c62ec5fa7a26b91661fd8e1ed822a2413dd46d717a599551434b5191533da6c32822627f2eeaaaf)
(br 80
(u 5 7 0x2542e4c2650b37a91547d538e91f98a1426d3e5997a55)
(u 7 9 0x186bd3d49bc0c2aa875d89b30da71f2bc2463a8b97d2d457d563e1aebd3d4439871f2bc67670aacbe3a2ab1d8b8fb23a98d563e14ebd2bca091daac0c196fa5a83bc7531aac7c66474adc5cbe96a4c6ab1f0ed448ba2645eaa2f5f63dcbb40e6e5f))))
(u 7 10 0x3dc54475a5aaa4c6833f2324e6ab1f1ea5e90b4763e27e59b5e0737059aee3e7a9195055e5554181cbc44d7228dae17aa3618c30eeab18e7b578af14b6094657a548f9ead126e95a7223ed398af4285ae57b1c9747))))))

set_option maxHeartbeats 0 in
private theorem b56 : ClosedState 218 (0x142000400800000000000000000000000, 0x2000000000000000000001011fff010000010000000000000000000) :=
(br 92
(br 104
(u 7 9 0x10344a6c9723e24dee28a7b3d4934b849a6cab81b041121db388511d1c8d289a88f540cbea309ec8c1a6a3358b89340e5e59c19a3c89c366e58cf72fa4912a4496353c6624d9cac90a2d51246d463ebb)
(br 94
(u 6 8 0xce4bbec1cc9735c5c2449750825e3efb45d36d306b285220d66f0ca612a2a742a8c8b8aaa154eaf)
(br 74
(u 5 9 0x66a4c8fa067b97646d474c526612ae10e4bcae3efb30c40d1f449622471b25d7717)
(br 79
(u 6 9 0xbb28428cc19a81c9951936a240e6936089999c289ccae9033d4526d5da344d63e1425d1bc5aa4e9616b351bc5aa4e6e2372f0f51a9358fb050391a4417ca130a2e7d85f5199a2b24d2849340d6a79)
(u 6 8 0x15e855091aa7094b36c64d539898aac7ca1246afa7c5c5d8a5228c2618588b12948a294c31730cdb03)))))
(br 68
(br 102
(u 7 10 0x5061a94c5c35d3e17a9f18e1897a4be1aa1a088da7ca5141a4a862e6f0a4af542292c7529172b32f47d66fb07da96922861a2829ca52acc342c89329463495993919426e4bac88d92e829b23aaca5d7ab5)
(br 107
(u 6 9 0xd122e50b045089e9bc618b9a228e9faadf6c71358b814d25f63049d68a8c6393520650a956612c4e88d4d9bd7ab5)
(u 7 11 0x14129c2f4958fbec31d4e18e5f285f6a502ee3ed140eb219495a490322e689f6c722e4663ebb049d65a2b543859d24accd47bcac9ac5c6896b3f22f034d9351766391463ad54b1d0509bc5aa4d8e0aa8da637d5d8a317d2489f2faed364345d9473916a1837d5d94749488cb0c77d97c16b4963a854b13)))
(br 80
(br 164
(u 7 11 0x123150d20ea591a6da53c5edb522d70b246459b68d2454c148c4c174c1b58fb0f2b549a6b1d12214428e24a3ca49218efb15ea730cb24e47326a1dc95a3a5cd33106fb58bd31e8e1666f3f9413ec3cad526cd095348c114ec722e53cdc63beef219a639aca71481963a6b24cb331d6aa5)
(br 148
(u 7 11 0x9195caf4cc24d9a488c51fd4a166dad713366d3c8b8c3c282be2f3d1234ccaf8bd352a22f3d909799abd48f863964958d89fdcc3794f5786cc45992a27e9bd771e52971484a0a54174956085d59d76d71d)
(br 140
(u 5 7 0x22ef547495dc422f4d7aa3a950d734a3a45deabd0692962627299d55eb21)
(br 156
(u 7 11 0x59866c5531be9bcb2a5e1a6392c69aa0a4c6391525d7a4ad1c8ba622be267ac8c4a9620f589a550da09e491966254f62bd4a4c56248c4f9675f1464a93f33246af2882be26913d6825921a3ed176387b25c8ba67235e95557535133519a657d352a69)
(u 5 7 0x351a59a48deb3d2267ac842ce82123aed04b29086f30d2b1d)))))
(br 104
(u 7 10 0x58889d0522146551473f3dc35cf559a469d2cce412aa33051a556b2691217a82fa8cb5a4889d14f59c8b524240e3a525033d6369197c6398235d6a75ac9e44e840d3a6b25d362369b899862345995960a75af19)
(br 88
(u 5 9 0x177197ad9c2e9d47a9144da2645e3afb18e15f39aa824ca6824ac57c5e32a70af638aa9663ab5)
(br 72
(br 148
(u 6 8 0x7922e61a354114a14b1730e067708d092b51e4e224649924ca274a52d452a6e91b34b29f19a2487514acd1f661e44f251c7ac8e8295)
(br 156
(u 6 10 0x1649d31452a1a77079328b38be669443c96b59504b29f066a3430d4657d041aada86ad4b2bd06f574b25f4ca14b1728e6f1f6c33c824c4c91c5e8295)
(u 6 11 0x1214fa1a19b411aeb530e06790a53b8654f95903788a518b9877d5052a234d217a1a59a8d033e5f594fad44bd3116b37ac86b0bb7d8cc7d97ca37d131be917b3d04b349)))
(u 6 8 0x13ed747430a6d486329d1295989a32a341965245c7781838c648c964669e53e25c8724d8ea50ca288512346691a49948f50f58d8f5a39648e9ea498c8579bc5794b173ecf295)))))))

set_option maxHeartbeats 0 in
private theorem b57 : ClosedState 218 (0x142000408000000000000000000000000, 0x2000000000000000000001011fff000800000000000000000000000) :=
(br 100
(br 80
(u 6 10 0x22566a7b34528af0ff532576d598cd7dc9c9795e4fc6f23df653c1f8df2f116af53c4c16966cf64e2e6812828cd265e52452966522966a6555d0e71790b5c4f5292c91940a6af5)
(br 89
(u 6 9 0x97a944c94a27a3ea969285066c9ebe3367e3446b99b4197a4c484cd1febe30e5f0313f49d2f58844c5d4af5093a4d6a52827cf493a4c93a9d32af)
(u 6 9 0x7d30c4bbd411ec3528a525d035a93749d3f0a0a26927acbd5614a7d57b5c1172f528d7499352c49a8c236a95ea216959cc8d94595c54458deaf81f5628b91c9d5ea7)))
(br 80
(br 122
(u 5 7 0x224d3242448b12ae529ccdc2ac49a2f1e22f434dc4bd6741be85ea5ca6a94a6b068f19)
(br 82
(br 125
(u 5 7 0x5e43cda449e7b190a7a5ca44fc564c98b390ab4494e1e5394dc9cc9cd6304ab2ccff49)
(u 7 10 0xa74f13e3fa9e8bcf4478fe37a2437cac25f79538b332d6a44e2e32e9f2303fa9d5617c6f1fd66194a7d5c59cac94a721ac5da4a9d17370a4cbe3a53ca4cbca59659cc5e264848714fab9e5ae15f9e8a71ae931712aa4d3e4f19))
(br 102
(u 6 7 0x14111337112a08894a493a2f3991b2c37849aae821137d0de3fdae6e22646b31239ea3a1fe922c44fe4e919fe7216a812f440ce4409665ed2512fb)
(br 87
(u 5 6 0xab34c40a8f191162656611993ac59632c15cbe40a2d4f23)
(u 7 11 0x25eb33ec9fb2c2d5964bd664fdf61499f93efb29e3065ea713d4ae7e4ac91c665eb33ec4c3ea3a089439f4a7c742927d9e87db9aae821333153c2ccfb3d0d2524fa98a3a899b87753c27f7389a240e5573d7d98f2da8edf44beda348c13ed1e32d72828c83068f19538464df2f5994f45c47c9df6c3)))))
(br 140
(br 151
(u 6 9 0x306268310e61b445295e52c7acad1b418f5558c34ba9c21ca54285aa9526578897aacc4b9463c84ba2e9651c5252e41a9e3622556d7)
(u 7 11 0x2266bd1c1f4a5899ea40d1b6bcdc44d2124281be844d3457b068e2be46074559f65f15e8b52c5c6892b32e2e276822b213a57b2f265f14e59d9c2c54e598af65a2d6a13e35d5f175055613acb2f42951260d25f727))
(br 90
(u 7 9 0x7d126b3093aca52a71279c8a59482be265915f2953ac41267d899aed110629493a2641041296268ecad6699166658cb196878e83aacccb1267d196a58989710d5254ab36681c8de52d2459c0c297499494927e8193889bee6acb12f20a3a66af5ae89)
(br 125
(u 6 8 0xa54cacca08f2b10a7186b34c9692d279528aa879a0a650b490328f2a54493f1572758b2c66827e2666a25aebd)
(u 6 11 0x14a6695e1ae9916617a896bc5c265691e844e2e89264caa71ae1e46ba25ead19b87a92a792523147ab44f2b10d70fa79a4a0657a6445dea2744bcdebd6ba2682ab1ea578b1658af3d54ed3))))))

set_option maxHeartbeats 0 in
private theorem b58 : ClosedState 218 (0x142000480000000000000000000000000, 0x2000000000000000000001011fff008800000000000000000000000) :=
(br 90
(br 104
(u 6 9 0x565120f35948c745189da8cfa29d231303cd65352053e2252e47c8c927a0c0d46d708ec9cf74991b5391f4752710e35ced2eb9)
(br 89
(u 6 8 0x1c42f29435e5e9b941939044855e38c649b89bdad5d9e8acc8632b90fb5065e9b8a39f8bd4d494a6b875064e89)
(u 7 10 0x10322cbd0244b28b90a1a5ea9c4660648419489a59278cc0d1614a83244994f840d06990cd4ba257ad711248e7a264af25e064ec4eca73d2768914b6bc0c4ed279ea3321459190539a93d46642932bc6bc0d3eb9)))
(br 125
(u 6 8 0x8a92f3f126688a75ec6c2c57a04dcdd171b59b344de1a19a25d62b95eb4c328d14b8b326a9cb463e11ab311b89b466ebb)
(br 105
(u 5 7 0x4dd1f20609b51a657ac50995788fb0c9ba9e8b4dae44dd1f9089dae49dc7e1aa7)
(u 7 11 0x9b4c826d332759a8c136b968b04346be1728b172d13688f26cb34caec3e8cb45893acd324854eaf0b932c9924286a9ebaa0847536bb14e4db05a297091a65665e85cc9c97e1d511a259c6d760b94f946d160853987215787a97a81a8caf4182b32f49d87211aea0c0c26d7628ca7136b960b452f19))))

set_option maxHeartbeats 0 in
private theorem b59 : ClosedState 218 (0x142000400000000000000000000000000, 0x2000000000000000000001011fff088800000000000000000000000) :=
(br 107
(br 100
(br 87
(u 6 9 0x49d5d4cc294c14551717041196bea09413b8975043c99b5f45c34278936688351c0c669464855f4645be4e97d04ea1e4cd4991328d4eb3)
(br 81
(u 7 11 0x13749c7aa07171a28bade8f052b0cb5304ff4f2de1dd3b40e8e9991e45c55d048dcdc869a2fb2f88ba2cb52368baccff3f060bd4818b9490ef3b8691707f41598b32369768cbc2e5599a897c6c32d6e424863216a812cc17f065385f5453b3db466f1f)
(u 6 10 0x8b55846d4341116284ff1759b3425d662ccb60671fe364bacd0a13353e2a9fa2c4bacd96087449324bacc1fc8b66a429b81ad4136a525ea7458284ff270ff1b23f0312f6193f2431faea5d66c1)))
(br 140
(br 96
(u 7 10 0xba8985d44e92bd23e44d7a2f6ce26692d12961bca551e4f1722a25f59a584f97a49d5f595a893a654249c22e8e1177b14f1b52e5f5908ba3965acced2f2109fa5835d24d19e86d29e8fd24d1519474ee4303)
(u 6 9 0x5654713e45d03b4a944863647e0624f5f1164bcbed21736b206a509797d670ab324281c54285861030327647d4e49c8572172972b247d02b368a8c4c849c8572af))
(br 125
(u 6 8 0xa4a254255af46894213f8ba2d9619a895ead4538a16196a2842261b3b5ca8c27c95508a494677252938693b146936891513f314757ac1)
(br 90
(br 165
(u 7 10 0xcb197171470313b81b444c89729c27e4f7baad12bd25e2e489529820df5f033478df4f4be2a28e8f1fe7e8b1173465e49d2f378d1127afa24feb314211b455433d0b98ad3ca6284bd0fe35c0cca2f5a29f)
(br 155
(u 7 9 0x97acb4426d3e5985120459d65a25b0b35c88925c46eb2b368a1427a4dc851622c9b4f89b59a844da7226d321599aa3af733512bd13d8d8d12b33d598a79ed3b27aa0c6d464f44cc84cd18246d1f44d653703)
(u 5 8 0x1474d44ca5c524b23c87950c544d9321e5a2b30a14099614703688106b2489358ebdc4db357a89)))
(u 6 8 0x5ca8c40d2624c22d129b5e88959b343d5461329b5e89b225660c27f25d3e1fc6f1292ea7d16c10d10d18fae54627ab966862a8ccd2be82ab)))))
(br 123
(br 101
(u 6 10 0xbd15b8b853ee31745848a257a6892925d1509b8e9a28ba2682b523a2f50d95a3e12f1d8bb4c25c9389d2be8a8b8b895ced13869a2c9)
(u 7 11 0x9ba2eba5a85acde1a2bd1f8bae445d1a47d565a8579171715f0d64a9c899274b8b95a890ae592d10afc7c1de1a68a9d92c311722a60cae3a6184fc7c8b8c195c741775f8fb0d4e14f4f1374d89b4bcfc5ea3c44a6e9183bc354e22e81254bd4bc7d72d3))
(br 87
(br 139
(br 105
(u 5 7 0x1029ac744ad1f5c94e2c597451969f8a7505698a82c6064aae6474f)
(u 7 10 0x10252c6453966c90286b97aa5c5989511ecd5ca36461026f08189c8cab246978c89b1238990ea72cd92bb1664094755858a7a49e435f5059224f211671308352ac6322752127a325ea29d4353d6793ac4468ea58b3429d6f0b645d1e4e10319ab91f9fc4e46cb))
(br 147
(u 6 10 0x9546c8c254b181a431920659b245388fc6411a970c6ca4ac46d957b2387f5ab2566c30afacd9240c8a915a3c86320b18cc0c5d88b9987f5a88b53c8646cb)
(u 7 10 0x59c8490c3419a9729c2061b435867759d7c4c4da19c773d8c329d2e29c8d1473392e53ae44c9862554e77afb4c3b94e12aa75d90d334b165c8c5ad661a7674be5618767818a3bd459a2a2c6c3a6cee4319)))
(br 83
(br 143
(u 7 12 0x49c8c8c93f9212552e0de4bc6493bed46c31512cf550ef7d3291a5a8b31673523a4e627177d832d64acacea316353e6b2f2c6abc4e460d632ae46896749123256ce97c5c938979dc863244d0d11a4ea46d108d2e4a53b9eab364aec6194f30c58a4317408b14f89b182f515960b0d2ad3)
(u 6 10 0x29452becc91f6a308f93b2c558a5cbdf622d925452744c4b8415a852cbdf7574291d30d7a44d962c723246972ac47b25eabb29e285863063ad3))
(u 7 11 0xb5295350972aca7c0e46cb19a314cb8eb4c5a8cd44ca0e54b4a2b1d23e81996810cb22df622e32a5be87db04b31666f2045a9f6a5b58699f74d4566a1734f167bf88b478fbafc9c09f75459194e88d60c4e46bb)))))

set_option maxHeartbeats 0 in
private theorem b60 : ClosedState 218 (0x40102000600000000000000000000000000, 0x2000000000000000000001051fff000000000000000000000000000) :=
(br 92
(br 94
(u 6 8 0x8b12f3312e92a2f2128c25e6612ea1908bf519842fe660f7add050546546851365f89fa6d5e4c44d08a9098d3f4b88c8bf3def75110248e0653657694851e6d)
(br 129
(u 6 9 0x8f10e47bdccf016cf35d0f335a28f741ca197f1747e42770f2514b61e4cd90850b3c50afc49abd6a8128e32cbf8b85fa43358393f33cbf1028f7b935465235063e6d)
(u 6 8 0x2e6a119e33e573b1fecb1fe3fc9765861cd22ed413ee8b1f40c5c32dfe1fe7bcecafa822435f34ab71f4088fad26d13b5063ea31fe8fc84ef0d)))
(br 127
(br 101
(u 6 8 0x90ac50e47a2c2851ebd02ed3321939210ad3cd162e9f13ab5a7e448510b14597c43a25422971748c49c9c43cfd32c7)
(br 95
(u 6 9 0x3cd245dc7c4eee2608508a7871137140c34998a6608f759e6a2331f908a11f71f8ba7c509324489a4e51922499319192249947af423781268c6c7)
(u 6 9 0x21a2758eb123a66ad46689751af416277868994f98e13a30a657ac50af22e2e23ef71428b13b8f9de1a26cfb1367dc7d3e224991498287d8c9b57a22c5ebed8ead)))
(br 87
(u 7 9 0x1dc9d27c5aafc1e4fac50d2a721a0f3234f8854e5190874e9a58e4e4694645a9e502a12325a8c78290327cf2236c753836d148ba4e9f1235890e82b1d9641c4c63ebd11d4c67ec723e50a63175fa64568bb5387745e1a19b1f8188da9d8ec9)
(br 102
(u 6 9 0x1eebd508819fc9f58b2c5654921a27d5140a84f2081436d245cb5a4bdd1212ef764ab419e810634fd02204b3390934f9030ff17409e54248d2b41c48e9240c3faf6b31f10240ed210347a4c5d12bf)
(br 97
(u 6 11 0x26463947027909ef35242814c992ad0c14ec5dc7ceea72064c57a27c7740ca389de066a23d02bd4cafc24307479173dd3e087486574749d07678afc863e09d1e6b255083a2e813cc757ea1)
(u 7 10 0xa1063a86b2691590fb49509e45393f6590726b175fa648685dc7cf74f94733c99a42b4c1d7a57d6b134b48bdafaec3dcbfafa833f8b8a1304ac9a4ac88bac44fa2ea1a49e48389f25691af491c0dee179afcd62e998e88b0e24d50e32e429f08f7b93e67af64e9b))))))

set_option maxHeartbeats 0 in
private theorem b61 : ClosedState 218 (0x140102000400000000000000000000000000, 0x2000000000000000000001051fff200000000000000000000000000) :=
(br 99
(br 147
(u 6 8 0x2b68a52ea3470cb5b53a5697b5304f55eb50cbbea764a5653d99c84a395a1c5215e94123657ad41f759a3b067b49)
(br 127
(u 6 9 0x23725171205420da9d658c31a47d5ecbc535f61834da793d506474924632d5752e5f210aba9ea31f6bf918cb22c45b049930253d4aa1978a7dbc458691f49e95aa550d2e2735)
(u 7 10 0x56cce0e2f43595b318a523caaa1031a854f4f97b0c8d85be9e54e9735838a7d3453e9a1f4a59cd4c61853de6df3597c4ca1935998af899d26db2317f1b44e8e48d331968dc0d35a794b1425197b558a1658a5a5cd65ed7)))
(br 93
(u 7 10 0xb59dc1c2e60f33143839fe59c3cdf63f570b1cee3e3ed4193853bfc4ee0f4b091d04fb7fd5e6ab319e16aa704759a5dfe247272729dbfe9260460d666abd1fe1ff578f8a6cbd5752d338393d0af56a2c3eaf44c96a2cf3b92ace4f211726194550c9accc25d629e9255fcee0f03)
(br 96
(u 7 9 0x33cd729e35d8629ed745c0c35d2ba485fa349d4f6422b2d71ae9d17e0e4516ba366a9f16b135b6a7ab56b8aca740766a90a344d521ac9f586b31866b8c30b54485aa2482d7ac81fe26a70a353b3c5889aa2426a2649acb5cfabd)
(u 6 10 0x28ecf2770713327b3b458bd4f6365b4224ff3d4eb5c659454ed664f4bf192a316a3eac428299d2d462d563476b824ed2a29459acec5654f9aa8e2fe77338394f266d728e9ad163eaf))))

set_option maxHeartbeats 0 in
private theorem b62 : ClosedState 218 (0x40102000408000000000000000000000000, 0x2000000000000000000101051fff200000000000000000000000000) :=
(br 98
(u 7 10 0x3045f8bd82a444750a48a84122a16b82fd2250b5c5f93fa7a5e91a57132cce41234917353917595083294922d63692921834b186b2a17d85ea444766698a85390ad1c456a1d2349829a4bc8ca3ed4217e91a0848c4c5ea7e506baa4bfe0a99)
(br 147
(br 100
(u 6 9 0xaf0cda4a244ea9c0c1a495e4d9e8932bd9ab30ba1fcab96db99553a1432aaccb887fa4bed9aa1061a74b9a42a4b3542274a71fd5ead)
(br 164
(u 6 9 0x14f05963d4b174d42cc9f9c5574128255859932449fc278af32eda715a838db4669a54323089266822f4cb5a8cd2642aa240fecd2cdb41ac7f669a542fb)
(u 7 10 0x266a7a841c4551fd42fb1222432b4c455cb5e9d1baecf5430513a8d8aba093d918b8902a10dacb2f52b7d8631fc4e97355d049ac8c284d2fbaca245053d8295a2bd6650452d5eb51ff05659411f7052b457acc8289d166af5ab2c5190e82a86b299)))
(br 154
(br 56
(u 6 8 0x7dd642b49d25e7f8fb6bad6b28915e3ec50ababf7f85a943233ec17c8b48d0626990ad4c55e2be26435aec9)
(u 7 11 0x1a444df65069217e32d04a8916b5113a0a467da86b2890ada08ad5a87da1d429915e618b54346d09a9d6bb24508a98c29ea6430a7a895a8990c25667a890d744afe822824cafc44ad4112a745996a19181ad4269142a48ff4feb28924699a2e3fd139fa65f62bcc3089868dad70fb9fc4d9263))
(br 161
(br 56
(u 6 8 0x89b4c5d2f25e44d57410a75092b1a6920c29ead51216a50aaf134cc8c305422d43357b69449324ae92fb1133fc4399aaf598ff2bd4e133a4b35ae3345259aa140c15abd5ac9)
(u 6 9 0x524990c29ea2422cf72751244d57411ae559492649ea256a13ab108bcf672a4b3543230ff4fd962c4a4b3491a631350bec1fe8941d3d5994e1dc7b22cfb6b84848166a850314b45abd5ac9))
(u 6 8 0xa10ca2460a4bc66c8c91bed42692825a8fb8291d3fd42991421972f5a9254be8213150c5df635c308a19e9f6cd91a244fe4a0cda7cfc57a933d9194f9782befb174be62c9)))))

set_option maxHeartbeats 0 in
private theorem b63 : ClosedState 218 (0x40102000400200000000000000000000000, 0x2000000000000000000101051fff208000000000000000000000000) :=
(br 100
(br 89
(u 6 10 0x1671f7575f94f1f0afa28bf2be631716a8994b5f6622d6770711248c25d0a8f95f5f46857cfc9eada12e8dafd5d361b58aff0208ff2edb51a2bd0766847c1c42bfc46abe7b27)
(u 6 9 0x32b2c46ae413743579273fd4f6585cafc53936af17f4917e3fe4629c90a6ebe4c4b9336831f40c5ca09265787fb2c32936af45898c5c978c5a0bdcef0d1075c99615e5c91766d7c66d057f03))
(br 95
(br 154
(u 7 9 0x2daa6a1aa4a44474ff17d3b489e41b5fe13d4ed04b5ac88d504b5a4a2421c9b4f96648c27d2341198ae8b3412f9573dc59d2e769909a409171969f40cda0da9f21a813180ed9c408ff53d3f514ed1ab9)
(br 98
(u 4 6 0x1492c83bc35033ca44429662750299)
(u 7 10 0x23efb2063362f230fb8f9174f9238187dc5d664ec5245cc7d031740c334a544932b346d7c304f2295124c959133230795c86d4c90d44a7c30512b311214186aba6d4c886d048bc8d72814d88122ea511fa0df445d3e1268959bfc8ba9e45cc14bdfe264a79dc8d1b51)))
(br 125
(u 7 9 0x89cd512b3226bd13691a262aeb38fb3cb3a4e2ae9332e1a55c47eae9729c9f88d1e693275981a51f2729c26d12975ebfc518bd4fd4b123a4c9d3e29e872ce45d242ceaf1f1165153ecb13d5e532a4af5ff17)
(br 130
(u 7 9 0x11f11f9da9707099ae9072b327a08ff173075acfc679277b856936992a293a25fe3fc5998b594e67e20f430b659a3441d1fa18b3afa6c48b1692bd13215b07a18991675f23e83d0d1a2642ce3f5f20e7bd0d362a20fb43ae87f26eb2991169988daeae64f21)
(br 145
(br 90
(u 4 6 0x46936b919ecb0977f99eb30bd44972a7)
(br 70
(u 7 11 0x5691765a442cdfe8907786840a832f3053e25f4145d66b90cb488a7a869b2f2cb2cd728b0b39c8c119691a49332448bc85727d11e2b4b94d87f9ac4f9e59645ca4c9d669909b2bd324846d5c90d48522a7)
(u 6 9 0x7bb148fa9c8f93b1fe862bc8fcec172892b63eff9a8b3b2c90a822b62f4393849d9e7b93f8bd0c478b37fc7d3697)))
(u 6 9 0x17aa731440c3924d1ab920612e8b19e4baf59617a895389b0cd21dfe8959853cd4598794fa6c40ec627cb6117354387959a357220eb317259a4cbd0ff9087f9c48d8b84ba457a59b2e96b5))))))

set_option maxHeartbeats 0 in
private theorem b64 : ClosedState 218 (0x40102000400000000000000000000000000, 0x2000000000000000000101051fff208200000000000000000000000) :=
(br 123
(br 95
(br 154
(u 6 8 0x2770316a266ba8bc8c449922d6a229cc32d6761fc910fe31ad5434b23e11a4ec5e8a98951206798e8332848ecfc4fc4c509e52341)
(br 98
(u 5 6 0x1329f1238197a9d27240cf24350364abc2f6460ef0d0914caf682a3)
(u 7 10 0x14b40c34368a340c0c335124caf415f692d6961931fa08d73fd3b91886a0c9310d4190d498ec8185aced264ed866b17a7b11391aaebe8d125103acc7e8215e8ba045aa7c44932bd9185aa469fb6827e1a819595ed044f6064953d5ec8ebe9b)))
(br 101
(u 7 12 0x25e6d8184d52736c5d0d45abc1498ecd423e4e15e43c9ce250d1b174351626a912644be8623c933fe4e123495666a895ead43b8cd5e81de1a81abd9216750e2e4d61a8b122245321564fd2e4b24c4d4e2b19bd12bd5ad0416c979392fa1927314cd14944ad57b05)
(br 107
(u 7 10 0x2243c9127f17244a342461a136915e827e3f0d26b03127488afd642ace34944af56b41276458b54848fd257b0516a172b59085cc949aad6061bc4da7f25242a71362929b44ad57b230c54d61a22ca330e06c9)
(u 6 8 0x1734b17b0508b4d85aaf6262e444d46c595c8c206b5a088f94f0d40d923fc8b1598389d53a42a4af60ac3))))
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
(br 100
(u 5 7 0x14257d7e2e2045d2948d59afc22eb12bd02459252bf172d566d7)
(u 7 10 0x35c225aeb50bd2ce8e2067927e868d781d6547a8afc46ca0cfd6622551172449347d5ec145e8bd8b9471164bcfd9e45daefb22e25c7da8e4bc7c2727f1664095c97b1c5d7e1161f6b95ea5d9e1425aac45083fa84b12cce4436b2284b1a49e48b85ed6459d267e2826f1f4b581a25af23))
(br 70
(u 7 10 0x82b5e7e8b29299a7e9740c648458f6cf5cabc27d7211b4ba24cf59845892a2d673f0c957c5c52647036b833c6c97166af0c935957035fd7c525423c859a048daf4518bf81da435d663ecb55fd251208959b5c204519b60628566bf6488ba078517e40d9e8112536922bd4857351)
(u 6 10 0x2cccb0b34ba0657b5c568af33d66658b516abd08b9f8c981acc485495091748592af6b8919f6a12061668123f0d509e44351722ea3a58bf9fa06890bbafe060fd4359b26a27f))))
(br 90
(u 7 9 0x27ad709dacd861ad7e2737d0f33d2fdae11a9eb5c35e46bf4dd7c23acf23ad7a58cf0af5895d3cb5e83431ae45c57a7ed7918bf29eb925ea2ab2c317f1d27ad7a08a3b3c5fc5c468af3fc1c468893fb5e9735)
(u 6 10 0x1561fea24e48b9e58a9a83cab35115665cd682bf09a9974f8ba0e277254cd356b858b5c53e2ebfaf90d2e42b6a29ad1682c922e8ea7646c28d8a7b162cb0d257cf264a6daf23)))))

set_option maxHeartbeats 0 in
private theorem b65 : ClosedState 218 (0x1000102000600000000000000000000000000, 0x2000000000000000000041051fff000000000000000000000000000) :=
(br 131
(br 92
(u 7 10 0x2aeaf176cb47c5799e30d171358e82fab68ab54094347c264b5aea4a8f36c0c136c36784dc7c1cd0ea15f8c327e8faac48a851e23ebb4b87d08d929e42651a8c9b446b355e9519a4b88d09ad764aa107d1c8ab0548af40f799a5e7e7f881d7cff4788197a8f24e66a859e8b)
(br 80
(u 7 11 0x15b3553412ec94e811f5dac9a5233127a1ac57b2c45a9e6b270794594b5f88bd2d2765bfc5747348d3a13a56d64f24c8ad4f652f5029e92694a52205dac927294e8c310361ab48bafcf24a45f88b56a656b1d028ebd928f561891af4cb45d64d22548b94992cd)
(br 86
(br 100
(u 4 5 0x15f273fc4a8db3112acd)
(u 7 12 0x349b4793fccd0afa1a3e2543286b46a0b490c34cd2582d64d22a2469acb11a48111f692ce2d4be45ca5593ca44b195122ce633c8f9385ea3d310bd4799f274d84b23e816190512a459e5ea26b4512737a8f050479886f3e91f4b1ea5f63a98c8d5e06d8ed247a92539d644a98e45d1445d75fe99))
(u 7 10 0x2bc4b95631d6a09fa2dfe871fec7589315144acda265030313ac757b2c2f41b48e31d9623d3191a655e0c7a289ea3c3ad563a995a93d1333117aff16b4c96b1d58afc98a3a1747d2758e23c58b3d160758ea64c9274499eac110594a452aa7))))
(br 143
(br 83
(u 5 8 0x204325869509517d3a1329f15d4c9929536cc45a922cf0bb4f9292ed2ac1)
(br 92
(u 7 10 0x5567e22f4d4fcf660afc6688bcfcda534f6af0cd2464a15a8f26d8621a815ab3c60a1a1f482a457a1bc7d30c1beb23c9852a41479335021777d29a793328d324496b737464998990951cd664a8bd54da97)
(br 95
(u 6 10 0x45c9912e25e8a1b662af13e9c89f9989ba664af50575326d9899e27d820f2244619cc951717a4fa652eff0b56794211e3cd7d3748b0c6792e25230cd29750982cd)
(u 6 8 0xc106d5ea645e84caf59e57a847f89b9f89f4ae6213222e814eabd2ecb117579fe4de7e10536a64c99885e93f330f22f53264c94a29fe98c5d2e09f3c8794a522c34943993e5a85ade6329ba659ead))))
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
(br 155
(u 7 10 0x7faf49f85e992977f99ead01aeb69da5dfe25d9eb90679a4995e8c33dc4664ecf0c986a32ff5680d6a336856aecf62ed2eff1865096acf5ca3c0f29f2e5ee2ec5ea5c5e9768cbd41766d4792eb97f85d81de1b5d5ca2c49d1bb592346eba9915a1dc8b5cb0d9e9b)
(u 5 7 0x3dc27eaf33d72176cf0cfb5dd55b2727e1fc5cabe2e4fd5f27eb97b8618f545c9d9e9b))))))))

set_option maxHeartbeats 0 in
private theorem b66 : ClosedState 218 (0x1100102000400000000000000000000000000, 0x2000000000000000000041051fff200000000000000000000000000) :=
(br 99
(br 78
(u 6 10 0x2aeff1358984ccf4aa31b552473522f3d34e046066a44c8bc9cff9e865bfd13a6a949998d9aa9a5f54d92d644e55e2bcc323685b5e0611692ac4ada0e9965d14928b350982f5)
(br 94
(u 4 5 0x5647d0fa1f532850f51f54e1f5aec1)
(br 86
(u 6 9 0x135133450fb3d2b23486364af5588ff295590ffad8bed5cff8399f454c80d194238ab2b2924965e52e6a9ebfd4279)
(u 7 10 0xa11a28532a68a2ec10995a8d222f65a288b9a2850715f83950ad54a1a545050c5cd14283fd62a13ca94ba44c48c50c1d6a2bd82a702be2f13b7927af88bd6dfeb313258829697174cd0a41d235a8af60b5cfb3d))))
(br 129
(u 7 9 0x49ccf0276faf5abafca2a4f07165a29355e88bd149bcecb1c9e7ab50b96797e17b3522f4d067b45339dcf5aec11ae28f358f9590f745838971339ec8c9ed1e4e1639abd45a5239ec9c1977d2c4b93dd162eaf)
(u 6 9 0xa6b0caf14e47d2b11f4b94f3961bfc47da253b3c4e87f8ff8fb469a9eafc3d6fa2b3055e85654b97b469a4ce7ad7)))

set_option maxHeartbeats 0 in
private theorem b67 : ClosedState 218 (0x1000102000408000000000000000000000000, 0x2000000000000000000141051fff200000000000000000000000000) :=
(br 133
(br 130
(u 5 7 0xad8e5312670720e25daea2a632f0bf21caf8e99b3f1316b94583857d1d454fe5727)
(br 100
(u 7 10 0xdeaf4fcbf05d1f67a86824d5eb32fd9a471311747d9ea1a4e8abaccbf669fc44d4a618bf6692f2fc8697e5517e7f6b841cfad72fca716a86acd5f4b0772fcada2898cbd3f868d75153105791e565960e595736bc9e7b5f)
(u 7 10 0xd11899ea521666bcf69259107569ae1aed12856679113479ae4f566991ae1e44e87471589992f4a75083db5c9fabc86a3a4ea9532294cd16a5299b6323a87131b99172d6b6af1662734749857d1d173db5c8b9179f8b583c4e96bf)))
(br 147
(br 100
(u 5 6 0x14f4b2ec5988b20e7ba5905959546b8bb2ae0e7f)
(br 130
(u 6 9 0x5cd653d4d712691a725ae5224ca12f6b337057d45321161fd576b1253c8b34cd2eb226f6b94c1c13aa89fc71aaa62cb04ea64569e6b21423c853514c14cd64ab2b)
(br 145
(u 6 9 0x9cdf4bd252acab4aca529cd74b0937b493750eb22875da4c74526961fd965a4539667f5583ea4434652a4964b48812c692246527908f56966995a84a539b5a2c3faac1a4e229cc6334793fb2d433d)
(u 6 10 0x11d27a4f4b32904894b3d476d2ac91da49e447507658cb568679265559a644f8ad23aa72ccfe2b2991039eca44997b1d5a82af07b5cf45aeb220f6b94cd4117534f883d2d2b5ac754337))))
(br 154
(br 63
(u 6 10 0x1e45e63a990539a479265422b2790d73894256a656b4b0f29ca522b4cf11d44ed6774f533230ad474f21aeb52842d4a15ede45a943594c848c4e533715e619aec9)
(u 7 10 0x599e4990f232cbb4c913a5afc29645a84f216a50de45ad653258d1394cdc176995f8995a8a5a2ccb50c8c619ae89b242b4c12069d509235349d226ad3c889ad5370ff5ac8c3fd5a5e891d5440ea6b54ede45697a4ed653209ec5e272310750cdcb194dacd565271))
(br 161
(u 6 9 0x4bd2925e4f90d5096b370999894d0cb94cf6272308ecf62e4765e1dc4cad4359132274b458611dd56a19b8d74c42869a32e7b130ad4cc76462bcc32ae3d966cd07ba5b5d927f)
(u 7 9 0x4142c68ea2d9aa1137829314dd43591fe8e9ea23a692069256c7acdeb27913f8ea921498eafe964cd2f41e0a30c8db5e6e3fc9eb5cad93d83c76469919a334b3ada6e334ff838a38ef4b0fa4ec6daec9)))))

set_option maxHeartbeats 0 in
private theorem b68 : ClosedState 218 (0x1000102000400000000000000000000000000, 0x2000000000000000000141051fff208000000000000000000000000) :=
(br 123
(br 130
(br 147
(u 6 9 0x9c972bd2576509b9ba3e23e57dae0ec30af2f54e34492ab491a9d1a17a9dcdd1f23e9dd0d36bb050eb37b4d95626ec14fd239db5c4b88391c5796c9899e974597acb)
(br 161
(u 5 7 0x2628b57b2cae95d3f95d4db5c4dad64e483d76b264b0c9185cd1491cec92cc536bb)
(u 7 12 0x5153b17eaf30c65850ce4aea6460ae57eff029d766597eff4c51a32cc30d247cf2bb3b99e33c5d96a971a22652a4fb05729b1ae56c2f5825ae4d2e1ff3724660ceeba196619fe99468913054911f4deb279060ceeba28c8d5da653751)))
(br 145
(br 107
(u 5 9 0x50cc4a3a55c9c40d46574f60cabf0f6a1324418f6b59d9573514e132bd999a247468cf56a9b)
(u 7 9 0x1325aae413e519ad824b96ad114e3445aa9ce229ab9226d10959ea9d1a575173443467a29cd1a6a34b54daec2e531beb1244d31a69311731d2aa45e633d4d93127698cf42f5371da885e5331d09b50c4c4de0689cee6abf))
(br 155
(br 93
(u 5 8 0x52afd270ad29d6a5f9c408eb2ae56a6489dd7d355fa342633b476be2666a22cd15fc83d956a9b)
(u 7 10 0x5688d5cad49e9365587f648adcd422c32a8e772717a4ed829b5ab5c2453a17aa7608c12069d648cf1e45c94ec12754226cb92b56ac328e126619ac7b9d84fa64a7276d1274b54d84c61b3ba898b5ac98903bcab264d6c3070a0c94bc7c52c0eb698cee6abf))
(br 100
(u 7 10 0x4f41766f20cfa49d134ecd422f319aa8632e4e7f02bd2ea75d883ad412e8b9ea0e0cc793babd965fa343e8a9a7ac34e8cb15b451179e98e4e32c274978fb0c9db5cfe29c2bd4ebb12e15a8122c7757b2c05968a953a295762050357afd1b5f)
(u 5 7 0x1cae49c9455e5395ca348ea92474a3a3573511599ca5335)))))
(br 102
(br 100
(br 95
(u 6 7 0x2e4625033d0956189b2ee2e8d1574d89b8188d45cc359d441ee4a8b91720a1eeab7b2389530eca28f2530e1b0b)
(u 6 10 0x46abc55d2e083a5ebe8d49dfe05946c951757acc578ff0feaf59b0c578a159a862767f9391f22e92acc22cb39ea0e45ceeaf85845cccaa8a52cf064ed033dc9460c9e32c5c214b245ad536d7))
(br 92
(br 70
(u 6 9 0x15135926bf08148e0e0694bacc9f7f81a5672522c8bc8d5e1bcb55faec5364650d278283786945c164a13b40a7d6acf)
(u 7 10 0x45d335093d5ac8c35d1622c3a1ae8b1cc145094b4f56a35c1435d45b3e0a551172d4206a215e9524c971cd557e2cc4582aa055f2517f3382c2c414b55d92315f0507aa060b256781cd541beb216b591c85dc5d035f11740d457e9b))
(br 52
(u 7 9 0x1ae127acc94c367a8433d663fd9620ecb35e662cccb07f50b5e2f230ee35d7a32c5798292b5d161ae1559ea1085a4f5950c9419f593fd42c359c149c9591868da8846ad282a441bcc39c8aac94c3aca8616bf)
(br 148
(u 6 9 0x590d716a3945a446bb04579234d837a465916a393fa8411748afe9622e0b0b0b232c5ab5d22608c30919fdae2d59e619640b67f6b99e618e54327)
(u 7 11 0xd70ca46a16bf22eb10d79298650d279b835e7b1791857a34379870b5fa846b90b5f8bf608ab2d56233c7f1165115e812668d95e9b26657d0c2d4c345d7f0b24635e0b27508c317f17162b517e30c8150a347aa0e6785aa2dae48d5f43196598b59b91727ab591c9e9259)))))
(br 129
(br 90
(u 7 9 0x13abb32e4f0714b13d93c8d96af12ea3a0e49e46cf27647523277374d92f0add2e3b1785883c74305233b9aafc3c8c9a989dcdc9dc8e7a26ea59fc9ba190d17f5514a59a8f4b8581836f9dcdc32c9b9ec8e4e3048b116579fca5b3c1c53264a766ad7)
(br 87
(u 6 9 0x4762e83ccd2f1874ba0e42e2f4b1ae35c4f15d939ae7922ebfaf94507baec9eaac924e15f65c9c4d60e35cafb2e4e99ae84f6ce6bc9c4f64f079989ea6af51966bc9e2f23)
(u 7 10 0x1071276788d13393a5e0f233248b8a54e84dd7cba90b993282fa769b11a345375113747d554ccd6ae45ca8cdd22bf050b0d3e27dae0a14fb5c4c9a2cf91826e3ed76491d04f9ae6647c4ec919acdeba9904ba3e4ee6f5f4da16d11ea8ec5d7ec1)))
(u 7 10 0xd11feb304bced13869173469a45cd1a2afc4b8c95d9231a253c159e1a2cf23a86ae48b92e8d5fa6c3fd663fd7e23ea72cc68966bf2b23c93d344bf4c992d73f8b327c59b24ad8993263f0514727f736b8d7adc8c6b87f4289eb5cbf15d459a2cf4b8bf5dcdd3751064b5c59afe960bf9dc7e0b0b))))

set_option maxHeartbeats 0 in
private theorem b69 : ClosedState 218 (0x302000400040000000000000000000000, 0x2000000000000000001041051fff000000000000000000000000000) :=
(br 107
(br 140
(u 7 10 0x9ac7448e9268a6b3d0a7cce3a48d4728e94db4b90c12e8c15ec745c4b268902a59eda45b66a51d4f2be48e8f6d2c651e4f659ece48385fa34598b183a76da3447d07dbaa2c47e0e9d0f6af8e9592b34919ed12067b45)
(br 154
(u 5 8 0xa122c45d1fbe94bb6a3b450fa1f54252d223dca3648591c4654c9735d29652d4624a50c7d7f39)
(br 142
(u 5 7 0x8fa9f0b1594d883dad5993d044a4fe14952ca44397e57d3e174b112af95d16638da64f23)
(br 158
(u 6 8 0x5f4a0db4a1a172913650c9b8b94f4de17250a7d2d3785c6cae8b3b4823ed30b9bc9c626d29c849272592249cd7d3632c9b1371713e1ad462347f5989f4dc6e4f23)
(u 7 10 0x45c93c6c33efb1f0625fa82a5ca42528fd04a4a532357d3647d2985c3435864d554b07b59a7f3748eba193552e2accdc85d2c3264f41a294342cc906b46ae4688b917248a36ba8683fd74859ac81669e6d22ceb109b42e6f592174b14f52d3785afe7325)))))
(br 95
(br 142
(u 7 10 0xd30b969a164d50d5548ccf5837509baf91785a6a2b7171419dc1e3345091ae6be27f558592333ca0c1c8390f3f698ac819bca644d91731ae66b5d159a0844bde46af92310749ca4b927e142551c6be13c830d74a79698b5cec99c5e3225299c5e1769)
(br 162
(u 6 10 0x4a5411418fa365064a0db254dd7c4499e4960ed323eb392e638b3d2c279a7558b9259bc2c8fcd44e840ae55a45e7b19)
(u 7 9 0x33c06b3d4366f6923e42e6f3919e5289cabb2509b6896940cf49ba2f355cd3c2d2d3a0885d66524fd411125cd3caed664a48d29123a49734f1a685d667acd11b11b9b9ee83c96d221af72173724b07aea733b)))
(br 89
(br 87
(u 6 9 0x4bc9e82a58ad4753d8ca1c5c992cd08cd1d1f4398e474a0d162e4d60e504506e66f0de23d7c9ec8e4e79)
(u 7 10 0x2ec136a2cbccd5d81e572bb4f92f21d2f07097c9d4a11f3d159516172f618476d32746c5751b5d64e7966b1c4bd8e22c8e9e60e4d519232117074fe3b4b438668de23dcc66d7c9ec649e91d30c8e4ecf))
(br 101
(br 87
(u 6 8 0x41c83a467512791ac4a5a468cb3c83a46c71233a87928e874c94564891a6d626d1ee2e69e668974d49cad33d93856a0f170ad41e831f4668a1735d11983d141d5728cda63a81)
(u 6 10 0x5068b2f14a20eaea74d38e8939e59ac70668978ecfc282998ec1eba04bd063f5b09ac76833f28307a289388725c8fa2c5d0d24e69c76d2f7119a29864fc8b3de3a4751948e4ecf))
(br 92
(u 6 10 0x7bc1c23c4366e91a6dee25e970be4da7c1e51a4da328f83aec4fd23048e52cd369030747826d9a6d57b4c4392e1148742c7bcad1e4652f24ecd8f9190b643a3445b4e0ecf)
(u 7 10 0x30c192f79a9299ec9c94891bdd331d24eb692748834d8e67cac5248150c1e3b690cf47a0e4d8cf18e8926ca59a6918e8cf11e979ef0761847a64c957d142492220486902a13c85dbdccf31d1264b3426dee4758e41c52c9cae90749d19a2c759ed1))))))

set_option maxHeartbeats 0 in
private theorem b70 : ClosedState 218 (0x302000400000000000000000000000000, 0x2000000000000000001041051fff000040000000000000000000000) :=
(br 102
(br 100
(u 6 12 0x1695d445e874d2162fe2e12b418fd1491933948b35a6830d16614658d514fcfeb31460f75d246813fabdae283450495a5025a6be9b1670b013b5535a3e50a24a0acd03515f8a89fc59c2c83c9d8f25)
(br 105
(u 6 10 0x15ea1246838b17b87d2855ecb10755d450cf4888150da4f24483ca828919e9108a86a8652ad24a4fc2051624d2392a3dee14293678929b55eb911248cb597b5a6b2919846f928896188148e2ebf)
(br 95
(u 7 10 0x48ed3171122bd732524a306524a5252531791837a2682027da67a791699e95961a2448e2eb9afa6c508206b341244f25646f30d125a437987591238bae45667a61a2536123a4973171732546d449fa5e495298b8794a4b932a929253098689aa93d495295f44a5860389e522a51868992d666f0b)
(u 7 10 0x4da4e9f27a5664ad724e85b1c3dd8614aad2cd8e4fcb3a0aac18f3d1fe4e27d3620f3d524566ba7917a890afadb3d6ba6c4cc8b8e8a4d4441e6632e2f690d78b88b83d767b275088913383859b5e2f4911799ae457d515cc94ae95d93ca51b23))))
(br 96
(br 95
(br 139
(u 5 6 0x10b26e9ed726a42e7af517d37951528aad466b1d)
(br 104
(u 6 8 0x8694b3b23e9489ca96324a61a2171b29f199eb5c536365363e9ebd42a3233c8266bac5aa84cd46331d)
(u 7 10 0x2333b3d428cd685b5c42d264d9ea5a53d1eea38e9bc9ea1a4fc466af4f257338e93d29e9dc348d8d608f5731e9e1b6671da882c92b3d29e9dc36724ec9e91f9ab5cf50c53c810e931ed2c428f3235089b314d3aac76ba99)))
(br 107
(u 7 10 0x11747c999a23143dcd47b9469b5090d4d448a661a31b45d473d46c8c9495d247759ab24a8ad233c8e9e6961334f91a4b9ac799e917265621b45285d235864753213ca79ecfb4908367b44a594b9ccd54719)
(u 7 9 0x13ec32165998ac71354f89cbd58ea10af4689b2cd2e47c22d43076798f23063cd566c90bd5084dc74f56284592e61b3d72d304f57661c5d3e30d5e0952c6ae51c7c476af076784ddea8341c57acd8f19)))
(br 78
(br 162
(br 100
(u 5 8 0x5fa946397ec308ba3e8c9b5963157eaf07f638591f55ed7)
(br 140
(u 6 11 0x12f07055d37178e9eabf0c383b4c3e98617f3353ecea88a59290753d854d5324956235c5fa95a2c70fa34d854d532af)
(u 7 12 0x79aca72c70b34a64e07d83966c73f91a4dd042c43c962af65883a658a1ef074a55ad3068a831da89419a844d045063a10769a1671544c5929e6b20d1a6c6cada9b1f166a6c5e7224ba5235411a244d5652bf)))
(br 156
(u 6 8 0x32e4e61bdc91a32245a6af0b348e4e7ab1c136bd31c46942af9189e9fc58abe32d70a6bdd861bc99236f718ac76b89fc6d191226989957c7deabf)
(br 140
(u 5 8 0x23ac718e2bcc7aca1c578449a26b1a27963cf463a8c61881236c76b9ea41c99c5e3abf)
(u 7 10 0x2053e658af91afe3a276555418eaff12991a65f8d323abf0bf5d9a6294488eb1cd306363a25422ac8eafcd31ae5f94241d2248e66af11b48e7a42c5067b079292320ed38eb1cf35920eaca4e102af6b8c320f2735e6ac9))))
(br 72
(br 162
(u 7 10 0x83aecc715e41d761fd8f411691e58e0c592a9507578c708d5caee6e57d5123f35a0afc2bc57ac59612aaf2c58a3dccf1321e50b3eabd724a441ccf3cd2c4a8813ccf467ac457e3e2be206d2798ebdd5a0df2515ac323e47c8fcfd2e157a0c7d9e4760e9911f9ac5d7ed3)
(u 6 9 0x4fc55cdc2bdae8ba3f2327a0ee2be56cf62863cf5ea22eaf23ecf5cb4c69a2e8593507962d34da10b28da423da7410c369a857a35d3b16d5363ef546830d2f4d1af3f0d75798e9ba961abf))
(u 6 10 0x6bafc4b9562ba9ea1ab93d57ebb11b7a8a1236bf6bb1c16d72d311635cfa0facb2ccaa91a5ea7a2961abf4c84692491ccca3232919b57235c91c9c28e7a8d12a9a83fc8eba7d43542af)))))

set_option maxHeartbeats 0 in
private theorem b71 : ClosedState 218 (0x100000010a000400000000000000000000000000, 0x2000000000000000001041251fff000000000000000000000000000) :=
(br 105
(u 7 10 0xc74ac5ca9e958a153898a928529695a847faf57e2ac98d1597172664cd22949313fc5357e53d3e2e060d5e9e50676b913355d72cd95c341fe9aa295b0c1c6aae77868ff4ec559235dc5c91cad2a186c51fe6199abf4f8a0a149d14d48e343fd5c2e49d334c1aa92347ccd7b1f)
(br 130
(u 5 8 0x52462b1d2b19a35c4cd75259f8d71aec563a572319a8d835cfe4dc6ea24ae861b47b3058b0d)
(br 145
(u 7 10 0x92cec63d74a8a4e57cc5a6d2449eba34446842b457ec5a686894dcfa44689766b96f5fa8caeb1e6b1327e29a8d688c111abd9a829d7a146c568d342751a58d4d0d19da7547355f9572f446b45771f22614daba363e29c62a858e58c4d91a11ac17f8c58989b1365366d34629139aa757f17)
(br 95
(br 154
(u 5 6 0x1130c12751b172ae1e53f8fd0428e3e8b8235131f4e9131a31f45d8355)
(u 7 11 0x18f1b21b1f29f17282555411790d9b8554a6d9da23061b1b21b1f19a1a240d553b17afa340ff8fd350da0898c366e19abd3446894d19b0d5ed06da086a7d1b1f04ea34b1a9ab9aac5ebe9b22e506da2764a4ac68c6c304a568c7caaa8317a68a6a829ba444ca9a9bb061ac5))
(u 5 7 0x7b25c659124352f7329a35e7f1f11f436a29398a18663c354337)))))

set_option maxHeartbeats 0 in
private theorem b72 : ClosedState 218 (0x10a000400000000000000000000000000, 0x2000000000000001001041251fff000000000000000000000000000) :=
(br 96
(br 104
(u 6 11 0x20cc723ed718e6bd2c04da4f496bc6d139e9591af519ac8c2a28d13b4290d49a6e7a2a31f35d132265763f3b9aafc24f1b24e6bc8e7a4ec86d0c236ba9ec9e5305)
(br 94
(u 5 8 0x2ec82b0c4d63a23a9b52d6a09b5ad2426e933d2b335919591514ccf60ad7)
(br 99
(u 6 8 0x11ba89fc1427fa5cd48da862ac318ff4b9a9a6a72628e94b156a59fc719a9493fda6bf26a3c88ea85324344ada629c995fc7692c5)
(br 79
(u 7 9 0xd31514d98a475a6bf0a76983fe92852851f5fc5c4c82763e8eb4d4e4dca8abb236b8d745d132b2a4c74546469baab1f5fcd42d4a19b83163aff8288ea9da657448a9c26e3ab5131bc88547e9b171264a50aa4a3f33099a88ffaeced7f0d)
(u 7 10 0x9945d1b1491fca4dec53d5eea0ff7b14f57ae8a7b4d2c12b47e3ab9698b945c995fd4499889d2eea30c57cced226d4331494a3ed3ae82657253b4c265a65166abf95853b4c4d98a2151f285a617ca19aafe2e95)))))
(br 102
(br 134
(u 7 13 0xc932c6798665847e92a1169509e45fa26a27f02fb18cf2d899da45cd46822669fd7c5cd466e2d3332db3f5460a9b1694ba621e445d5a8919e98ae6a223e930574f27f24562649dc4191e4dae48bafc506568bb2e7e12f5b12625d721378f5ad7e5ad973f2fa64cc666d3)
(br 139
(u 6 8 0x48c8fb4c8f88fa5da6b909fc9d415a89769b2c92824a5481988b91c4c91fea22f42f4815cd445354148d735f4d8970b940a6c5094544a7da6bf)
(u 7 10 0x11a4dae4d30a8a6cd35aafc23eb969a541968b8ea4a2845756b1d1428e9a6924ac5463b3f065c9e3b691131365fc6e7a16b518ed25122373d13322d3611e8b69c742876b23ed21a733107b4a467f255caf42263a44e86c7)))
(br 90
(br 162
(u 7 11 0x12ecb1973f10a5789ad6d3f1555257d9ea3b6965a048f8b934c69afe561f45f95a999aa7c45e8645d1d9a9a6c711aae91b9e89aa531349893c5ca5a8313658a326c4eafc57682cb12e5767e83aee3ed1)
(br 168
(br 142
(u 6 9 0xa11a61284dc34c712338af6ee0cacb2b4579ae3506baf4e2569b6ba990cb40a1a1fd8e26c17e9bc79143f86bddd365b1361f94e715ea2434e2e34e1ab9)
(u 7 10 0x11f18e35da283844af4358fa524bd6bb4636246ff197278bcf4ac959448208bf48af53215d8f996d15cc9491a2e1329f11a56b4424f5944af63f3514a19f5912e91295322b2ff23ed74492b2b325102256cf1fe97468974dd05730d))
(br 174
(br 92
(u 5 5 0x33c4ba471710a26d2e34d9f0d0c61e51a214bf32d36d1)
(br 142
(u 5 7 0x1291e493927949273ca84938ad0d79fd65799a86d1e53699)
(u 7 10 0x17a9932435d326485ea64c930850ca4c9b48525333d49491923bc9933513e63ca7025521a434da0c73fabc9b918d7678cf0f433f0e0c2991e73a5309b9f89ac4d9e31c9b919fcaa1af2320d640a126ad167d64f226aa11aed1948c7345927d)))
(u 7 10 0x21b4122e6ba1b3d17211d5eccc65cfeda12fb6cfd769b089aee7e22f3d4950d2da12522529c44967e8ba1a7fa5d0c5c97630cb9a5b4c09ea96e247502cb8b8cf27acb6891d06bcf525488cb292d78ea257b27))))
(u 7 10 0x1854d495a088ecd463d7c4758a4ee6b4b1358e8d146d057e2e4bf31c8fb460a47c8f93f2b0858eb1c2d277a48a4a05968fc5da609f8fd0505094a6eda22559af94b2b3419aafc30e3e9598e089b4b2e2ed3018c8d65b462615f9ab463e2bca0c7c469354c50225d16cb8bb253b45))))

set_option maxHeartbeats 0 in
private theorem b73 : ClosedState 218 (0x200102000408000000000000000000000000, 0x2000000000000000001041259fff000000000000000000000000000) :=
(br 102
(u 6 8 0x224ad11264acc8ea7a32549a886935ebaa10cf24d66631ae28489598d72cd921673da49c46493fb3864d5e6e2bdae26f252d464c5d7f0b)
(br 156
(br 122
(u 6 9 0xfaa1062afca6a866e2f5a682a440f46d5e89bc2cd39e87d20a8c9b69a34c6186d45c14539222f54269095368fa79aeb0454c82d74fe5b55d628bf29da69d)
(br 164
(u 6 9 0x1134c6fb0d2fb3d079588a234d344667ab294514e29d62509f60a2331314f16e32d70fa69bfe9a850589033d414fa02cd964f3d52857cf68ab51318689bc9cd342e7a35cd33150b82889b169a91)
(br 178
(u 6 8 0x42cf42bcfb5d2564669a23235e1669a167a95062c4cffae84ad3491a0b5d579b43e8d74c9121ae7d5a885a32d760844b5c85afd22bd)
(u 7 9 0x4f66e91a0a8cb5c3493f44d22bf24aa7a2e34c42afe1a0d242982a70b646586d710a44d22bf5ee04489235648589c5b6b88514e52c9c244a562c4caeaf24fcb6d75087744c858fed713249d42b30d38ba9c698a762afd5f73))))
(br 96
(br 174
(u 7 12 0x1371573d6d208599d3d2b08598b8dab8859e5eb37ac9271a72b0498bac5c6b2f37a4c74ac8a1143593485663aa14c86d434539f593312468b9a64de1615f592b2992ca48eb3490a72c92ac993cf415e4f2158a34415e6d82a3b4f0af4acf64f29)
(br 162
(u 6 10 0x59c7512b26f678c9842beca4f5ea2333d16b1da490b314d346702216752328ba5a14689267a85d4748ea7a7da4a5c4e9571a67dd263a0fa1f65d0c9c99f54e59d2425c6f53a54566927ab467b27)
(br 168
(u 6 10 0x4c4a4c746897b3d12f8ea628c90d3467b8123a2931d11da497b3dc984f4fe8c9548e8d79ea145ea7702970d79e94d988f50792794f5ad0b498ed2c8c93f8e853af4a4b467b27)
(u 6 9 0x34c8eb14a6c648c9a73d26e6981e9a47962a3381044c766e2fca769a3297137b591d8b8bf186a7698a79f71d4a58a53e334b1550fbc1d263a22f8b17b1d12a5eabc6890a4747f5ad267b27))))
(br 90
(br 162
(u 5 7 0x474accf444c85b5e7a2247d8ed24538a55f8a4a956693061a58d72cd0a2ce4eaf)
(u 7 11 0x17f1d12ea5b5c1431d42b4c156b252c640b3498e88bd5d49564166931d0b34995e0d542a51ae50a467b2723a6b84feae216931d3fda64944deae52c6bac6931d0aa1fc41ac8793e8a7246d748cf64f5d13213268db6328685ed964a14e59c9c2f4c22f52e134bd1f50ad79e85da4f5712744d263b51))
(br 162
(u 6 10 0xbf2322fd9234462464c5308316ce5f1d4f2204d1a8a142645395ac9a7abc93a3268912f52827d87dab4b4a82a76981ad5a53d9cfb24ed78289ba0b0b12ed304747a69b4a823cb157e91)
(u 6 9 0x7fa04a5a4e564c9ae836dc44c992324db5dc0abc8c8c52fd322fd12bd11d23a9ee052e5d93d93d5c564f244a32f5))))))

set_option maxHeartbeats 0 in
private theorem b74 : ClosedState 218 (0x200102000400000000000000000000000000, 0x2000000000000000001041259fff008000000000000000000000000) :=
(br 96
(br 107
(br 134
(u 6 7 0x25f494e4a4891d26ba3ed059cb145a97e9b93982c2c47ed64e68e2fd4a144a49a41383fd2482bca664751)
(br 94
(u 6 8 0x123b4923a4927acc7437951ac95d24751a48b51a44e9054296a89b4cf40bab59b89e99b5149e460b509e4f3f82ce49ea0a20b5118739a983e96d313812acf69319)
(br 104
(u 6 7 0x82d75452767ac744ed1fa684ea9abf7ace4416b248c85a487f17e691de762fd057acf42b33b42a3e53429a8b42ceece2734d09942cf69319)
(u 6 8 0x1927f127aea6493ad40eb5d4c8c927b195389eb2446c65864753d5ad245a94612b3d3f93db288b1277d9dc8e9279ea869219a216959eb25ea1275a9934b1279ec8d5f17))))
(br 95
(br 104
(u 6 10 0x1454693789a3a7fa4ca6a7a7f9371de3b4928a899397fc7c0e63fa1439a4d4e23452b15193b88d0f69b2cf194bcec9e93d2755907936d3672f5)
(br 89
(u 5 7 0x26e7fd744d84bd25fefb15eb5057a349baf8bb0f67fa8a1717)
(u 7 11 0x8f9fe972ca5163f671058fd5d3711d5394d9c8c52628eb4eba5ed19a2a54246529ff494291d509ea2628eda49e84a4bb6b3fe3b5d0afa6ce47a95f454ac5c4c427a7e8bd26ba47464cc6d26254d15f7d9c95f314428e69b23a66b4d3e234079aead3498eb14a7b4cef0d)))
(br 103
(u 7 9 0x50d647da9453a4c5191db48fb41448946d3ae88ca9c69b168a951194b9191f65ad248ccad4ebd1571fcee26d2e264fb6284da1c4da5c53eae775c93d1b469a8cb553c345163229cbd28b1f82893c4c45a9d6a4dc529ddf61dca73ec97a7a82a6d2ed1)
(u 7 11 0x648a31464aa0a971a2869fe3ea70c91fd664145ec654eaf1364ae4e3ee623ec95c1672145a4ce4a2cae32ff1f65ac415a359324648bd7dc5d4e2cd1f45d5e4145265e99bec1669729df62cd933111f7dce4a9846accbda4c65febb05a69e42942a78b9fed3))))
(br 102
(br 107
(u 7 10 0x14910236889a4c5c0eb3f5caf428491966729494141486a2f2344845d662d45b0fb9fd6451c811cd257a89a8a6ca296a2d40f33daed069209722d225acfc4882c89b44cf56b495e9310aea3cfc1ad479ec8e2f2705ad2c9cc1445cde1a2bcbf52c26e5e45cde2f0b)
(br 95
(br 105
(u 6 8 0x11f0c247d869523e30cb59bc349ca7e0d34916b395089f2d5120c3251bc4bbed72bd0ff515129fa46224369136b48e6317)
(br 133
(u 4 8 0xbd28e0b559e15314fe6f0d1ea5e8b9d555f17)
(br 77
(u 7 10 0x4bd3f049245451f78197d5c2732f5e85aa256747129488369ad7217b5544c5c4ba8e19e6e176fb2629ca34448d65dae62f5f0b32f65e2f44bd12b3a38bd0ce9f112b39b81797635ae413c9d40b245ea262f51)
(u 5 8 0x5c993250b93262eaea8b311332d57a5985dd362f3914645d3e13da4a256625e891371bae57b51))))
(u 7 9 0xb3044a4eb34b84babeb308723e9759c9d763eda6ff064acd764ac4352f1f69abc5e89f292525130d5684ba6c26d233f07db4d2a2349b4fcac3eda61f7574dc357208da2947053ec26d272d89bc954151a844de162e495a928993ad566cf)))
(br 90
(u 4 7 0x24ca75cb3d172464359e9f0cf4fd7ebd)
(u 7 10 0x55d031718a464992257ebd17e47c67c9d2217e914f8af077a4898d3d5e918bd1424f3d4a85ccf62e11f51ae61a1febf09799946b95e85fa5457c5c0fe975faf53a186bf19e9502fe7a955084aafd5f1722f0d0cf9589fa563e5acbb19f3f4d91722f6b117a7a773f5faf52339))))

set_option maxHeartbeats 0 in
private theorem b75 : ClosedState 218 (0x102000400000000000000000000000000, 0x2000000000000000001241259fff000000000000000000000000000) :=
(br 102
(br 99
(br 80
(br 156
(u 5 8 0x11f3f5754989822df73d8b9fc95a6e0ff5f4fdf70b)
(br 180
(u 6 10 0x94d7491a83498985ad76161a4318812aa246b0c69d11252956599fe2f3d0c9b789b9e4c9858c983c9432f1e54d2bab87f54c7d9a6931d)
(u 6 9 0x5652952409234d267a8e9545663a4767e8ba927f13d4951d3c891c4d170d31da489ea8399282616482cc141e4b73d94d74408d22f51245c34c769257457966815259351)))
(u 7 10 0x1e6967da3cad1f624d565ab2c499f63ed2e1fd56b32462ad2a4795a1233cad49c871a4bed969100aa97a594947646cb5a859d24bd07f91f698bb2df6891265a9562968f5788391ef513a1fd1eaf569571179ed244589723d5a4abd45687f52abd66c9))
(br 139
(u 7 10 0x196bb1f6b325c5d8bb65a3c32e46176cb69a7c48c59b25761729b698919d45aac44ea8596af1415a8ab7d8f56481479eb25f7493d54628c3ee7e2f4f591a6c112a15a94164accfe296b51474cc7f9ec8c5987f45b255ed7)
(br 94
(u 7 10 0x2d307474a8883c951db4a2455867a2e0a33da6b906ba059e89ce467825e3a89ac8d31164ab3d7233e732b2162d63a23a89ac88eda433da69128d7247c2cd9e6bc16733f15d16aa0aba9cc4e7a5a4690fb116b5b4a263b49)
(u 7 14 0x34ccf08b2d440c159e20f05659a69f23a2735f2da3d9ff693f946a291f23a8b19e6fa0857ed3053264a7d89cc94449255c8811b673850b92f6898edc457926649435d5a857c143249d57b0c5c56acf9582475d3ec67d067b131f71f0b5ae8509e569a08977dc7692b3))))
(br 96
(u 5 7 0x575330a35e9f6a119e45d3e63b148bae419e4f98e561624ad3c9f8b831a52912168ebd58ea7)
(br 90
(u 5 7 0x33d4e9f047abd5a28458abd4e27a5890f3f65b1cbd)
(br 78
(u 6 8 0x32e96102cb9ec5c25dfe57af49e9353493fb890729cacb2d568cb1c9f91f45e6245e47391318f8af27e56262cb8b853abc2b512f50f24c91258b2d8f45)
(u 6 9 0xa331cfb5d119638cb2e62f3d172bd03d5e88ba7cc72f5562e445cfb3d22e5063ebd4a84babc5cc1c8fa3acf1358fa7c3ee7e28cb14f66317085ac54e1f51d628f52bccb56b1e8a91)))))

set_option maxHeartbeats 0 in
private theorem b76 : ClosedState 218 (0x42000580000000000000000000000000, 0x2000000000000000000001111fff000000000000000000000000000) :=
(br 140
(br 78
(u 7 10 0x26c6ba767717e4d843cdcb62ecef1f0974d85fad5aebd0ff5db2c9e89b26ed7154418c335d2e41ac88d0ea9720e63210c309e9b1dc55eb69b96e3e176c335c12a975da6d7b6712e2a4b511e8fa1c5f883599f5fe2fd861c49da0daf03)
(br 84
(br 58
(u 6 9 0x7321ca288726eb22d103998792b2c18fc741fe49dd4f22464b24cff0967fb334712733458b99af4d09b259267fd663669)
(u 7 11 0x12d2fa4959c29d870f1ae0b4619a68e8b14512eb9277753c88d608a726e5a1a41a51ab945d944b4d20ca2e9e495ac88e9444ad644a9a6f2564ac904174513cae4baa5a69b29843ed0f3cb14116973483cbfd0e25d36b1))
(br 90
(u 6 9 0x3cd6424d0f131164f83cd6446d1c81a05461f420d46814bb5c2048d53841a047d4bbfc4991a24e934f8691167d2052eb9)
(u 7 10 0xc3027a06794cacc7fac44d9ae2c48f97a81a64aa254c22cc89ac4bd3ca8c0bf51966554c8610c29f4a8ff13697588236ca9ea2c58c6c25cfa46d4572bb27a47d652680979ea063e0728d49ae53e0819f57e2f5069904d4d8fa8d1369551826d2e950754ba654ec1))))
(br 90
(u 7 12 0x8ed2415d331511d6b3216b82a4979bc85ff0d0d7ac84bcdd7210f9a9046b9735f173332f31d9c81268943c7482ae44b96646d46d7a4c7c0d74fd64f229d524ed72161a58e628d0a93d6448aea52d068ea244750e48aa68227456edb1d21e63a0e7224cb28ea9ea7c9d879224bea3146638d78da9e9313)
(br 84
(br 125
(u 7 10 0x12d8ec3c51e1e63c4c6b94702da28836589a3b4110b8e8c325ad74763631c3ac6e274908b4a89a174954493a2274932d1f3a8308d29512a754b92f41487c4d1a47c22c9a1874947ceb790935ca24cb31)
(u 6 7 0x989a491112b911f1af0d96a5c1727989846c4e8217dacc7c7ba3e47e268d98c3c96af24b66226275a492d1fe93c843aa1e17675468754bcc63f05))
(br 92
(u 6 9 0x8d4987325e3f311332113132a9c224e623e8d4ba6c475f6828511234d88b59a367211b2310f5f91b1315749996fb0bfaa93b5450f469633060b1f9884ca3446c144f88558afe42bb)
(br 93
(u 7 11 0x5fcc44d92d4bac45fd245f85212a9709b58afca21411ea514eafc44d3a8d2cce47a8da5d533476f22fcfbac826e6ab3dd486967acccca9ace17e82d4d67acc766209d28afc148a29726636a36720bf89a7ca3a4a245989b44e464b8f547427cca10eb337c4df623f1d23eff12ea389f9bbd47bc4d7e99)
(br 81
(u 7 9 0x25a2fd866bc3442d7e2b6b314ebf1073787bd41aebf416b225caca245f92e99988a8afcadc3e72137a8afc3cc16931f1399da0a17d4296f96c6d7e25a8fa244191a99127216b22b6f54485b2b33b4cd041aeb6a5853a0c799dce61f13)
(u 6 10 0x17e58c4c618107138789cc4df69d113878c321df69959889c3c7abec7a9fe3d5169713b89844a630f7aa0d62c713244921524f220cbf1322fd0544a5d4ec1)))))))

set_option maxHeartbeats 0 in
private theorem b77 : ClosedState 218 (0x42000d00000000000000000000000000, 0x2000000000000000000001111fff080000000000000000000000000) :=
(br 123
(u 7 10 0x13b42c1124bcb68256c3d92f4d306931b1824b848adb41958c111baca769790c345a92d2829cd35120b645a245a9ee7e60c4c2de7b9f8acc15824ec9bc6c64ab3054b85fa8d139c92d14d9b8975365b1b13d3d89fa149da5d4705a4c7c8d846d83375085cc843fd5960c7e0a1496093aa11358da8d7f31)
(br 143
(br 81
(u 7 10 0xc90f69713264a74276975c93b60a4c5f92d608975382fcf73f3058a555374748ec1456ea2508b5304bf2d44d24ad8c9aa9031433f9695b9bce42e44493f374b63625d2782cc46287b9b9724cc4bc6d4f19)
(u 7 9 0x2248da06b325e24c9d90a5c1be925588929cab4b825e934d2b7034fcf6089a48ff1b1121fd3b0313a44a5d66b517e2b3278292d17254475acc1642224859263d8a14dcdc4b8bea88499a5432da48958a14dc9c4bc6c49c0e32c1))
(br 133
(u 6 11 0x172891161928b378feb312740d5b5251259ad45585665b4d095afa5e5f91dadce51225e959eb492be4dd7e97ce566055a550593d7cbf04eacd7f2f98b1c82889ad4bf3ee923ec2864f052fe62c1)
(br 98
(u 7 10 0x27e284999885d2266f07989a4d12ab0ab9c8ab988ab44aa42457e2fc44e72a4aac4ad135fd6d122fc9695654a2496a3b492262fc89aad123dce67e2fc99ab25d0a189d1c5fa4e62a3039a4e89126995195246c2fcfbadc769214789a36a108926546bf988a714741aa498a8632c1)
(u 6 9 0x1050b1b11e2ce4e53c418692052f2f8da8c4491946d2e06f4ca14518baa159b1c5a8995251950b0428eb64355b4ba6208b9ba32a1232b56087aa071d0a395c5ca08a998c6c1fc9f126bf60c653b33)))))

set_option maxHeartbeats 0 in
private theorem b78 : ClosedState 218 (0x42000508000000000000000000000000, 0x2000000000000000000001111fff880000000000000000000000000) :=
(br 122
(br 133
(u 6 8 0x2ccc11f65fc745395654cb44bc4bd575b44861aa67e4752f49ca1c3d673915657d3f7d81bece9aa244766a21cdea98797f31)
(u 7 10 0x224c922e3261a3fe42226620799fc340a93ac352f214c68eb113a23592087cb6b6891624ea5d31a3821d129d192b1a8aec476b244c95c351d44913476921670f087d6d4744c4e724345fc6c54c3e62c5))
(br 97
(u 6 9 0x770f65992e851191a70216719b6842a647fc6662a1096bed2e2744ccf44cd4662bb18214e89ce4899f7495994921f3b4b6630b226f7)
(br 127
(br 140
(u 6 10 0x5a9a498865c8c0e6a7919ec9704ed6cfab39eac4262bf0fab3a892317e7b25c44cfab39eaec2c4a15f83d9a54e2b69921d66c5)
(u 6 9 0x48c5f997210d2485312633d588a4c14bf62893082cc4d2a72924850d9da0c86b2def2b0a1a08a1989310bf98ac4bba393117f4143c1f6429c95798c8dee43d2307d9c8a198a24918a143ace7b13))
(br 137
(br 62
(u 7 11 0x2bc8c891424bda12b9064cacc2725f98822cae5f9183cce51347149448995984ecc43693323a3aec0f3394650a49b149b97e978526db4b27232559a4cde7f0b139448a360824d42bf989314845fce646f7)
(u 6 9 0x62d0458841aca3b3917e7ba16274b1a38b12ecbf3125a1525dd6e822b7452171d9c88109d559bc5fa4e62890bf85893126a162b0409942ac4bb9e8bf4bcbea6aaccfe16b3))
(u 4 5 0x524fb183192563ed775117e43df70b)))))

set_option maxHeartbeats 0 in
private theorem b79 : ClosedState 218 (0x42000500200000000000000000000000, 0x2000000000000000000001111fff888000000000000000000000000) :=
(br 127
(br 140
(br 75
(u 6 11 0x8194e0875159d6c40eea40c3e94e47823c0d6643a8a8f371828d8673051bca96f24e9bdac2d69f359675703049a9f359675316629cc75b218adc0e8e274a2a76c1131abd46f71f)
(u 7 9 0x4dcb51668d26e988b1cdd279191749d668f2b2236626098743c608c510ea33759a1cb39922cd6a13aa8cc47b2cd1aa713a4c5232ce7a11acb24c55e4621d6685a8a8e23731067b1aa32310eb31579bb063ebf))
(br 143
(br 145
(u 5 8 0xabd9d5d0a73380aab94bc0ea22073d2353a45def39)
(u 7 11 0x81ce40874d2cc979c85ca5e424d4a3a6a9ea67212b7390a72e637315fd545c8971737d32844a5d31aa8a48519c8cc75468b34e56a159818f7a695159ce52164cdc5367a031bdeb6972cc4deb213572c190899d4413f57a9b04242a731a760b69fa9bde6305))
(u 7 9 0x13d43c91a6e973249089b973338e89ad2460c862e14f318dafc9c8a8a34a89635467b4191853c8c3057e64840d7e992caacae52f3790c344c44c516a722ebfa388d2d459a62870b34696a64a9c7a8be46cea87afe7a27c5a992a719649afdef13)))
(br 95
(br 137
(u 7 12 0xf51239ca631f46c4e63f571a3139b1c5e8e0b93b9539ba2f4727298c7efa491470de64cf6ae27cb351d0b9b97c24eaea48919673d2a7479b9478b9212428daaf31123b1ce63e750a74dd579ea3e2638f54e8f0f15b449496088bce52191833b1e7754ca4a5a8fa7e62f7)
(br 122
(u 6 9 0x7d4cb061b23246a4a631b09998891c0e731f043cb53227417c874ccb6721772594f2f90e9998c3cb48c15c84dc8cbcad34725ac9a0864a5c4b532b306f4cb069317)
(br 92
(u 6 12 0x3de731f22e48e3e45d679bc642a32320649b06334f2322a2673063f1d0ba37886d4526a49960f724df48284b8f73d2c482a246620b3d2c455e0a8924d9d0f0878e51a2b3678cd463f31)
(u 6 9 0x233373dc466ae488bdace6953c7c8784d693518b849a1e321577d8589b49d3b8a49947ba9a1c44932544c14b6929ca463f1d))))
(br 123
(u 6 10 0x14ec32e48280dea72660b314d8ac94937c144bb25861832122e87a473921e123a2a5c26a7a525126f82cc5731f13e0a7becc61e225235a8ada2491a9d9313)
(br 135
(br 83
(u 6 9 0x11312d305324b592f52d22269d1477acb6b613a96c4e4739042ae56660c640d23bc7cbd10e4abd55617c91276b930d2e3d4cb8aca5a277d4bd1b31)
(u 7 9 0x11f54489a32c122644e73231f655c8726b279e8874dea211b350775591b678fcc412c6f1669925ac97a8218ab51122619eb2d0957aa767230cac9629e8c34eea2b98c85463e93a44c313212725d9d3544bd49d9961551b2cec18fae66297))
(br 139
(u 6 10 0x4bea25363e8111d40dac64c924f51fb38f5a8cd47aa27230c91564499341157217a860a46ab166b5326264b52129a44e47398f84bb0c29f1fa8ae632a7)
(u 7 10 0xf44f8ee65234b50beaac972f844aac97a8cb44e6272300c69540a5d360f660aac9761891ad442a5ca8a3573192361026f609510bec198860c9ca8cc46197359908a8cb4a6c6e93051051dd2e4147723767a6a462e566c9))))))

set_option maxHeartbeats 0 in
private theorem b80 : ClosedState 218 (0x42000500000000000000000000000000, 0x2000000000000000000001111fff888200000000000000000000000) :=
(br 95
(br 81
(br 123
(u 6 7 0x2248d264a2a62b926225c544a1ad9ee3ec30c54c6923153196a1e30273262851120fb5b3dce54313)
(br 143
(u 6 9 0x13248b149d1728912a4e87b539314489512a9d29c98a246767186136929b87b1929b46d4e2144ba4c98a25735126240e3a4e5ea4fe26a109757464d0aae9744b92e625acfb42c89d6e730f)
(u 7 9 0x1eb371eb170a18b93745e3652c7ac6e1e4ad2f43c525eb1799a9c44e8e3054e29d4787919474a3c4c9189136949608f6f59b8851ea8ed25194e62ec5113113a5a07170c17aa2737a48892cc44e2e1566f3f9c90f0a7c6dea89cde630b)))
(br 96
(u 7 10 0x23ea58c229d170ee59d4753c7ce71b098bd6970f024e931f8e89d24dea13749c7dff03031ccd4e1ec9b0b93990e46dfe938fa5c14950cac98a931f7f88fa9c3094939a862611b1f1139095198a4d72f7)
(u 6 9 0x2631f04da26724e663130fb42c225731f8e91f23f0f07b90889a4bde262068912e167593c8f729d732111f8191f2752f3916227b1b8fc65feb5)))
(br 97
(u 7 9 0x11f4bc3cff10f3d8469fd6620a4ac7d2e20a87cc487895cb439c6e3e97519193fc8cc3c1cd421fd565950d20a734bc7d82a7025f5b4bcb54e21e9765829c83286630f32626117539529709acee630f12e5644baa429eb2c1909593fe6305065ab6a74bb263ef7)
(u 6 8 0x64ac427a8f08f81c7dfe43c4b9672753913226a0a2493a5deeb521e23c81c7dfe0d24dac449ae5eea9)))

set_option maxHeartbeats 0 in
private theorem b81 : ClosedState 218 (0x180042000400000000000000000000000000, 0x2000000000000000000001111fff100000000000000000000000000) :=
(br 96
(br 93
(u 6 8 0x11f3bae448d3e57a6c5792eb31464a84bbd53a314fb28ef52786492ea312e9521e3ea71123fd2a1b50d27a99e24aa15e7aa568e3d51d3fd2ebf)
(u 7 11 0x206bf0255eabf1039bb5e662fe3e9d0f540c2252a975fac4156b315e8363854a8481a96836b94740d7ec51ea58c47da75717f331af6f398c730d523fc99bd52e524bd27a4e906a10c76288399bd6964f46ba746b93e4ea7))
(br 88
(br 82
(u 7 9 0x3ec5395ec51ea5998ac71665caec5445f284438f7471d912087b89646d484aabf1a625ac71fed35088f14e6314e7b2669f8784fb4cbb1fec7a882fc3c8f0895a9a6a7165a3bfc408d69f458baa7b4f14750da55ecb)
(u 7 10 0xf5242af065abc32d5e69a3a045f8f53fd8e18e812a2c9a6a242edea1eb6951cc92a24c89097b474f6d2ff5fa5c31d6b408a88c254bd59231c1557e56d2ebb7facc1f6262fc5f9976d19634d8b457f8a8916bb0975fb4d72116bb7a869b14f517a4b8aabf31a22747b99212ab2d5f23))
(br 80
(br 98
(u 5 7 0x7ab1c2047ad1c57952ff3dd343fa9a22d8e40d5ea517ea0aa323)
(u 7 10 0x28cd31234a92f5485fc0cd317e65abe3e3d52399a7432d635791d698baa8c1cc97c0afc22d2e25742535932f096d3d0651d2312aa5348954ed2e522bc7ad6d23998a31726bd3ca5bfc32d5e55c90dbd4b63c4c7d9ae2048b31caf65c9e7aa7))
(br 92
(u 6 10 0x1a75114622cd3166af40b14544e227b711ae69d45022cb334f642a72265f889a24c518a1662aabe7b7140894a5e9ea1cbf0f5869849792f20a7a81a888992744ee33d09a2a3374cc7230d9642bb)
(u 7 11 0xc55987a9b6a22c6f58698450551538a6a474106d4386d5fd4576710a7a692e44ca3918bb3151f59a0444cd73ec84a5a261d489147a6d2d130714e825b1dadacc41a958b71408cb1969497615e512058b451ff1da0853a3e5dbd642a9)))))

set_option maxHeartbeats 0 in
private theorem b82 : ClosedState 218 (0x100042000408000000000000000000000000, 0x2000000000000000000081111fff100000000000000000000000000) :=
(br 80
(br 138
(u 6 9 0xbecac486268d94f95d1c51e630f29e44d8a44d7e29ea714f216bcbc35ccba79311f6825348d983497dc9c53e766284c6833b46dae053cbcd74b46d7e2d54f50596ff)
(br 98
(u 5 8 0x21c960e6a5538c107a154e630a95174f2b69191d3d58224f474352b98d042968e2961e5264efb)
(u 7 9 0xc3196ff1821a539528afc9df61f460db6834906b99747bc87da0c843fd7e505967d829e6215eb552b2c45a8253bd493bee8eb12e230d234a8c3549710c295435621496bd04868d7a4d3d26254a91864bdeb0d0a36b84952d254f29)))
(br 88
(br 125
(u 4 7 0x9d85468f317a91d25b1325af5a9c3d27)
(br 167
(u 6 10 0x86a0c20deab306b22e1e04b57a9da64ac12c7b7fa644de064ee567d0f557a2d06c52365d91b8690f818a8a8eff95afc24e8ba9852912b522e56cb)
(u 6 8 0x21e97bd4adbfc25ef5a3c849492f12effa3cac7f84b68e48e7affbc8712257965ad45f913438cb17e65a1c55d035f9f5fe2567d29cbf14ecb578b32421834795a9c1fe835994e5f9f5eb41)))
(br 96
(br 83
(u 6 10 0x35cff15f313d414a6b9783ea654625d2b3b12f1ae27adb27a08a94545fdb48d93c97a0e9e2be4fc9df74909db5e2a35e7b212a22f2932bcf5a38932be524be2b2b)
(u 6 10 0x1f71510f4981f682ff8aafc1c495d3d260e29d2829316a7da262ad729224caf4a81e4834992c20d267b4c8834588ed2495a92931464ebd4afa08529dc93bd5f6c5))
(u 7 9 0x44c547d89da0afc0e2930d7a8a262a3fcf529576b3046d04a4d44e24ad0235e42a71ea658b2acd9e56487a774b23b412ce9da562be1b31948428af86acccb25e46c90df492274a7b3931485419db5e2a08353dc4fb0d74188353cc46b88524d0e57d058aa9))))

set_option maxHeartbeats 0 in
private theorem b83 : ClosedState 218 (0x100042000c00000000000000000000000000, 0x2000000000000000000081111fff108000000000000000000000000) :=
(br 96
(br 129
(u 6 9 0x28293257150b920e9ec505a9874753e76524b993b3c9e9499593d32699a7840a256a61c7c52cf2274cf9091f33d0e12f492e537141c9a2a835184da7d7f33)
(br 149
(u 6 9 0x51c538a98d84ba4e97291478d8a4c6c53abeae15f4729f4d93c541cc4bd4e978d807344af48153c164f1f13e1125ca7d469097f33)
(br 144
(u 6 9 0x46c52d276785664f3b8a959bcad42f32fa584bb3e3693b0c24ef56787d8ad04276a725f7b318cfa992f0b9acced3e165a3867a5e77270aca0d9e4e88353cbd1733)
(u 7 8 0x20b1f0af41936cf11f33e5e45626283271272911b4ba4f1f2b28f94193c55674909dcbeae12f2fa59474dc2d73b9ec7c3ed8a51d9e51c7ab254f2f8d8af077530a0df65e630a4cbefa9f1494a4c0d954197a2e670d))))
(br 84
(br 103
(u 6 7 0x4bd13089af6834925f0d10228e830308db0ce216530832d662b335c81c6cb3b029f0e6938a2d6b21)
(u 7 10 0x262a518a28c51d3b2198ccc14279a59462630d2968dcae5f2920628559518a14c65e5e53390c7c49e2659897cc498d061a29440d842db71348655ca8429f2f13a57d1ee24be53319588728e06142c306520d049d9599796322c9d116afa3cce4315))
(br 80
(u 6 8 0x8aa24485164557a3fd669d1725e8b320abd95845d1e42a722a81840ae41554ec959a8c2d73d538174a353ace56274c58189d05d45a9e42af)
(u 7 10 0x29e9a4862a8b14eb308aacd0219642a311586862d34a7c560610290a9d66af1022428b47c2052145a154e1c48689edc6068108aa2f0e56667216788ac3425e1b3113b5463e4989da3f0d53a044cd4f21518409334b932cf1154c6669310d388b34ad0d408811173390a9d5eb9))))

set_option maxHeartbeats 0 in
private theorem b84 : ClosedState 218 (0x100042000400000000000000000000000000, 0x2000000000000000000081111fff908000000000000000000000000) :=
(br 83
(br 144
(br 122
(u 5 7 0x3fd774704dc8d2f5fccc5892710d9bab69760b3c5465e15379236578775ddae8e54469d66771f)
(u 7 11 0x3fc4be7611b61976205a73b8f8bb7f857b3e26b90b534d624ec9d8ff459a41c52f31548b7cf4155174714a93859abe631f16a1672757bfd42cb22628f374bc2ed3e4ac7e621465dd2c4ad2a4fc6dfebf))
(br 134
(br 127
(u 5 8 0xa892f48d372fec6bb1374beb632e86162cb2ee770f095a8d7e658b9305774b)
(br 135
(u 7 10 0x4a48f881acb0c348b1659662b38751d8625e555654a284b108ae469a9eb041a7594394658d45733b26e4b539a38adcce8256e5e23f4d0ee59d6ca5b0676f519ea8a66182bba38c152869ced722a45e9eac16194f1969dd0c59cc6504ee59d6d5f31)
(u 7 9 0x4c451e36f5186284b1305ea3d460d5e632f16799a3655d3346e6e4c4a91599dac412f337aa76c197b3cc08d356d4db886997723a885dd8d330c197c6c8dd65864dc579774725f394cdea58c25d871b27a4bf0eb3ccc17281518c14a8b958b4e771f)))
(u 7 11 0xa0aa45ca0461a8425f1f618fb7ab04a08a9679270b940982bb7f8c1142cb0c38d97628e4efb8facc57c97659272a44aa0a9712f7aabc5491d99a4ea3049d52af82b2c5883d52ec14ab4e3e24ec532dfe23ed315ebd0a32bd4225c979ff4b60a557f2b)))
(br 95
(br 129
(u 7 9 0x1431674bccca798653c60ccca798677ab9154ac47657772665a899c7583574391d2d48ecccc34bc7c46d2b21ece23f3d23e5a97739ab84ae3f7711f9ca7b574bbfc4cc4cd83417a8a8a648fad4243515dd05ff37)
(br 134
(u 7 9 0x27ca115eb113e264eec10a1a7b0c267215c8c55085348dc8cc2bb588993ed4113f3360bd420ca3a54b9979671327dd5c3ecef47879410f55da64b697a5053f339bcc487862d2d46284b16995e262b105b4cb049bacc263474ca5576ff)
(br 144
(u 6 8 0x26661ae4455465aa844c63e12399bd66e47c5aa82bb7fa7ca387faee3ea09864c6669505da1c977f8b530e3e1575dbfe6eb3)
(u 7 9 0x22aa10ff8f897978972ee6ec103ca8cb550839a2a4ba842bd320cf3392eff5aac6a6bd1fe9b9570da978f94b2ae7fa6e20e3f1b59869a844756ab15e8a7d5d474a494a67373fc58ade34e72224b14bc7d2b2b))))
(br 103
(br 92
(br 144
(u 6 10 0x23e9734c65a261599dc5551c3ad447ece2369757c9920e8e2371f49ed62ca8aaa48fb4f0ec327647dea51c1891f32c9d9733)
(u 7 13 0x20a8b98aa499abc5440ceb55d95e8159d2447e1e1f68fa1ece25efb29e7d85aa04822d952871deae0c197bec254a91523ba98fb279168729e77a38d316abb9b88db0c5661e46d5797bec97a6225efb47e77334bc341ed1b29e7aaee3e5982bca945cccc32d59703))
(u 7 11 0x15e7a9748116aff1eb210d32cccb52a627f9eb0d0b565c0ca484cece4ce5e978684eb4c459869790841c550362b040e24ad5c52cde1a40c879e4fb628c326ca0d2458c345052a828b558c0c61849d2ec3248c32d6765fd3745c8596a9))
(br 127
(u 7 11 0x3d44cb144ba2a28c54a7c1ed42af62b0c8f92114f4d8b529e8f12ea79866b8fc357234c81b258a08e9f49c8191fab8a0d270e878932166e8705ac7d3786a5d66bb0af548bb1153f966b11a640d774f4583155231542af6188a95c52cdc4570ea0c9c58abc5291659a1d6acb)
(u 7 12 0x197032767a8bb5c9870d0cb8189dae4cb30e1a970a3b2e062e45dacc58b2e1a18a53d66bb28e5d84c563472ee824ac58c866618aa9285862c56acb938b904a96290a6576166a161bd48197699812b2bcaa8586c5179ab890aa44ea8586284b113ab35ab2e3eaf)))))

set_option maxHeartbeats 0 in
private theorem b85 : ClosedState 218 (0x1000042000400000000000000000000000000, 0x2000000000000000000101111fff100000000000000000000000000) :=
(br 122
(br 88
(u 6 8 0x63a9c54a54639c426ca767c8c4de52a114163aac4c4594c9032f4a0a555e22e7922f296381852b331731726e7f9664b454e8f414aa6576bf)
(br 92
(u 6 9 0xbf17e2fd331f0ff918ff6988d11f32d74aa91b330da3053e3052b175faec2364648cbd1235da7d7e69a9c9984f6ab0d4b8bb5f89998653c344cc0da6cf)
(u 7 11 0x12d0bb5f8d3490bf679e42852d2763e0a4cf62e27e6e8fafd7612a4fafd9e34c13a7d14d040a49b2d041de49a524ea5e4a0d267a650759ea854e991ae508638a761a8456d8632d3a31e528fa5e5a11746aee46a9)))
(br 134
(br 92
(br 95
(u 6 9 0xa326247dfebb13e234a14a8f73bd7435c87668a19884a8c45db34556fa997fccc34deec3050cc450c4ca5bfceea70cd49942b5)
(u 7 10 0x67cdc3c99245264699fe67a9cc32ba3dd87731622872f1ff5569829d1acf91826962ff0ff69bdc1dca769b3e6e9b0a76b8b17f80adaf3734def2b13b5393734dee28f231379db4d9e2d4aea66c96b8c919269dc429ed652d2399d35ff3d))
(br 95
(u 7 10 0x2262c84d34d252911f0ef3725295668a0c5626135157fa62991322d47914e5ace42c94299898b50fa790b525967391592c94228662997fac447c5dcdd9a334c3ac84de8299aec7b98ea77f8a715ec30bb9ea2a22a777bd0626c9)
(br 107
(u 7 11 0x132652544894a3ead4959364a4619d4e22c333504ca282f70b3a0a4d561367105994a67d66f2566525062a655aaa429d222d4a0e44824cec2204992a43092653a94b21d452532a0a669315e5abdc308c19ea9cfac9)
(u 7 11 0x8991349c5444d930b2c41dee695cbc3e89eced4a2c59b3733c96a6f1f1314c9624551f5481435b8ab1cbb64bfc26d6a504b53c87fb4c1a54226cb2b59c85acee524fc4c52e5ab3d1f26e27f3b2f33196bdc8a94222a655abfd522bc2b6a59d8a545626f70b5588b5137415d915295ee2bcbb53bfd92cb))))
(br 107
(br 92
(u 6 9 0x82b0d332d420b3b47d4623e9f5a98445516554c94de669317ecf23e989132264163e65b08c908b28d3589cde7a28489a37373245995d1ff7945c1656a7)
(u 7 12 0x8286f1f498a7a995f811f85de587310ea1872d98aad529501d6f33104d1d5695e68f3d4ca5242c7f06995a9c9baba99a8293a488e94e49cac59834cdd8355099c7547bca6f315492744cca8fa66c7c8a849a6cbf1de3e2829329e57492168a8aea2eb38f8c7115459674114f1789cf592a1))
(br 137
(u 7 10 0x25413d91abe722bd924543dcf659d5453cc552a103ab1d325893d1e43367a9902bed6556ba9998ac52a27a991895067a8ad242bd32132c72be72b11155553d63b2542bf19e2eca12d66e22e45d1a5aaec4f56acf9188b15eb3648af0cd5d8a17ba7c4f4b1ae9868ba557eb9)
(u 5 8 0x82cc552952aa948b3648cd4a5155548acc552a10b334cbfaaa6e2d60ab9)))))

set_option maxHeartbeats 0 in
private theorem b86 : ClosedState 218 (0x10000042000400000000000000000000000000, 0x2000000000000000001101111fff100000000000000000000000000) :=
(br 92
(br 134
(br 135
(u 6 9 0x5acf4589875917e2885fb2d1a0a73bafd4331137098cdd1773ae959545122e2324a12d7035d9ecec53845a9da624c469dcaf5d850a7c5d9dd7f4f)
(br 123
(u 5 7 0x32ca7a8422c9f5a93f4bca7a3da60ef51334a7a857f4b0c16b9815469e9d88d2866337)
(u 7 10 0xaf7a8325762967769a9cafa7c5c0a54bd16d39b89e99ac12c646263592c469cbdf6cf0a8982b59b86089d9e5469332df6d70918bb9bd442ee6e671467912650b053e17ccd2852a22f230bba7cdc1828d076a2668a750d2ceebf)))
(br 125
(u 6 9 0xd717e6b88fc6c98c3e6a9f11b67a1e95821ca38ab5c878c522b4945b3e7ea9135878bb67acc32dae25e8b538f532d3e28cbb2557f17)
(u 6 10 0x1374144996a6482a5ee81c2e6e31eb5a4c81c2c60c6ca4c560b2b26e28b17918a94d5038792343c53c158a0c14a8c159a07056bc7c85a360bb5fcdc244b15d8b15fc8e2ef5)))
(br 100
(br 134
(br 107
(u 6 7 0x54d2c4c96a548794bcf738d0428caf3b8a55044b94b52d85525351511215e93b0cfd16911613f94e14a9329cfa07949cbcf7388b329c336da244cd9da8d12c1)
(u 7 11 0x53c3cf70a159b1c071aeb1d6665abc2cd8e4f61e7b821ef76598a5fa46b217e772bc7ba869ec303ea858e0c112650d066f631663bd3d7ecd0915da3e4b4b7c5d5e13f4b8a2359dcb35f85994eb10a7ba95e41a858ef5))
(u 7 10 0x8fb5c63bec47dae09952b1df6091a7ada4b5058fb5c31e4e182c72a5aefba4a84548bf152d77d87715eb30c3579aea98fb142fca914258acc7db1e162a429d4258acc294e25894f50b1e362fc91abc2ed7e6d15e8b17657acc0e3515294258b1c35d2229d4258aa62ef5))
(br 96
(br 134
(u 7 12 0x283490b496d0e4dcdcb98a1506ba26e8e952d224e824dc9550d3d7ecd0c353896942a562857b1d673b1412858a59846a4c1babc25537b987bcdca7ab937a4a857f3109ecb434869ae92e81cdc81d2d6a5ad2d13685a573726e336934b5f8528a3a38ef3b14b52cb44ed46998972a4a39fa4df6d7)
(br 125
(u 7 9 0x7112a54a8445e5b790da4eeba54d8422e39508d749c9f9458bcb51f2573b4acf45492b31d2a0a550b1e764ae3f311664fd8e28c63afe2a053a85af2b2cc25b476b8629dca152b1e3613e37b5c6ba4f470a7508a162a962f49)
(u 6 10 0x81c757e99256a745c40d42254c51174acf65a40e0a5044757ea090b9ba842936d508b6afd054acf41434b5057e47437db60ac595935296a0afc2ce7e95c1662d7)))
(br 134
(u 6 9 0x29c19f5d91b2c16b5d4cd9618ac77da946595e123579246150cc4136b516a7d2c698a8596cd29645c63bef2226e7db1d4248e820954bb3c3eeb6282fb9fb1e5af5)
(u 6 9 0x954c48bb14878c7938c749c2962e2958f1d6292b0a152b1e62fb10313d52c5e5a2845fdc4b22fc2823aafe2ebb0fb858fb8d89fd1c28492a58bb1d2a18e511e463cb552f5)))))

set_option maxHeartbeats 0 in
private theorem b87 : ClosedState 218 (0x42000400000000000000000000000000, 0x2000000000000000011101111fff100000000000000000000000000) :=
(br 152
(br 92
(br 125
(u 7 10 0x2ee6a6522449e160a395a4c9aa8ea79059fa262ad71154f8d328d7abf17622aa99f8bb27c44a2aa99a8512361a26c10248a5d36cd22a46c8b44aa57acf1129f89758443d3c9f833aa66a8912e9b678b98a35851227d373523669cad4e19a8927c4b8a75189766af57f1f)
(br 134
(u 7 9 0xab0539e8ef0f2fc65ae29a869cec5189769af44ae66cbbe94412acf918ff6985da44c15f89eb3ca8a7abb089ceefa9ac561e4dcd322615d9ddf62b0f7ba3434dee05f3d14e77878f714f3d45457ac57ea1)
(u 7 9 0x2cc416561bd7b3330c61882cfd6628caf34d7a15e61c14d395b142ec4f97abf1768bae8235765fcd52b539050bb9ac3d8713173329125449fa6a655089f2f57e4fc4555ebd0de24f1f5ad322bd4e61cae0ad7)))
(br 84
(u 6 8 0x89a3ec5053c3d8629d8ef518e26ca3a3e4ea2ac353becac90ba5885d2d130d246e833750886ccc63a4f0b0cd50c55f6d7)
(br 76
(br 134
(u 6 9 0x87a9c43d7667bd40a750a958e5db142ee1e4558eb30a77db5c5067a2ccd64f8b31dc6b1ea9fbc8bb22515a49933344f92abb14157c5712bf)
(u 7 10 0xa16382866a9f2ae9bacc24ca1a5a2ac75fc4c3349b448bf4a8c750bec5f8bf17b054492717afb15ebf4a8f70c7629ef131377bc6c4f9375e9671f12b4d43f877124d6770b50b5c698554a18fcd53e2aa29194a15e82aa50cd61f1f2d250823dec8996c2d66f5))
(br 68
(u 7 11 0x142f520ad71ea6b93551d17411ea3d68295a1aa70cf42e7e42e562842186bec254bd435f64354e415620a76baf4d22267acad352f4968bb7a8652c86548c3683790ca35d7a17a5999459c167e236f59ad644366644cb34348b1be821a6f5142d721abf538cf31c0de2909aa153b5cacafdf749)
(u 5 7 0xa77a8a762b1c69942284ea2862a0d73ed42c7135a898a8ac34d349)))))
(br 156
(br 134
(br 80
(u 6 9 0xaf0a5628af53b0c0ba555388ac3cff45828ece9ec7ceed3089cfd4642d5e28caf59afc0c2a79e859c4e164be2ac70a56183bb4d722a59612b8a9dd7ef7)
(u 7 11 0x7ade5610fa7f8b56b9ea890b520915a484bcf4c55c9152268223eb317647cd759a26c2812c2ac8c5b881dee2c517297226b608b1dd4ac55044dd0f8fe069a25b1f5067e5e54914e518d743d5ec525e44d042fd1217f5f15f0f5ce062a9102cf2241584fa18eb32fd121a65fcbd2b22e3e8d353c7d72b1))
(br 122
(u 5 7 0x28d2f0dabf19a17f03142b38fc2c5985fc7e0663c3c285660af50c2d8f13)
(br 98
(u 6 8 0x45457c5c2fcd78bbec2be8a6b9154fc6bc5d52204b159858abca489136afe071f0da2bd025993f15f4f26c6bcad5313)
(u 6 9 0x659ae81040952d78f866cd4a9898b31ae6386bb3566819e85b62a2cca98fb5c4555229dae31d7f1318efba4a84898d714efb44d021af1f818454a157c4c5462a898aaa04a18fb5d66b9))))
(br 134
(br 138
(u 6 9 0xbf20841cbcbaa102fe1eaf15eff918d72c46b9c44c95431d665f8b56b9065f59057aed8a1ff234cd961dd7e4cc57cbdae9111711250b1d661c4896b889a857ecd)
(br 123
(u 4 6 0x2244aceebf0af8d93b4b4af95b5c3d92ecb)
(u 7 10 0xa732c3bafc7a9961eac75fac47a8751427d599961d47d5f857c8d2f54c246775f92f4dd664f5d8b1092308d7609f44b4d3308651f582f50ca304ee305169153cf42fd6235c25d5e35cc360bd46ba2ca953ccc2baa59dcb35188914e915d836a455224448aa55ec5)))
(u 6 8 0x11b062d248b98f3d8abec456929a89abdc3de6b3d127a4c55422cca94558b1320618f3d898c51b43067b710b35d98b498b848d670f0c19ec5c48e1e5444f8baee6af5))))

set_option maxHeartbeats 0 in
private theorem b88 : ClosedState 218 (0x1004002000400001000000000000000000000, 0x2000000000000000000001151fff000000000000000000000000000) :=
(br 103
(br 105
(u 6 10 0x2bc61a6c4652b4793b126ad13b97a3f2b538a714130a331f0872bcc3aca772b3b8af116619dc45a9c8f83883a8241d1641d8653dec37986539745389fbfc816192b41d1f379dd36b9)
(br 135
(u 7 9 0x113284d63b89d982c353b441a28cc7cd62a3253448b3b845ad54eb90872bd768d96319b130f2ff0da4ca3a872829294eafad89910ed11ad63a34afa3a57a849b94e4dd5b23ad676b30d22d54a12ed112eb51fe9da2d72116f76187741c7fc0c1de8e9d877a1bdd5ecb)
(br 90
(u 6 10 0x2071d13b529fed108730c969379da958e3fe0623c87107bfa2d9ab30c37bb2c25e064a5412a3377bae459825759a8cddee1ff2d28e4668261232af91e06d7)
(br 80
(u 7 9 0x839479da3a2cc614548e973517fc0c21c42b0da206f234eec311d9ba1d66c719632c8e1975f378cb4b8d1186cb96929136b2d7c32d8630e622b2695cd466ef71861bc2a92a8b5c837c94c320e9ba2d66cd)
(br 75
(u 6 10 0x53b04c7068a6d823dd0312acd96a32d7206668077accae066119b298289d9ff038cae4aca3a475312b298cb5eecb)
(u 6 10 0x31c31ebe9bcec2bf2b81bfc1a2a52e676898c77fc8c6884db448b7f8594c218f5f3aaa2ff468d107166acc669eeb91337bb2c7fc8c4c4688e6a232cc22ccb93ad7c34461b2cb97b8b366cdcdf05))))))
(br 123
(br 107
(u 7 11 0x2b44bce24ab0c988650de71acb2c0c3a3cc461d665a159afc1caca5e82ab051eb69fd652e8397f1854a1febf8c297a089729458cb95652e1854b519bad4a39319d947aa897a0898d1d3b14b5585849216559d415e933286b32cff3b14a8aa2ebec9)
(br 101
(br 127
(u 6 9 0x1a2326f669d955115147cfca88d30c3652c551988ad92a8f26e7f9f9ec26e8225f612b6979dcad87c5443d5134d1ea5)
(br 152
(u 6 9 0xbf94782abc51e5b3f030cdb652c60a9bcbc13e5e1866114f6526751378c95790504d61962c93fd7c578a522ca7ae92f22657d1e4a1849fab50761852cec3d86148d1da30f)
(u 7 12 0xad41c3893f4bcee971424ba9c8a92e7f04795126a536911e21f7926d6d2e4dd4a4de0e504529736326c3fb0e7f1d1438783f9ee7e254ab528a1c3e2b1325613461984ee2645897d309954a3255114ab1a6843d1ea50c32e4c230cfe979f92f2e656c3e2b3b)))
(u 7 10 0x6b1436903d378c92a89b349dc61cc497a7e186d39bc74899fe193315d8ac9dd2f1070f2b27f8818778fd64df050695393b47ceec914e1ecc23aa8586d11375aa0a47d0714e83dec9dd0e1e2ac5aa046f2bea1a7ca720e53a5d864acb4c1c3fed225a5cc19313fed28f23a24e629da9da6b9)))
(br 83
(br 105
(u 5 7 0x3698294a2b0f0b99d9eb1f1225c857ca63a21e57d451598897ccdeb07)
(u 7 10 0x1231ea28e91a5cc96b8b98ab042459620e41d172d2a31b3046489146abd770f20e8992d142b3129968c99db458648d290fe1551f472168ccbdae26f3314799c6483a1f517a8bb4548a92b99d7c9593b8a97620af535e67517f848b24a1162830f60baa159a355ec7))
(br 107
(br 88
(u 6 9 0x2acc90acb355664846506c720e64b36666118e04792d8e654b9569911f4b8ff64832a5cab0ea42a0d8ed12c22c8e2294431371b1464d9e60623c4ba0d8eb5)
(u 6 9 0x66a4654696b512515b49afb2499c645aa062bc25e5a64cbd8e47d19147a5ad459515a3b24ff0b085a532d12e4594157aac456be4ce16c96693325a9715e8fb260624b15156494d164c2d8e93))
(br 99
(br 101
(u 6 11 0xcd2bd150cd97a7e3d47ad8c234b552ced139493b44cff8aa4c10d222d54abb08f5a89dc641cca5688a55adfc961ea66d8d133fc92a66af20e59866994f652e543c9a657dfcc2122613443ca64eeb1)
(u 6 10 0x1fe165dab44ddea3068614a8f0e643a0d62187075d861c1e16d11ea506861323fc87295a3475885a9867f082309424949938a4e2a21e9bd443cd0c5aa95762621de772f16a6887f61cfe16b3))
(br 131
(u 6 9 0x40c2bd62cd30c5882e4b54da3c998cb378cb45a5c107335c8b937abd26d30cb22aa1877a8ae53e3fc69bd459ad2b947869ab4a0a4ab30c24c916cb069cccc22ac8d45ae55ebb)
(u 7 9 0x176b92cc20657a392ecb1574dd9611e3bae4cb5d82c633b3526cb4b893061a39473bac46590e0df41494eebb57c3c057d1d967f8a855e2a40cafa3b2d6247c2b86747d1c4d85cb4d1f371374793643d472a33759a1d76ff)))))))

set_option maxHeartbeats 0 in
private theorem b89 : ClosedState 218 (0x1004002000600000000000000000000000000, 0x2000000000000000000001151fff000001000000000000000000000) :=
(br 92
(br 83
(u 7 11 0x2563d60f2f0521ea9dcad07bdb3c62eae50e770f0691f582107b8ab65f05546a5cc1489072770f091acc7cda770a12bc43caf488db31ab91d4c69220f334f5ea22a22b7b5659f2f0615f92b97bdc12e86adc3e76282f522ac78ae8c44bbe915accee3e81)
(br 123
(br 75
(u 6 9 0x999e492a449291661cdc7f89b9dd04094f2368ff4ee4a177376184dd7d55998c498a3a117377fda498865cfe3a7f892cdc4dd06764b)
(u 6 10 0x50d7b4d93183cbc8a8cb5dcfc0da9b65bfc8386d077459e536cf13fa0a665aa6247c40cbbcbaa3377f88b2d49b8c6768f12a204ff284a54786151840dec5da06914d8951f49998430ad526bf))
(br 103
(u 7 10 0x2fc494c39f8c38f88bab9dc978811de7e4bd0fa189da076755c66cfe56870f210d6a0a47745cdc4ce1612a49abe5624c61a55761bcc34d850dec4d9427745c1c8f82591e5f986660e24ab346d9281dd36c114a6d618ca88323ef611f7b1de7f2b0d6106a11489348cff3bcdd1697)
(br 93
(u 6 9 0x23eaf25eab8978f84da5c56a3e6eff24a2666110e7d4a8bd9227d10e4ba6f332d50221c6f494eebf09b499960fa9516a815f8932068104f47cda9b186ab479251f447a2c8fb0d2e103334955f07)
(u 6 9 0x41c5784bc7dfe4cc6f0978f83bd9e2a7d2d57e12eff42c8eca47fc560e9313610730ccc4c60f2557830c9424cf2489f57e57d2b1fe4ecff30c947fa2d2eb1)))))
(br 100
(u 5 6 0x12eacb3531162ff1ee5789e96291988bb3ddfecb)
(br 88
(br 95
(u 6 10 0x17d24c9fd65230799288da7c48b1c3ea056a1025903b565026953a94488c21a64a0daa553cc41b54e1493c9f4a1272a4848b1c810e9656b1d0792726192959495333e8794e43ec656aff)
(u 6 10 0x1a49b4743e916ff3342beb214e879ee0ca3f2b58ea59d834d2452ce48394b298e82cd2450ce5199893910745692456b27922a1e6ba8b1531de929cc94349159c8a58cad5fecb))
(u 6 9 0xcb1e47fad44f4c36787faec4dd1661b3d362caa8c654e2924accc31e92a09f40b33d4a63a7fad4508d298894d263a2f3197aa9d7ec1))))

set_option maxHeartbeats 0 in
private theorem b90 : ClosedState 218 (0x1104002000400000000000000000000000000, 0x2000000000000000000001151fff200001000000000000000000000) :=
(br 99
(br 88
(u 6 9 0xcb16a68a66a510a57cc44bc3fd1e66f503e94b3b4ce6e2673b9781e51e71098dfea246cbe2d4bfcccd19d9fe8ed71a23d47da08adcecfe16ad10fa7ad04e2ff)
(u 6 9 0xa51ae8aad426685538b567833d5f3b4c430263a0bfe2aa12a29e9ae33dfe1665dbfcf224c41d334f54aa72ed0ad10a58a8d7455263459e3fc68cc4f527a5449dcf515bea9a174279a24db2a954ec1))
(br 96
(br 107
(u 6 9 0x33ca0aaa136ca27747a891f9ea9c989ea16b632f33b3eac42e59e2827d58c0c1f4c609ba4ac4a0ae4f230cb2ccd4b15)
(br 127
(u 5 8 0x598a7a8aec5fb3c5942fc9b515d85cc7cbf679630326229d7e5ac1f42ccb68d5dd057315)
(u 7 10 0x1955fabc678992d4d121e4dc4f6f3678da9d7ea5151be88ad248fd46ca29aa4cf4bed450247d0f48c87df682b919e979078a8bca9cd130e1f311658f85fc7c5de3ecf8189d93bbca9c53b0cb2aa258d061ef5)))
(br 93
(u 7 10 0x3c91f5cbd53b0bf9d8a3a1ca3a5e3e12ebaaa2d19bbfc5296a4c41f682ff5893123f3b053ceed6277510daaf0e363a0bfd731516a2d47f9eb4158856531a8bfda23449891b28f519ddac7f9379dd0451d4d2a3417fa625ce768d1a2546d63fd3ba09c5730f)
(u 6 9 0x22a07945ae59e0da6323c3e9e56341277330b126f596b852562d74de76196b12564acd79db3dfe13729d96ff0cb588bf32e2a18652a8452b442833d2aab2b967cee1eb5))))

set_option maxHeartbeats 0 in
private theorem b91 : ClosedState 218 (0x1004002000400000000000000000000000000, 0x2000000000000000000101151fff200001000000000000000000000) :=
(br 133
(br 100
(br 107
(u 7 11 0xcb23f032ba92a66cd22a8388f2fc552b64ed31bf9fe8e276392765597b1c655864c457e7b3bae94929e66c127229430a6429d4b5f1074b14e652926594ead27aaca767dae94740c49962cd92830515bfcec83cc666af)
(u 6 12 0x2ecc1163a392ecd04fe8e4952ebf66c7c15eacac6bf66c1c29cb52bd962bc2bebf3b44d7e29c51afd86f7083b0d1368856e772f27689cfd660b29ee9fa4c7bafa94594af48cc499a4acd44d7ec7))
(br 130
(br 92
(u 5 7 0x40c5d9ae678770ea815f9334955ecd098aee0e2d59e4a582184910ee40a9cbd1259dcad2ef7)
(u 7 12 0x66cec076733106ba924c92c669ee764e6623911d35dee17e6bbde7281063b5ccd9d9078e82650ac733662930c335dee0b3a3b5d8ed10a3cc453d4449951b4835e8f31bc93449ac53213b53ac6720d79da3b8f13f8edae52c1))
(br 150
(u 6 10 0x5ab5c5654a2fe2612699988bf2d5aef714a98a261e4b56bb1c6b8b59484b24d32cd081a944aa5dae226b529c4fd479da265e5892c662995fb045e5322449da965216af717e14a85508d75ab1eb2d1)
(u 6 9 0x41c2be7f23c58abe8e97b5c2d6268e91d44d8e475a219e9fb34678b55289fa671d4bbdd7224a24e26c72273f286494d11034bae4c1b9cbc2bd1d35d8e66c1e96bf))))
(br 161
(br 123
(br 157
(u 6 9 0x77579fc9b22a22aaf3fb245794733d362948d2829b60861dcc5515e7f64afc33cc1898c961864ad54ad10b5b588aad6b20cf23992b528e64abc9291f43ee6bb469592d53712e60c1536b9)
(u 6 9 0x47d76b914a60865c3d053255e4bc51d1b0f5dcc443d760aba3e8d87aed7243cc90feb5658cb24abb057ac5967f27e4fa6d7f13))
(br 99
(u 7 12 0xa18aacc8aafc15a77185565a8988b2932957e0c29313d66c8ca550ac42772997a0e89b442ccbf16763668774f6629db241473b99f491eb292523c8793b99f59589133d5a27117e265394a5a2455310b35dc4d928d)
(br 93
(u 7 9 0x5052323a4dc4dd7f1f1565057f077ac0c2fd92132bf608b938810e995fb041be0a5aae42557ec94db34346b2304d19c931164c128e37b45324c453ced920f54cb4498b24988a3cf4a0c56265ce76b946868d641e5a2992aaa6ae24ecf5a0913b4822d2e3d2d42091e79acae4e30f)
(u 7 10 0x162bf1963d446c3d72cf19e8e80aacf5ccec33d727109dafccb589927f87ad40ff0f5391309381a6c58887cee2a7f5f90303fcecd63d8b945c3d9ec10b108b5088b4bae59e2fcb11422e52e2849757b3d3626633d154cafc4a415f5992c557ec916665ac4fecd))))
(br 168
(br 63
(br 104
(u 6 9 0x26f5d7bad47a843e7e9dd6c6b9ff37ac9e44150fad82854b3b3d66e23ac123ab51c8b530483b1cd3291861ff0f5d88e9e42c60a5fa158e2628e9358299)
(u 7 10 0x29c8ead450d64a0a4a5a8c72d5422667d1968b23ab5a49e45085fd8f332d4d2143410308fb7f63ccc6bad4f3290ab658bb31d7e1f45a9b4d73883e90acb5084993d33e46cd56a64576ca8e8bb11d5ad24f2296d72671d1236b8248d27d5fcee520773eafd32c1))
(br 70
(u 7 10 0x1fe2ee6299069529eb292520ff98aed66294ff4c57ec119e2fdee282f705567856dff414ddef3b5a89dafc95a62346769309b1ea62132554fe76cf609412830f21e91923b2a9b312b63dc2b77594ae30fb9cecb2a9a304b9c0d3240847dee87d6cc124b03a0bfd76b9)
(u 7 11 0xa55f9761e56af70137a9afcf2bb8185f8f2cf7b86ba659ab125a91aca8e8d733cbb2665ad24f24dd5b3351d26f3b94867b445ab5c26265a487d3454e0bb1ccc66ebf4cb0406d3cafc122475d8cb2842d11caf7bad68215781bfc5da0707918cf40c5f8a167b344eeca98bde6eb9)))
(br 70
(u 7 10 0xff9cad44f67214eff4cb1c0af5fa627fc558e30c22a7b9da36bf0b59eb2deec908b6788aafccf7b84f676cf40c456269dbdd6ab911b4552605ccecd644c5a9a33b49afdee344b7a724eeca4ee7a085398aae59ec1)
(u 7 10 0x796bac428ed758abc2cb1f2c57e594b1678124a3cedaeb1818912e45f9af231aec98ab0435d921925cc7d2607d64932d75885fa644cac45083a9bcb2a2e0ab967b345183cad5a20eabf0cf82abc2395eb55c8cf0b182b5c2e60a51d1d9b8ffa09371ff419dafd82f7)))))

set_option maxHeartbeats 0 in
private theorem b92 : ClosedState 218 (0x100000c002000401000000000000000000000000, 0x2000000000000000001001151fff000000000000000000000000000) :=
(br 83
(br 122
(u 7 12 0x9db4c3e95f191192d31d99a3e57cb4a0aa9ad85dd1c8cccd1fbc9842ee8e4151d0c34a8a09754719998b3a8e3e8902e84b67233755188ca157e34ca982d4420b5b9d8bcafcb5c169e2a50e34cbcafd02c51476298f325a73d0a389c5c933792a58b13)
(br 157
(u 6 10 0x2be2fea33155451e636116d5496d62c4c27dee2ce8f1f030e87b5d46622fe2b430d35c8c32ed6632454ef2875fd3c4f8a93158e5d9a75b)
(u 6 10 0x3444a6ae2cc9ed363eb9097a9aafc094f176afab8add1e5b310afc093721c7bd3c5dabeae5ad5b8fc742b6afc08fb96bfc6185f9fe6a20cc908961a85521eebcafd8b13)))
(br 95
(br 137
(u 5 7 0x3dc7ba8e7f068ced1f7b91f1533e9fe8f352d6a78a521da231df6c5)
(br 92
(u 5 8 0xc2208b69310a36aec6787b25c775d926551ee1dc9f27735bca34518a34a8eed3)
(u 7 10 0x16b15599d9d431579dbec6287721d767bd3c7a8344b74316b1f9d84395f1d3d47ad3c68915a18938f8f7a7ceeda830992da3606d43a648c9f5764edf62c44ee3e316d6991ef1728efbc88a52527d11f8c98a990c5a3a52fbb6a542af1dc58629772dbd4529262dc750e474cd0991058af5a7869aedff37)))
(br 89
(u 6 9 0x8fa249ba9e1727745c874f82569e8745d5e0828e9fc7fa344dcbe4a83e9548d5cc652ebb13b899294996247449bd449abd8ac7)
(u 7 10 0x7ab1cc590ecf30c1869f5c8cf31467ae50634c2e6823d43dd5246ae5a2bb3bc7c4d4a95c85d9fcb6aa4bc8f7448cf94cd5a21a2cf0f5a78834c8559ac8368b1d8b130f56289bbd5766185caed2e3149d9eab90774992ea167844d9ea108b52b158efb))))

set_option maxHeartbeats 0 in
private theorem b93 : ClosedState 218 (0x1000004002000401000000000000000000000000, 0x2000000000000000001009151fff000000000000000000000000000) :=
(br 123
(br 95
(br 157
(u 6 10 0x13f1f15f6495599895204409276b3fcc9a09f44ce962e60a58cb59fe5b32682992262e6aa3fe82d12560a3b38bec6164692269a29f5f8587f42d92a7)
(br 133
(u 5 5 0x45cc722e31d437314217d0244d8f4914f6ba3b03)
(u 7 10 0xab1492be2e1ff513363ebb2660ef492bca18bd2c23ed7a89512a2d74c51a4744cb5d8b1b18a55d03a7a6215181a35ff2b1fe9888fd5c8fcccab91f998bec60910ed9c5cd44abae695819a797e9a5550512a5cd04b62575747c66a55319ba6ca089ba189b97ca16294947e6b13)))
(u 6 10 0x63aac29e3b0511f29e8fa9e3ad3129185860a51be6ec3558bb1fec38283728c4da542254e14e5d245368108fa9d2247d467769ae48998e47d86d1112226a2628a78584aaa444cd457c2d92d7))
(br 138
(br 107
(br 125
(u 5 7 0x22e6693077a3ae24ce9b490b1c6d0ba3cb44b9132fd8e15798bfc3f8ee49d3d473b)
(u 7 9 0x419fca71062d6b6a48a353a2499a2e29c85a2592234526a253e767f5ad2c448b95a8b95fd045f98a2d43f94e9732853a5c6556d34922b544cb42ce7d4c452db5060812ca94a3a9a28e6a7da4844e0440b1331294165064b9f54e0818590f332d440840a24933ea8d7319))
(br 95
(br 99
(u 4 5 0x13f2949f94b3114eff0a1b0aaf13)
(u 7 10 0x93227350a797a3e8ba94cda767d8971ae96ff1061ff17a487dd1e26b31fe0cda7db5064ec8ba66ffa487dd1e261fe89a4c3fc52cecb28519259c4ae5e8fcecb2af5389aafb4b3ec3fc9ac7ef6a3c642d94f47ef3415ca04898cdbd99f5ed220b664d9c7dd1c7fc5d4616c47cff8c98aa319a899feae77))
(u 6 9 0x2263fb1c89b3c2272d7fa9c57867a6e6231e26c507dbfcfe1f6ff5188b9fd8630c97bfc30caf32cc4225863edfe690fe469f58eb3051a77195385794f4f8b8a72ec4bb4dfe19b3327a89ad59eb9)))
(br 141
(br 107
(br 98
(u 5 7 0x25e2a579a7a0c408af264a7a3c141e4ee968a551deafb15e1ec835286926546bf)
(u 7 11 0x54b355108ca5cfb978a79fc29b4fa4a5b199e9518fa9c448969f7471054494a2268f514d8fb54832a944ed367d8cac4469522fe6a25f6d53e320bfb6934a72da954db3c2fd5ba397356e5e167474663e15eb546453c169e18e970bea89fc67a2e6f0b))
(br 99
(u 6 8 0x1a6bf26e4dd7f0b18668b3c8b861cb54929e59d0bafbd66e2bcd1276bf3d65ea723a488499a5ea2829fa2f3551d5e0f57d88d9bd745f9f66d2fac4cb54ac5)
(br 103
(u 6 8 0x1a6b923ebba5c4b54a4cefa9a9778fa9c9d877a78fb89d1c5f9133f85f22c5189b294fea1b4a6644d6b37)
(br 95
(u 7 10 0xeec3a9cbda320af1d93ea799d9c0fec57ad1c5cc34e7a85d263a5252d988af4b442ed349a7c5c0eef5a391d625195448e9eac59e84fbd66621c989ea9b10e40ef2afd3e173729e2aaa8cd54d7a8cd8999129c8cd1ca6d9e771f)
(u 5 10 0x5582cf5b518ff8d2cf336185565ef569a9c29f495d95e262a7d2498cb54f17)))))
(br 129
(u 7 11 0xbb0225729b23eb35dbfc958ff59b1c41877172285ea838fb3c21e3e2a2255431f7a92f0abd45678c96ba0c7e3a4ac59e532f9d93305ca6f515d951285371f7fafc5fa0a216a3cec2af492e69f33217378c882b1456dfea7b3d0b958adadb3f2db379493d2325d5915fd463ed7)
(u 5 6 0x33ca723e4d91f53bd4989eac50a5989173ed9a7a9febf)))))

set_option maxHeartbeats 0 in
private theorem b94 : ClosedState 218 (0x10004002000401000000000000000000000000, 0x2000000000000001001001151fff000000000000000000000000000) :=
(br 135
(br 137
(u 5 7 0xd12cca716668db4a6a7a5062a2ed41969574b6d2c52c6b495353e5a2bcb5cee9735)
(br 157
(u 7 12 0x19ed10b1dd47bd4572545a31f0bb62845b0ca8af6bb5cc1c6798efb15e2258630d8eb32d65794a04b16d26630b67f041438b76d41866cb5754a8a8a94cd9b8d35cafc6194a2c45d8a86318719314d3ba8a920ac313e43bdea2a7)
(u 7 11 0x1a6bf23e999f6c7881da5510fbb4aa38f5282eea31f4cc2ee3f3f2d337b5c7466866d6c5fac63ecbe438cf61dcd425ac8728483ddc6997f63ab9072cca5afd5f310fb5f8c324eca2ec1ef3548d0a49afeae173518f8cd9688b2ac5c97e59aed5f4f)))
(br 123
(br 95
(br 157
(u 6 10 0x266234d31675aa6a64c2e97754544dd26b5a8e29453dada62969312ac985d745c98f2d88fa9c69ae6c685a6f51)
(u 7 9 0x81d75150be4d50b6b96b42e3a24caf98d9c4cd1552e6234d0b8e885d2e26a11323b89aa6cd34f852b4ca5c2c9fa669b4ab343b89b4f9372176d6b8cd1263bae69e42d8f15599a94a49736b8e84ce6e9326f3551e6351))
(u 6 9 0x1519a95d52b0cb5414a7853cdd4aa3885cdca3c157616b3709b99c159e14f8f14fc7a94136879f99f6b69ae440e6e27735a590b0689b48d49a8f518292b2973514b57c2d92d7))
(br 129
(br 107
(u 7 10 0x9acfc5ac7c56d3737119528506af1f4fed71d266959418f9051375b2472b9f8416e62d64659d054bcae8e185449a227d375b133498bf62cad0b9bdb49e849afccfb3825f2eb7b3e8e59d4b4167e0d149afe6f3b)
(u 6 10 0x9b4cafc979678f89ed060e27f5d4cf1e266bf1335757f8f52862c7c8fa7f07b5c7420d9e12ebb31c2e646cf8381065ca5d2664cbc316ba2ed2e35c1c246935c95d52cdd7f3b))
(br 138
(br 95
(u 5 8 0x214a120e932daa4a26b30fa66af6488a7ac7175192f45eae7714a296625b44ecfb496ba26c7)
(u 7 9 0xb322644d672f13144d8a5cb3c15eb9a7a631725e66c1c9f89fc8c55d46639de761c4c519a8914a770c722d6a4fd2f4b9a65a48cc918e27c9db1ca5a2e67190a39f8a399bed262d54112f44ce32d0b63d9372316758a9620d6d97c655ed7))
(u 3 4 0x9bafcc309553e2ecd)))))

set_option maxHeartbeats 0 in
private theorem b95 : ClosedState 218 (0x104002000401000000000000000000000000, 0x2000000000000001011001151fff000000000000000000000000000) :=
(br 138
(br 107
(br 153
(u 6 10 0xa0935a794f51e628304c48bb2d3d068fa9c59682b9045d1e6212f3192f52d3d4752e6b6d2768f86bedb67a3845d969f49)
(br 157
(u 6 8 0x46d4b0a7cf6377b236818b646caf3fd5c26c973e97252ad42fc4dc09311f4c65b54ac711a194b9408b6955312e5122c54111fa4a04faa3)
(u 6 9 0x12ba79635ac0c2cb4914b6da3853deca0ad4b3a8e9f1b0a5a391ba7b1c25f4d4d56a4d55126a4908397a2e9e48d2b7d89794fc09f491a5eb94c6835714646c4db58b93c845db54d5954b4b)))
(br 127
(u 6 8 0x13b47d67166b114f4b055e82bb30d721e4bb59cbc9d8fba48bda8e81282775c8a3326bcc3ca5b1d4ebf)
(br 152
(u 6 8 0x2af2b0a3283575f8a563cbc4d85dceeae638872c42a77d50502bf99c1c14ebf5285dacc53afd5e504a0885730f)
(u 7 9 0x4bcc6b325e0a2408866a4d692a892f25e790c3c090f30efb3da0ae44bd664bcbf25e5f8a7c09543c883102a75f9f55e2a2c510647e921f4639025953afd4a10f0718641ca75dc3c2950e3ca5ecf1413b83ee343d40afd733b))))
(br 135
(br 168
(u 7 10 0x13717d40cec998ff9bd9c628a71e44dd6653a1d774b1310bb40c771e0b959aec52972c50815da9efb3d0a5418f5598af294cf34d4eb1030a1d4e4ed722623ebfc5050af5bc8832e49d84ec42a53fecaa6cdc8217f9da0c45dea7fcdc25d9e276555dae4b6bf)
(br 150
(u 5 7 0xaf30c2fd5e4f587310a35f8606cb3b978b2cee7aa51475f96912f62a6761be8c54be6af5)
(u 7 9 0x26297ab6cf1ea978f558e6a12fb2aecc598d1c8e8f59a94b98ccc4cd722bc594816254e85988284ba4a8f45295453a163b3d131131abb3eb62c7358f87adf42fca744c749dcc42bcb99da3b359986896c3ea3a98abc2848553b0c26681c791d4eefa4cd4f9aae67b75)))
(br 129
(br 168
(u 7 10 0x52cec99bd57f371724cdea4f4438bf4bcce3b1f14b1579edf5419d8abcee3b0723e26ebb4d96623a1acfb4f0bb9bd042ee6ed15fbfc23b3d4163e133b4d3c2d71d9ea0b1f498832e5052fc41a8d9e20499628831067d26562d7)
(u 6 10 0x10b23e47d6b1af795a94d4f5a22ca4498b354f69f57043c763e1733b8389b5b4654adaf3327aa3885afe6e4d48ecf6ae1a2c5a590713d6793d62b5e676909eb5d4a4ecb12fc5897f7d4d5eb2d))
(br 141
(u 7 11 0x2765b44ee7a97e4c9edddaea52aa35d5ba4bd49bcc47a899bd57e2e45fcc65e27ab925f316788928e22e9ec508ba7b3ca78f5a3840abc2bd168597a9daf6903b98b2326695d1dae3d45cb3c4ed4a505724cdeabf10291a8e10a2152b5e6e1733b3d56705cdae833d0a3a6ed7b68a74dd337ac163f51)
(u 5 5 0x7fcc43fd8a3fc40ced7ea51fe9da6a52499cd65ef5)))))

set_option maxHeartbeats 0 in
private theorem b96 : ClosedState 218 (0x4002000401000000000000000000000000, 0x2000000000000001011101151fff000000000000000000000000000) :=
(br 152
(br 138
(br 100
(u 6 11 0x14b7f93b87a9c2bd76142c32bc8d63acc40820ca73fd7c770833f94eaf3289b0967da9ce21369aa8d12d708d1751213207a8153abcca44cb6b1c469dd42bf)
(br 92
(u 6 9 0x691358785fccc9da8ebe8a3a7789a8c3c7a48a340811eb34aa0eed33e89143cbe89455ef33d428878f4bca451b41)
(br 164
(u 6 9 0x34c898c7599af2d0ff19e63a8423512d7b98d7a79413360efb1425954b235413e84125b75328b2d04a0a44a08ff3192d5da2771448b8a84a3b132d1579ad04b2bf)
(u 6 9 0x1f73bb8a345f46bdacff9da2f2d0d7b5849975fe9ad04628fb11b0f5988312d9ea9ca0a5b135f91331425e5a7d889a361eb312d538fb2af4189aff129914235cb2a9))))
(br 135
(br 168
(u 6 8 0x11d34d2cbb12379179a585f4dca75da642bc53b0c7a17d53c14a18eaa4264a68f7c48f51a62542b9)
(br 150
(u 6 9 0x4f59325ccd091628c3a1aec62de4c491a07a16ed221ef2bb62a642fcd35db24ad853c16664168ea9)
(u 7 11 0xb91eec908d3148285fcd4c546de532142c517689a357225ccd16634d4ebb64dd44c83d548a92689aa64598f753aa6ca4cc1534150eb6a3b3c50bdd120bb8ba4743192d317e678b90d4d15d83d176a595444a154f359e91b2ad8107aa657f4b0f5448f54caec2835b4cc858e843b1cbb1eaa58b69)))
(br 123
(u 7 10 0x2e42e4c331d43372fa7f857da6570511d549174acff5cb4c9d8aba86d220a236ba23505a8de41eaca335421855f694c82ecbaa1532c52faa0ac4a88a1b4a26923fca89419e90544a6c829430b091a88919e9128d5cafc8d9750a144da458d757ec9)
(br 141
(br 168
(u 6 8 0x3ed2318e699f73f27a5899a12d4ca9c4c8d349176b95fc5c5196266848a24b29234eefa9aa641eae57f37)
(u 7 11 0x1574cc3d2846bb2446941314be91b79549795c899d0455a466997ec5a485f616b14f5935d0a7a8323283359792f095639aec5ad85dcdc2ed1262d9e6635c113499bcbc6bd2c62912bf858a1142b92969928255d7252d32855767b6918a9b8bf33442d3264cf62f2d))
(u 5 5 0xc7216a0c1c22c7aa9e0f230a9628a75e499d257f17)))))
(br 160
(br 100
(u 7 10 0x177330d7aba1e8dc7cf72360bf91c3d1b5d895b5def6909b58a3635def5d1ae2ecb12559a12a9b0e29ac3c04d4acf54ed37acb42cca14689ab5c292811dccabf48889284136b34494255152a19959b15)
(u 7 10 0x1ae9686ba46d28912dbcad29923aa91262a3239da3eb905fd45120b94dafd762a59f03042b15ea3fc8fa5af52f29911d61aa46789ea3576b9a8889a4481ae43f93d176899a8bfaed2362bd6d30f13d5c87d244991febcadaa923e5a89da6d7eb9a888908981db435cf244d129112b81ae6d2f7))
(u 0 0 0x0)))

set_option maxHeartbeats 0 in
private theorem b97 : ClosedState 218 (0x4002000500000000000000000000000000, 0x2000000000000000001001151fff001000000000000000000000000) :=
(br 123
(br 156
(br 84
(u 6 10 0x9ba5ec318631cc34382e9fe37b0e6ea11722e4c39b8c730c97aed0f0f093ac922478c332d0698898b0cf60eac34b8c732d4ac9)
(u 7 10 0x2ed366bd643161e11b0f08d52afd8e0c34bcb444d9e61c3c9589dca70a1fcd79f8b5d0537a6842ee32d98afd46850c96186293618b311edc44db5caca9e9dc0d7e0a1989031fd4abf63825d1b0f2e281afc628cb53b257691))
(br 150
(br 152
(u 6 10 0xa52a2990c530899a8d642b28525d7e52d8e07262a64c95da448292e51d415e4a3da44b9435943861a861612e30d43599b9130419b6ca4d2c461b1592a9)
(br 148
(u 6 8 0x12f2ee83b1cbbafc5a952cf26a648a9528910a597aa69e2944ba44839075697b97aa6b2c318e5653542cae92e81db56a08b34ad44fe76c954b5c54ad21ae52ad450aa59f13)
(u 6 9 0x3241c483b25234f02a90f514c863a2522324c718a44cbd535910f5d863d6c2a9227f9f8bc9542a50f5967c4c2d4a964ada2d45aaa425d5241ac8ada250725d22d7)))
(br 90
(u 6 9 0x153a14f4b1055112917f892c0dae2570332d73690bb448915488fa24a96b93b1075d9af1f32d735111310f4fe776d54937206d744e1635ed224d1f0b89a47f52cec9a94a8fb5ea329)
(u 7 9 0x753156d23e35e57592e464867ae4a587a1626f3f1962e4c3192a59dc3edb2918611b3b284b19439bb2e1e14e7724ca132d93311fe26a37a07296195906facca4ff07fb2e4b318293b3fc9db0e3fb0c5c95914b3b61ca413746ca6765093765cc61f51))))
(br 129
(br 90
(u 6 8 0x3249eae435c54ae59f692db2d1fe162acb5e5b190bf96a3a25b1942daf2919e638cf53d724fc8cb3c87a5cc78e93f22c5095221d36797f844c2c9293f41ac4858b98c8a354b3daf39)
(br 84
(u 7 11 0xc32b2d71126bd0430e7612f9db1dea11e67cedaf2908ea8d05349474b45d99f3b0ff5dcdeb208f41b5c9bbfd621ae8eac413782a1dfe30d8ebb0c382b3e8221ec723acf11a28cb14bb5e53511fe25b0f4bcff6391f163190419b562c96b859c3d9f39)
(u 6 10 0x1194bc3c5cafc26e8925d7e910f24de362ac42d51338c58da9522c709ca6479245ea09dd6562d714258bd485a32142f52da3dcee52a52b27a9e4ada8220ef515ad794a458f2d)))
(br 135
(br 90
(u 7 10 0xd0962a92c632c33d173bb6ca4588a99489aca6272d25247c94883aec34b3e333b5c854ca452c663a32c4eccb51e6f197fd442fccb5894e196b95dc0b942a1d663fd2f5b11a36a3b3f5d82150ea514b1d23a8cbfc10a659b51d549479ac4d9f39)
(br 93
(br 84
(u 6 9 0x162cb47cada673130e1976d9fca4678cb19f8745a36197474a4ad8774fc7e7f39159439317a86b29d872d17230d465889130e0a4b47f464156b70523447aac8c91da09e50f51)
(u 6 9 0x62a1c54632ff14ec311b4cbd4988aa25ca746ae41e4c93f8a8a5d1a1b48962a44263394c89ca65ea265860b131682f53c87129c3159218a99326829cbd465c4d232d))
(u 6 9 0x31429d1a4ecf562a142c5397a8c518a58bd453b0c154712354ea54288d15b8994ac548cb43d546828c3949514b5624eca8a72f54b58a2a33b09bd651361cb59ea9)))
(u 6 8 0x26685cc46ba821a4b198d44276d78cad4618c56b84bd4ab4b5e3227b170c7d66762fe173798cb489889a9451a26c318a85b5e5a0a799cbc1ddaf479d829d42851929113f51a2697aa5eb39))))

set_option maxHeartbeats 0 in
private theorem b98 : ClosedState 218 (0x104002000400000000000000000000000000, 0x2000000000000000001001151fff101000000000000000000000000) :=
(br 138
(br 92
(br 105
(u 6 10 0x10f21f4f21e2fd0f21effb3a1c5fa3e28dfe972765f8103592c4bfc3cee1e14658cec2c5772836740d3e3ea712f7f951504a8a82872c69e4ce6307)
(br 93
(u 7 11 0x4ec23f59a7cf40b5acc7e769ca0406f3c9de9e1e5fe4bc47ea2249528710fa79fe79389572976b13343d5f6712f7fd8d03412a24e5513687dd441e88b1f48b413cac41630743d0a53cb69625fc1c55e76ff0aa458b157c3cdb31)
(u 5 7 0xacd04ac93b94d4428e8243c33e1f4129f335784bd641af35acd056b03)))
(br 88
(br 107
(u 5 7 0x419f40e96d0f3593a8c8879b8a0e76b5036aa551948612a457a151e32d4f197333ed4ac7)
(u 7 10 0x1592b23eafcacb2c5acbf5a896c3df62d4999f62fd6a790a7699330e253d3d8e61b896b010df6b34fa8a9421ed315233d3353cc2c75294f21e83ccd5f311962bcb581879295a61665f1c44be0e3ecb5a3b2d762fcaca62871f422c45a9e9e7da958eff))
(br 80
(br 99
(u 7 10 0x21cbf17e439845c46b21c53afcc20d7810bf26dc56b3b05f9855115a8de069e5668221c30afe62af0d621e979ac87599f6c313b308a74294f276fb16b81269514c421ca32fe77971232b72f3090b81318bf1fca71f6612d54aff)
(u 6 8 0x17ea517eff19ec318611267b0c458f2ff5a8ff30d5f0317e8fa1e14f1f43d5e43d079889721ea72b3076188725c5ac1dfed3))
(u 7 12 0x6b98cd2b50d3349842fd2f3085ae046b95e61acd044bf023fcc79ccc44beb225f597f9ae4bcd7388d72945292d18435c752b67671aca1c5395940a8ea221c3c89abfcd7439c4184599c5fe6195408738acccb7f9866b9068220ebb0e2c70715d87163d644390f698c31868763cbc4185153a8e62a9))))
(br 150
(br 105
(u 7 9 0x61c2cc514aa70a7618a75f9145f9316298427331529172a2fb7fac417ea519ec33fd420bfbba9467bfd62b5142988ff41e964dc7aa9c50a629514e7a861cdd8a87ac8ac9ff0733c41cc256d073883d4c37d565036197898b143fcaf98b2d62a9)
(br 129
(u 5 8 0x296408a352ea2a918e2bcf2185522945659ec33fd6aa103fe9f593d5323d6661079db5d6ab1)
(u 7 10 0x54cc43d4c39ba5ea11ea0b53da95316bac4398cf4b8f54e5620c322932a7151b7a72b1428f54bc3ed9f595484e6623d4f2b10ff978b329eb2a95d8b105f9354232cbf58a94152aca859ec30a12b2b167bfd6b0f)))
(br 156
(br 135
(br 84
(u 5 9 0x30e6ec5176b90a8d35eaa714295057b1d8a4cd47079a6d45774b18a4c68e3ee672f23a32d4ab1)
(u 7 11 0x29502d302cd333123e2ceb7413082fc9a5534c8d40aec2947aa7ac75398aa10cb2e57608ea56385ca3b4d089b5cc42d882a569ac42cc59d45720ea448cf0bba7cf4498d289b893d10f7b29b47a8ae502224474ff9ea9c9a9377f92f9db3d42294ff14e5f8a565c7562b5))
(u 7 10 0x1425896a14ea967cbc539679d8a97ac7c14aa73165e35d62162d75a856d672f14d7acdc98962d754b1c4094235cff5891f11d8fb3c678b18fbfc58b5d5233c35d1235d9219f3d19e89113415ca048f99ea11fe65851d073b6bac56b03))
(br 90
(u 7 11 0x59c8b449339eae50233d43030b98f93712358b5d8e2b28728c24e3e204a510f1d3fd4e25ca967a8432d4a7f8294e2cb8eac49494e6782eeb287388aca1ca30939b88e55a7c9ba965191f9eaccc24dd4b28c8fa9e8ba673d08799dec9ba674740ae61f51)
(u 7 10 0x47ca387a8847aab66ec72d67f867a1eb232d6219f590791068762d2c2e8da29d0ab1639334dc4687a93cf22cc36ae4a7aca1c3c85c94f670c3592aa8c3c996b15dc3c9d92b4dc20e769ba669e2c4bb33c6ba3a991be821022ed649bc149586bd366ea3618f52ea5894fa5b5e6703)))))

set_option maxHeartbeats 0 in
private theorem b99 : ClosedState 218 (0x1000004002000410000000000000000000000000, 0x2000000000000000001101151fff101000000000000000000000000) :=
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
(br 135
(u 6 10 0x44c7d2911299a523363e334b091224662bba19fc26abb488895aa342bd726582554a3d5129153b4c2bc97659312c52947d66166650eaf553aa4077528a553aec4c4da1dd4aaf48859abd52c5)
(u 6 8 0x1fe8fbd4c50b16b84de630b5f854c7c8f952af698244a953ccc5f92f6bc2d8f1b18e3fcd75487f902b32e458b5d6a3fcc715220ac50fab157b5c25cee3691f5d90b63afd2303))))

set_option maxHeartbeats 0 in
private theorem b100 : ClosedState 218 (0x4002000410000000000000000000000000, 0x2000000000000001001101151fff101000000000000000000000000) :=
(br 152
(br 102
(br 123
(u 5 7 0xc730c69ae45482a4de935584cc2ca957b5c245433f9154b420493811436907750a4616bf)
(u 7 11 0x41c2ee660c748afc96b5e171b1a6588599fcb4cd4d35dc3c599ae2057e1246baa49113f83d240e2c75990b6b97f2d3b84597ec708bb1a5a9fb5d261122da5f103253fafc4492d4fcfec7508930569bce22b502176810cda459824ce3696baa55f15))
(br 138
(br 84
(u 7 10 0xff1073896644c8762abc44c8757a9c57857c3d4ed30a17d830caf3290443a840ef134388724d4a579c56620c8f15e652b49695e499c5aec71862ec4ed4ec36283bb0c56a56a76b8b49b4c295a839fc508e29130a2bcc3838c356c3d96f7)
(br 72
(u 6 10 0xd72fca59961b465198771941dd9785458b9186c540abc49823cdac52e55e1ee5cabccb45843b2cb921e838a0b02af205eec511a62902bf3baec4d42c5130b6b85799446a857ec7)
(u 6 8 0x9332c878c5a0824ac52f6988d224ad63e0432d4a31d321ae23d7e2e5a62e576af408b90a77baecc714e1168718abce369)))
(br 84
(u 7 10 0x35e16c70a0d9d4b998b332cc3087b6abe530f0c36292b46dae2b499cac43d861ed5e52ca596f7041559a3aee1e053a5666adb15a6165268c32bc56d94ea29d62cb09dd949a588ead703a8f4ad3d94a2fb5d2fb4136b15ef2d)
(u 5 7 0xa5afe6f0b0bf15e1dd4ec55dc3c12b3d6587310f53aed8ad31a631e964b840b1576f7))))
(br 160
(br 138
(br 102
(u 6 8 0x31c579369a8408ef1f69ae43f976284711433509338aa58eb324a41903163a49fe6a25e8ba0536bf0e20826516671179328b30ee9738d7d520ad3f926710551fa266ad7)
(br 72
(u 7 10 0x32cd71ae31d7e05d38b5d524dd7c0e22aeaf46aed7226c5d9dd960eebb31d7f43032b5eb2112d7176b9a7853aec35b1c6597ef789cd41b59635d460f48d1b55e0ee3d074169943b8f68d03be5d43579b576c5)
(br 92
(u 6 8 0x1162b502d3040a34c55d87729e9da05a6790710e33531576146ff4ec3b95f4f699b422ce223421b4d02b5)
(u 7 11 0x224c28d0c730ab431d8657a84369522a4f217e658c543bfc1b4b2af35cc218e57984579e48995d02797e15fe6baa4e215e698d3639842bd32569e44d566b50af898cb132af21c9b7f862a0586205aea92082050ebb31c5f8d343936ff14231cc2c317e1c4c55495a1166150abcab59))))
(br 150
(br 102
(u 4 6 0x43cd31433f936bf152d70898f9762a562b3)
(u 7 10 0x62d6450cc55d8bb81bd4599ae16641b687bcd4d3acad43dce21ae713c8c52081b5a63fd9659906da1eeff1eed7081c7d66629543dcc2588f762906b2a901c5965f90762aee1e23ebf81841d867fb149784492e83a9e7af5698d71135b0549dd965f9af3f13b6181c4eaa96bc1dee91))
(u 7 10 0x97959619ff0f1862b2c3658976bbdc2bc41deeb99d8f77f9ae40c658d35cbded2b516d94869d5d3f8f9290afab8bb9fc7e1e27e59c7e364fdee1a71f2862e5a6bb1668da1eb127ef7ae90f0af15f3534e1ebb1ae5fbded2cd)))
(br 72
(br 138
(u 6 9 0x18a30cbf17ec750e4414f6b97f4b8583bb2c38912d718ebf9a8d70eebb62dc42249b458cd18a5caecee1ae7110b5fa858f81)
(u 7 10 0x3160eb0b0c658d781abab510b5f8d72164dafe0687b342d45fa0ec31866593320ea77ab4c565961873b44d8b0f13542dae2557ef7c08d350ca19434bda487d6c628d34a8bb3b98f07b886bcfca4a87071076199613d83a9dead30256db3b6598b0f1424a8723f8954d483c2dae1c49da269565bdec32d))
(br 88
(u 6 10 0x6b8b0a961ea927e4cd751a75d81a1ecd0f21e4336ba3592ea9b084594ea92d43a912cdc0cb4a69435b6ca43cb52972518e899aefbac83c883591a6a5336e208215d97ced4a66cb463bec69c3f0315)
(u 7 9 0x2965f3b1966bbdc698a5b4ad41aef743cf234c44d3b6596d6bbdc61a270f54cb45787769857db4c095406f0e2fedaa563889ab2410619843dd875dc0954f55480febf30a24638314b57e931721fd0b5fbdd9aa1)))))

set_option maxHeartbeats 0 in
private theorem b101 : ClosedState 218 (0x4002000400000000000000000000000000, 0x2000000000000000001101151fff111000000000000000000000000) :=
(br 92
(br 152
(br 138
(br 105
(u 6 9 0x8d0f765d04838a1a8307978512b4db6912b7b92f8ba8c1577d8398756dff3303babc83a2ebdc084a5433f2872fb9845bdc45a9e770f)
(u 7 9 0x43c858cf32ca3690c3b3df687a849a93635ccf54d0425e8d5057e23446d5c83a4cadb2df614457d042a8879f8874595e8d87aecb491a3155f2fe822ec6593b10e38d0d768d0cb57848a3576c51762827165aa61ef7))
(br 102
(u 6 9 0x13367e044cd9ea11574cd9e5a4a1505564cd4b142a0a6d7e1765fa444d9965fcce0a28333266958818bdf4a0a4b5969bdc504a1c0ad29a8379f6cf54967135204a943cfd1727a49517949dda70f)
(br 84
(u 7 10 0xcf0c50cf4aa5eacca6ba28ea21dc892660da28a36535d545770f0ba94461bc8a1628524aa51448512346199ea1065df4a22ea5d215425e52546b4c658beb2ca20945d4690750c3ea22f77d56433d433704a5189d9dc8532cdad315a2b32983846a82cb3bc3ebaf7)
(u 6 9 0x97a34b481dd431d27b1787b4c34c34d4699cae0a21ed30d32fa8d42f7077468b5afc1dcbf2f9130f698bf2bc82aec3b8ad9dc81254be44b4dee91))))
(br 138
(u 7 11 0x468bb62c3c1ee69b0eb2898fb9d8773ed231a70fc0a8443c91e0542b1075a18b496af729f17a5841d52d37d866d1d17206d791834c5dabee6ab8ace16774f87d445269e20e87ced1353c6fb594fa3889d1d1729f0f35e4741)
(br 135
(u 7 9 0x89458cf3bb4c545766288969a443de769a8a8a2da6b5122126a1247414a82d2619b9419fc95173bb34226725eca7db6ba20f81508a7da451d8544947a7ce49d97b56a0f5da08508b52850f5952c1e4c24eca6c394f55bdea2a9)
(br 123
(br 90
(u 6 7 0x303690a9ae88b2a6d2a10a9309690a930a4ed615369a3d045c542488a7a77473893e19e6923e65aac65b5d5351)
(u 7 10 0x79504b1284106d35351267c69e354d5a52e910378cf49dad47a0828c3b9b6d6a3d06ba29f6b51ca79433709fcad1f8ea760a547aae9ed3a8aa42866e8297e33cab415520a1b5891accdc5892305859171846f16992d6467a4da6cd))
(u 6 8 0x2bc1a6bf9fa44a088728ea2a919e3c9425590b26d7e1226122da6cd0bb24f021a6cf50830a4e82b5)))))
(br 105
(u 6 10 0x5a94f5917f2314e185534f59633c6394f0f7d842cb463c545cc7e0da59aead57ea51598acc462865c3eba43c4994b5d5a84b8b5678bb5912e93296731d1162bc8ba7d96cd)
(br 123
(u 7 10 0xbb0fe4db34558cf4d94724c5aa96a22ad0514ab585b5c5aa1e2a27f0ee9b13226d6aa9a3854aacba21e2fc549b9ec85aa30749823d52b552b2c578c7a88a5a5b770833f8b531a9425b7749dac5a8ee0c37763d661633d36bf)
(u 7 11 0x4c513196152b56bb34919137d84b48c9f916fb5a889d1d23a08cd15262a16d709dd665f1396b1c25ab55f82965e83afd5e20f412d7058e899cb5ea2164d942f528292acc2a58ecb6684889b42d9b0518ebf0cb9693626ea585ad5af030cb5785299ab3173584ee83b2c599975154848d5e52b1d8b0f))))

set_option maxHeartbeats 0 in
private theorem b102 : ClosedState 218 (0x1000006000400000000000000000000000000, 0x2000000000000000000005151fff000000000000000000000000000) :=
(br 105
(br 92
(br 83
(u 3 3 0x10f41c87a0ea9)
(br 103
(u 6 11 0xf70f0c3051363c95f07232878a2ab49b8284b1ec668e627a2711e868fa6c2ce3b91e8626e3e47aee0e9506d334c223c97618cd15a579b5330308f8392b41d424143353d50cb21e51e50c1d368b)
(u 6 9 0x99c1cad907999330c14ad04de4cc7c81a1e2a45f8d6478978fa5465a2dfe132af15f4315e4bc7c30c991852a549474fcff45a3e0ebb)))
(br 84
(u 6 8 0x1331334957a60c7c31cff15e2bd9707998ff1867327e3e9d0ff1164cc1d1e23eff41d3627c9292741d32af65aec4ae4e8f8919834747e1e08d5dc8c35b2e0ea7)
(u 6 11 0x1655eb3c206cf879fe9d23e23f0f23f03117076780954ea1c9f5dbfc8fa0a15d45a960ecf4d85d9f5330bb4aa657e49d1f0acb3d164cc1c265769cc3d4ec1)))
(br 96
(br 140
(u 6 10 0x11f05dc3d4f6b30d1712b81ccc1334117ebba39036785fc0e677d04ba06c36793612ebb59841a6f036b861bfc7fa26c707b22d9e25d770f53af40a78fc6dfe19ec34cc5897717818c328e8fa9e1f2d)
(br 83
(u 6 8 0x9aa4e6904ec1666a90bf8f88fcb4a112d4dafdfe1ac5cc7d5123ea982c6c5449d0c65ccf66a4e4b99388faed530f)
(br 103
(u 6 11 0x1490a1879e483852b461e1a2284b13cd654910fa890f9eae4e34321e27a792e4c64f55927ab938cd43c9ae25d7228c7b22d432720a9b)
(u 7 9 0x4143f881cf536bf20e6392d152a16b83fcb3392657e14282b5c9cafe3e9d14309981a6d7eb113e5c89f5989f172af1366f82857ae5560e2b90feb31037fa6d2e21f3d1721a30f40e8671087d0d2a7f1517f89f6689d2148e84d9e9e43892a4e66e7d81a6d7ebb))))
(br 102
(br 84
(u 5 7 0x13347c2862e0df07618c38f832d8f0518e6b89765c1e669d06543c4caad96b1)
(u 7 9 0xe24d9171666f12a4fa648b46aec879051be6621f3d1bc939864a2bd32099abaa191c1c95a0e4a6870545b3c4b505348a12ac45a5c564d2948d732ca14c9fe86247072525c933054d84cc142ce8e2cd2632cd791aac22789679139481560a8b5ca864eb1))
(br 99
(br 84
(u 6 9 0x2f4cb27e529051968d598b316637c14ab14a4d60e32d668da8aec7f9273fd3f13a544552754e978282a33546cb45652fa8c160f3323a50a0a20ea150c27ccb83d465b29)
(br 88
(u 6 9 0x13a6913781a0a594cb839e49ba265660e2742960683a1e7938d0c505562ae1e82947a48ab41653272660ab4733c82ccc67af48bcb4f20cba3c5c5959e2ca5d32e8f2514782ccd3b19)
(u 6 8 0x4ba745697a4ac4ba4e63697651334971b394eb3c14ebf5294214396ca5221354f956bb3c859156678ac9c4b4a3576790cba1a4e33d3549e264dd2d83ca53ad1)))
(br 129
(br 84
(u 6 7 0x13347d8641c91a0f3365a7425d7a2f52d20c91aad96b10879e48d7f92311746acd5e51c2be468d2ae0ebb)
(br 93
(u 7 10 0x9d4da5c8c9224653abf07da48e21c68632e4e2f52d1fead8c859afc974d9e49c86f3fd322fd361a44693679a889741c43b3e8620e8f0994e61e9720acf93b44568ab2fc5d17f1d428970978ce345fc7426d7f5d3685f98c22d5a8e85d9e9c48297e9b3c81d4f242df4514f20ed7342cf51ab9)
(u 5 8 0xcf0cb4949914259a2d9eb923220c22d06a135d9e12e9b5f88ca0c50e5a9e9e596b1)))
(br 84
(u 6 8 0xb31135987383a3c2e51e2359624a7919692a3566af11b16698abc65cb51aa70c34955e53c7c2cc3cb2d5e0a53cb2d3e4c4b341d1e17d59a354f51)
(br 92
(u 5 8 0x13d4f93d459c40ea790ea09b410e6a285be8a09e4458d159a167a8d)
(u 7 11 0x1160e343ac9e41e4e25a64e9905f9c53a33c4caccf319023c514e96271055ab7414ea342754338951254ff593c9351fc2f53d3ca36720734edf44b9e4a386f0ace228e7913b7d46d0c3caca2167a0c7452ad3b3511628a794ec9d32d1))))))))

set_option maxHeartbeats 0 in
private theorem b103 : ClosedState 218 (0x206000400000000000000000000000000, 0x2000000000000000001005151fff000000000000000000000000000) :=
(br 140
(br 96
(br 95
(u 6 9 0x4748fcb48ea5a1758ea9b393ed3c6788ece63f4126a3fe5b1725a13a61b682fadabea748fa2f1dab8276eaa8c768333)
(u 6 9 0x63a8ecf25a31e6e830bb7fa6c42d8e2b6ff12b0f5dacc16ca343d2e20aacaecc34f8bb578b917a1e52aa167c7c5494a149679e6962f60a17541ccd6233c9bc7c5654b41ccd46d7))
(br 84
(u 7 10 0x85a3f7110585a3e12f6199a84408b31124baf563450a35c50213b592b74b5085990f52b2c6492ed758cb432e2e61841996c722e35d874d44887c2cb10ff92a2e61d6c42d874d4b8d72b2870c2a31921ea3a4eac54a30c879ff2525a9494658c5d6751)
(u 6 9 0x53415e818eae462a845086452abb31d62314cf31c2ccaf31e92b13ccb42bcc7ad84ab0c614959e2fc30d024aabcc79c94141431dc4bda895904ba54c23cd145ed45629d)))
(br 148
(br 104
(u 6 9 0x33c26f3b969375152d489455452d4eafc0bf278f70b9684b54abf2ad220a08e6a2bf2ee4deb683cb53ac704bcb523325ae20b514b48f2a220e9196cbd8ea9)
(br 88
(u 6 9 0x48cc7568954e9534520e324b24146bb26921aec954b34cc8ca4888ba09432a5499984899a4521693a542ecc73c8ad1752266d2425e4664aa62f2d)
(u 6 9 0x13d125698bb24d5ead1233911d57aa4a089f1235d926bf1324fb3d2226acf50b345186da694d9c8a8ab5522a2a09e4a8942a91ae828c7978bb31d7e919689aa8ca9504910bf49a859ac9)))
(br 156
(br 96
(u 7 10 0x10f13753e1662c6c99c8c05fd65a2c58d8bf87868c9d0f85868a44175423471abda8c34eb29e97f0f8fcb44b6a2858679675142d33a18d70c5a8a6635e16bfa7887acc68afc82b5e7a21f9105fc2d5b87a852d0894dd063f1d)
(u 7 9 0xc5489b42458b4d2bb252a235d8a30c87c96164bc40943598fcb42fd3d5d85fa3443e16c74e952504c721ea0850c3d4163a74a98e862b5c6791f23e974dd7ebb18a5dd5b8e8c5878a52b2b35a487d6d4d85b1e5ad1))
(u 7 12 0x1250a8afd831d0976782f9e4915f951156911665595149562796389704d858692658abf60824a4a4152fa8b1c58b5d532d03cac65a4e905274166a1da49d2453249c9ed0cf32d5d84dc7c2ed371d0bf4dcb58247ccd22e9990750cb35d8890b15fe0c55cbc9a9a656d37598fcb59341))))

set_option maxHeartbeats 0 in
private theorem b104 : ClosedState 218 (0x6000400000000000000000000000000, 0x2000000000000000001005351fff000000000000000000000000000) :=
(br 135
(br 140
(br 139
(u 6 8 0xa8ac42674b2b72fa8aa42149d5095b548851e4a958cb44c4b11625369751548c1aeab196aec56d6628caa94ab15382954f0b61896e049714f8ed2d7e2cc51a9c4aafd76c1)
(br 154
(u 6 12 0x9528f4b98aa4408428cf4eb1d433910231d432d0955663e8994f30d661667d09d4fa657e42cb3a27474cc5e8a7913936153a10993450a6c7eb289cb451d1f0d733b38c589ce54ec1)
(u 6 10 0x20cbb1525da72c353b04a6879968cf0bda8ac53a087ada24a50b1a3a161772529ea2b35482966658afcb30da54841a7c9d40b145e95244ca54a88eccd5151454cb442e9b3940a9d82c7)))
(br 152
(br 96
(u 7 10 0x4741430b3154f3d15242d8e628c7106cf1f6bb688fb1398598ad15f97f0b1638c52f8c741d6c4ee169559cfc53a16324a9638518959ea9d76314a3c2c85b257f1714264814a64c9a29471665fc2c5fd064a859d9cbcc1d4f3db48548a9bfa0d37142146a144834a8c8ea1d5264a9ea335)
(br 104
(u 7 9 0x8b8628f6bb2d1929ca446288d2c9514b53944a74474aea9c9d998836291d13b5d4b616a92ba42cc52d264c5d5d968c90a764cb4b38b2b26bb394888d11b695449eab32d1223148db482593d37da65a9925a46ce53a2a29d574a8c748293faccb552bb)
(u 6 9 0x216cd0accb576a90544daa711abb3355335096a5522548bb66c5c939524d4b35d9373ecb319a45d22bf858574db454b42a26daeaa54ec7)))
(br 156
(br 104
(br 99
(u 6 8 0x11aa91525b4a3cf51a9d1829a89b9e44ea86162443ca758a13aa154c7444ea62b30b4f6d226f0b9f88598b3f1715661662d4eb72d)
(u 7 9 0x42c85e153f135a08a528ca750b3c314f2bf14e29d9e31442cc7534d57f2d11a5e952234469e53a0da4893a79055449513152226a633153b418e87d9593ca7429d826788729eb7530ee4392f3f2b289cd65abb))
(u 7 10 0x5dcfc42d3566acc2ce4a2cd7656d4d25aa953b1c53a3a49c67a1629489dad8a284892a54f1d18a42d71254a953cb58e46c628c5598c554cb42cd86a091f42e9f1d9f850c2d4344c5ad422ee831f02cf2283254aca9e3e89cb66ac1))
(u 7 11 0x314b196da45a55996a24224a8c953a18a38a749ea555909db4ab2892b204f2327aa392c6fb4a665abb04d5125cd463a1353f98a89132226bb44da55996b0453c2269ea9d2225cf2d1182589435db1c49cc51a29a935515dace5ac9))))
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
(br 105
(u 7 11 0x216c72747d9fea90ff13f94c1d521422454f0b63b248389ca32a76793e3fd5231485ce47f9f71963b048392f12d53c2c53c14284449325496b33d2f63a9e17316090721683aa42b45492f60a9e16c7648c7029d9ec182cae3327)
(u 6 9 0x113028566c785889c1583390a167885bed056b88bac48bc2c2b457b5c92ace16c72ed93311175d99e45ca9525622cc45e16d722685b1d9329))))

set_option maxHeartbeats 0 in
private theorem b105 : ClosedState 218 (0x2000500000000000000000000000000, 0x2000000000000000000005155fff000000000000000000000000000) :=
(br 123
(br 152
(u 7 10 0x49d771f0c35197615a25d7ea30c99fa92bb48cb45452724ea88c291215463fc4ca6c852a2915dc84918a29728da695111f46d167ac1092d9ea230e42189b2c85512a36d46836b0c1b4c23ac855a26c47ca220c1a4da6f1425dac8c564b0e5aa9)
(br 144
(u 7 11 0x1591fe36cfc618ac972b56ba5ca4972197273fd52cf196136d7a193b858a6cfccb054973654bb3e4f2b0ffaf8c31ee7e2ec4d95235cde2a592545ff5b1925c8c354d352e13232d645f9868d53430cd7acaf5831f085856b245d54d658642dae32c32d1f5caee4f07)
(br 148
(u 6 9 0x9ea45771f04ae7ab5b48c12a6ba48d0724f1fa2ae483860c9e3e47c2a60e8f9beb21530764b0c5748fcf5822072350d0b41c81aa2aec94576a293c7d6ad7)
(u 7 9 0x2168fad42e6ba4ed5d2061d6baa8b5d6b25062d664a5663e48c928c58fa8cac9925656d3491f44ad5af2d060a4e62b5e3614d54d44619af2d9285dc9c1735d9d8a92e64f6b0c396a0e9f8618896baf41570a1725daecf583590a9a6bfe3f41))))
(br 129
(br 140
(u 7 10 0xa2ab4f236bfc2b54d3cb1c23b517f8ff1ff5106d2563a1e55a12aff46d159ea92ca5ea9a49c588a325d9ed719e58d1b9ebfed22464bac44dd3d47dfebb15a4584bb5e36cfa2ad4638ff5f88fa4cc56b8a31866ba859ec1)
(br 143
(u 7 10 0x14919e2463a61cb493859d441e56667c9dff211433c8939e6b25c90b49e5219f1d28626e16d7a48d749e42b508ed45217f929524535867f92528b498ed442369a56c8461cb59ea90aecdeb227b5d5c8b9185a88eb599083bb3cbf08592359968a1d64938eb5e52c1)
(u 6 8 0x25b1d1272a59e2b27fb3e3b4118e4759e305af290d7858a931d623fcafaab2767c846387f8da48aee421af4910baeca467c856a047aeea2ff10e61922c709765846b0cb923a8759b3d5325)))
(br 135
(br 93
(u 7 11 0x4b42e95daca8f072ca9e9fea3c4c2e4a98e913a3951185a9c9c96abaa9acc7c152a88c396d753f838acb0c3789fc2eb31d49e3e1676d31496c9e27290a8af5fe4752783864ab2c314746ae63f212a227b1f6088d2a44763ec1087899872d9f92d2a3071865cc7e4331)
(u 6 9 0x10b32cac9525c87faa4b99091d24f1394b3c5c90a4b853a2d1f147136783789714e5d1568da166facc7d86c115d486ca65a5a49cc3838b133c9496267c9c96b1626c7))
(br 99
(u 7 10 0x9156496a6431522a924a958cf89ca41aeb5306ae2d4c128a35d83679dc642a262a465a16285b5d6a0fb7f8cf89a44a8a52c354d240cf95bfc5959ec3549251fe46846bfcc354c1ea227f071315660ec326297a0ed78582c4fb4d0f26b9fead8c80fb4db2a4c53ae65754db2a8492a573b1477fb2e4f21)
(u 7 10 0x54b3c9ec4c49e5b2b25a565552b33daec7c1d454ab3518fc845b493cf65a1af57958d7899550b9aaa352d08daecf63f290619fe0da556bdb6a227b1fa284f676b92da1af3dacd441b4bd5381ba7d7745b3945958a2af64319)))))

set_option maxHeartbeats 0 in
private theorem b106 : ClosedState 218 (0x1000002000400000000000000000000000000, 0x2000000000000000000005155fff100000000000000000000000000) :=
(br 131
(br 92
(br 105
(u 6 8 0x1452935d0755687592915989290afa1a3e75a4aa46782c8faa7499968b165262614552624aaf22a9b678af25d62bd)
(u 7 11 0x26230b3fa48a95694d5751a2d446a7c8c91a8b3eaeca195215d5dd852593c3c15ecb588af17a26e6650cb335ca1a855e8b6789f1362bd1a8b5db3422c9ba1a1629ab523a5edaca1d764e095abcbba2d0c23a8b5d96b0b032a863aa9a481f69b27928ad47499d3662f7))
(br 140
(u 5 8 0x2f42a55abb04aa74bd658b11314d986565452a33157aa55ad3133938ad6192f7f9aec7)
(br 84
(br 86
(br 152
(u 6 8 0xd331cbb1a626c6388d5dabef2a70d35d8af65ccc3092d336a25343fb353b251a6ac9fe1d493a759233cc734c276aa9fbdcdec3)
(u 6 9 0x5784e905875914157987450a7b5a821bd871d18649c65d6666cd12230eb2184939fe616b29d66c948e945216699ef1d334ea30c5acde49c74cd9495913fc2c745af12bcd162b49))
(u 5 7 0x4e962cd25424acd6791542d8ea108e91d58d242ed3b314a857b1c4c55e60d86f71254eb3542cb))
(br 100
(u 5 8 0x13128498a4e4954985829d1e4eabda6ad0cd56942b31277b8495496bc2d8e3fc61ab5a695)
(u 7 10 0x49ca8bfe4a3fd239887fc945ac7fcce62adb4866ab4334d37fc9434d3a66cc6f2990cd126adaaca42bdee2b449c2d8e0bb36a544ab2c8e891116797fab5a64944da844cab59b490cd4765249eb20b14aa6662c1)))))
(br 107
(br 140
(u 6 8 0x12528a5e8b1a6ad44e8aa9c4655eb043c87d38847a74bd2a8b54952f858b13043fd795a986a0a862ac7)
(br 146
(u 6 9 0x3344c58e1424ed559b0b16a24e4c68f0b6389cdf49fa6293272a4d1c4dbfdee4e426c4bb1e8e99166c966ac47b858b344bbde4e0af58b3616b9)
(u 6 11 0x24e85ae419ac1508715cd5450c9b7b99b490f755cc1063aec9d0b5c818e164d89b42c7238a847ba16304cd38ae6aa0f757ae458a6c2bab163c2e932b18e4b463608c704ea6d424ab058731)))
(br 101
(br 140
(u 6 9 0xb926ea2891a745cb3e4e2c4cf29ab528eaf26ebb7fc0c262a6abe3e15a4eabe4e23f271418ad1dfed30b1938a0c55fec7)
(br 146
(u 6 9 0x17703262d31fe6684cb4c9d33662b113a26e62184b15749d348276b266cac1c8f74ea6d423344c55e66984534d20837d0d34d9899a9d56aa41767b1797ba5ccf30962b9)
(u 6 9 0x4a4b10cda4a841a6c928a66aa6aa22aa92c692ad14e5ad326492b0bb5ad4e6186999a372ee66ad54cc494962277438a8a2a5c99d34cfaa8b5b085fcce62b9)))
(u 6 8 0xd312664a628fabc9ba62455371831f9dae4c318e34d9e26f0334e3e141b3cec505a65058f5b8a8609734d2b576ff))))

set_option maxHeartbeats 0 in
private theorem b107 : ClosedState 218 (0x2000400000000000000000000000000, 0x2000000000000000001005155fff100000000000000000000000000) :=
(br 140
(br 129
(br 107
(u 6 10 0x2c4faa2858acd23a8a74a0987151252823697b515153a12b458b93ed3e2aaf10219e815c89e8d229ea3d24fa5cc55421f5690833ec543a9419dd1562b513a8e8da474b96650220d370c3a8db57ac1)
(br 95
(u 6 8 0xc32a31d12e274b5b3aaf4518261cdc51458943514e91f48e2a22a8122aa12d24f672b15a8992d582ff)
(u 7 11 0x12767892abcffa8aa47fc5499b0413b774b8a0d168e133a8a8a1b466a92d64e2bd8e28a97187571734716a22cc32bd5327678bb0a1a8a8a9d19e23f41a2861c9d37a8aa515102588a3b3d1550ad5fecb)))
(br 138
(br 149
(u 6 7 0x162bd19ea909d2cd025497ac10c329a98c4e5e44e4e29eb125289b045e65ea38a74a48fa7a85aec7)
(u 7 11 0x2c4b918a58aec30cff7db049785ea84fa6185394f8997e65cbc2a597272faac8ad64c1d5e2da1433dc0cbd270cbc09769383ef2e4d14e632ee7655c629974b89cc5fec70ff588b11622c572d35e850c8c0fab116aa16bd1d0713d27afb91bfd8f49))
(u 6 9 0x29d5e58b2c3fd96bd23e47d963058b2b19ea4945958ff071a2b5c5ca7219efb12abf11f5eb5e8b2b609131febf3ec2d49d598812f582d7145ab8a0ce4c1b2cac58858b5d6a54d258f1b)))
(br 100
(br 152
(u 6 9 0x30c7fbec5d896c1da6c510f1ae878458ab367eb319a14f1f15307698a97bcac42cb31514e8af106c3548a942d9aad8390b49dae1520fecd27e9d50c55f6c7)
(u 7 10 0x34d5ec59faa48799ab30c58f8c542c316ba6196b1f19b256bc0c2cc50ab60e7d82c55a455430b27b276bb1c9398a161b4c9d158590319a2d52d27606d79287facc1531b2931550b1df621e66a92b34ac85b1e2739))
(br 96
(br 152
(u 7 10 0xf720e7d98b150d793831d42fb8aaf44b552264c38982bd8ec517661ae48789930e2ab3838112bd61c55ae0bf598592f463aa5425cc55f73f18a2e48fb4e4e11f99c1c53b5dee35c24e45b88fb2b2d75e952a114e40952c5026a7d021f6cd54ae62b2b)
(u 7 10 0x23727b591baecf44dc9529eb25cb1427b1b4565628446daec563bec4ad7242c87c9e7a22b2b048aaea14b4af9eb1d8b130956b87d91b23f036ba567a41c7daa48a8a2a54a935def2b15d8fc0d722fc83aa46b95e35df6565472f28dd7626c72725654724eba474a916daba775d8acac4c95d8fc0d8b29))
(br 92
(br 152
(u 7 11 0x2f441e7e95a1ea91ef391521533f5d88d1f695ab425df61f419aa46183af5a7151125886154540b3e2a19f072ccf7a4867a1e30a35134839f62abd2a67e0b4af4a91cd1c5e952931ae8115e22dae35d9f273de56cd)
(u 6 8 0x915d9812d74169c1c9facc1af4325450596a97bcac334c58f847d2548abc85b3438a4e85ad5af03))
(u 7 9 0x2cc2663f030fb939a60db1562b1c62aa495a0624f131af07639031aec7438b34ad0312789b1e8e4ac6bc0c2ce2635c7ba2b4983b1f1e9322625681b2cc55783ee924558a93b1c5464b036b8a4b2c496ba1669ba4b5d9b23)))))

set_option maxHeartbeats 0 in
private theorem b108 : ClosedState 218 (0x102000050000000200000000000000000, 0x2000000000000000000000001fff400000000000000000000000000) :=
(br 87
(br 68
(u 6 9 0xbd22ac711b5ecfca0a2a5063685c0c7e931858bda0c5c5cbe46095f3ed417ec3457d4b8b90b1fa4dcbe662c327057b29f33f1367ecbdf721)
(u 7 13 0x11510d2d9464a4b91530d2184863686994b91c894a36a127e9b2bb3c86902638456827cc9d17478c722e90ca43055252c34ca7f042995722e48d3ea4c2141aa1a14a391ed159ed7c86a7afb1664d91f2d2c8469ecc13e8cf5343dc44528f6fd0e608f1b3eb04ca23c54aacc715d54c34e275))
(br 77
(u 7 11 0x20499a7446cd63a912571124cc15d7a890ae6b9fa3e4f0ba5b89d608b50654eb044e1829d4b88115d666f16a294970f9998ae895ea3c5e8bd9f857599fc4bd1f9f86502ed4d7a8123e4e17a410fd28ee62d95c5ed2636cf)
(br 89
(u 7 12 0x6d5247ba1a692f493156af81e52b41a490945cda25f732b8529647d284a61a4bd12a9320cf4868a15c8a563852a4c379d5564fcf77f9dc31d3f8a8a0a972f7e8818191f1ae3652d1b31c2ea04ab93bd41274a94a6f8b84ad0c4aca440bd68289)
(br 85
(u 6 10 0x1153e44a84acbc328fd3bcfc9e5052f7f838a54de4f4f51ef8f16e389dd1e7512a5096e175529d27e1c4de28c4a9c4be93)
(br 91
(u 6 9 0x7ca34b91f267a542b87d9ac83349f28908aa426b1fdf21ea4fcea7d0ae32a558217a53cb63b9f41a4ca3ba559ea918220696a3e5722b337c84cc866f12a8a9a5129d)
(u 6 10 0x27572548a52a42d90a23c815ead59e971fa478ba38899a259108ad1d3144d0d4a2857208544a956ac706796c855a863242d3112fd5c88d1ea32a846986593a543da2582a3))))))

set_option maxHeartbeats 0 in
private theorem b109 : ClosedState 218 (0x122000050000000000000000000000000, 0x2000000000000000000000001fff400000000200000000000000000) :=
(br 99
(u 5 6 0x8f1124eabc3289d57a0c4a93aab1257e88f2be4ea3)
(br 87
(u 7 10 0x7cc9c869f32f25e29e93938a31f29d27d9c90961515f24be1a77093d162a27444d0590d843d8cf4dc6d7a0cfa0a5f455488f24cd312f49bf4449523b87b40a6e1b3f08921a770fe1fe92815191b5bd0b1fd361459fc54a2c84a2c9d2717)
(u 7 10 0x2a4f99fa6c49937271732746b558b7af45e9ad3605aa66bda88bd7ea6ce71b0c1548934e860aa4b12d536d308d5062a256421418a8894092b498b9674fd1112a54a4c978fd1b8c2778693b13f99c548a93f9ec9df2a3)))

set_option maxHeartbeats 0 in
private theorem b110 : ClosedState 218 (0x102000050000000000000000000000000, 0x2000000000000000000000021fff400000000200000000000000000) :=
(br 139
(br 77
(br 87
(u 6 10 0x156868b31277cd1c228a73127a81a2d7c2890d598932c5822f48144d544e90d5989eaf48144d0486a3723)
(u 7 9 0xbd449825d54915ccf1b0de5f89fafce60fca7945af9bcce2dcb52c49f0304f23c2786315e7ebf3096aa30778f8ded30f93096a305a654d45141ada1729175ad859974f9c5cde06938bd224a522a5eb06667f))
(br 85
(u 6 7 0xde950e25ba3c50821aa51eb110b34d2a479ac47caf54837a55a69d0615194f2fd8e1528f1f55e05f3d115b99942f9dda693)
(u 7 10 0x28aaf2d29ea4ec705f95ec749824d8f6d3facc3f4a93087ea256aa318e0ff03598f916e8d11ab551863acc3096aa3a59ac578a588131e067f5990334c1be5e5fb1c328e23e84b16d12af49c2c59823cea4488d359847a88544ad5471b)))
(br 129
(br 77
(u 7 11 0x4b48f8fd578fe15e8915e7b0f2434fe57accdf411235784557a89294c1308af17444adc454e6c137ccc46e6229a491765208a958689d21b7526f219690d46e2b092165884aa369495c5b4fe815983faccb12bcf61945ea754b25027a1e3e1d4893788946cb3578651cc29559388bd3dc34feb5)
(br 81
(u 5 10 0x54d2d1b2361ae660b945676a09a47b2364a6107f16e76358a0bf5278d88dc9cf6b5)
(u 7 10 0x1bcc14e91aa924aa5106b710b3993320f252d45063f1b14a5093b0b4188da84a0a121fe4a9d3dabc8d9025287ac2448cff255087d10792a826f0893dad52ab30c73890a33867c8c6ba589fa6f251ac6797e1d96e761a73f4dc91d2c92a6f3b3d82ccdf410af308af37ccc96c242fd4a59c961693)))
(br 99
(br 133
(u 5 8 0x2c65e5fa5c1fd2a14196974854bacc4bd2a1ad2f4baac37927579094dd7e16592c865e93)
(u 7 11 0x48c37d0459ad497c945455f549fa57c7fa59ac9ba4620e7fa19157e89324e71059c9e4a5a9fc4365efda59ec8a8578de939386114d49612445258a99c15d434397496925848939383096b3f8a9c5521272f7eaac559462fcf541858d56f627f4793893d1d2f16b4b25f370d644d05fb1b))
(br 89
(br 90
(u 6 9 0x1498fa6c7f1072252af71fa2164211f8d95c81a4826c9b110ff46902f50f6859fa8c9fa3e26cea3f88144a5c2249fa35464b91b43536af)
(u 7 9 0x21a7eabc25c7f7cc9c25e1a3f6931b0923de8a3f84dc35fa7d047d371b8694b2cb2715f1b9083f4d6971fc1fd5e0f67f1ad46619fc94554556f64748c4a89eae50b65908bdaa4b73f61a52c978a30da967b0a32ba6cab12e518cf57c6e7f09))
(br 124
(u 6 11 0xa2c9c4be2a7b8456f6ab96c24857d9cb7451fe4e28b273ed0428a8316d0b5793b1ad4615e831528f5589fc553624ef5047c9e23453e94509b27dec93a4249e2b671564dd4cdf33)
(br 94
(br 77
(u 7 10 0x11b25f210f697c344b6362370dbd98c486c2869dc3784f23e634b87ec7da609e31a5c1d86f279fe4e12e632664f8dd4c5087bb8aca7e8fe2bc7f99933484fd1fcbd9418d8dc1255e3f986120898dccc92c847f3e87b12e631a623d2e6b10a891fd6b3f)
(u 7 9 0x42cc635a5c8d96e096d316acf4b825ced0b12e4493b1b57a0c284b54b823cea972755e7b2422170d3190d3b8a091a6b2123e9ee7e931a624d5e4cc5ad252113b7b279332670d0d349e4a99c84ee14a4b93c2a52e53c7ec7da64cdee77a984513a499845552599925909f41a66b47ad67eab))
(br 134
(br 59
(u 6 8 0x1ee3f4fb4128e3f49b97c2469857cbe964bd1f9fc9420c5b9d8d3358a50a6ada5d568594f47d3733)
(u 7 9 0xa312e519371f27e931fa4d83bb38c632a451d5059fabc2dcde1564126cfa47d115aa544a91e1c48f1f424d062951f4f2984a91147d3c4451e49d84ca23ca30a537a12835f867a22b12f6630978fd4c5a8af3ecfd36a9))
(u 7 9 0x1eb11145b8a831520e6794b2524a46e2a2ac6e46c999faab0fe9b22c242bd0625c6d55858b05367d2521949b20e4d936221fc25d1a6b7aad4929330e61fecb253789996592aacfa051226ca855a8294b596a2b3316a2d49596c241f4ba1365d9d85d1ce9a14a6519e2554b61b2c955321))))))))

set_option maxHeartbeats 0 in
private theorem b111 : ClosedState 218 (0x502000040000000000000000000000000, 0x2000000000000000000000001fff410000000000000000000000000) :=
(br 104
(br 147
(br 85
(u 5 8 0x9116a0eab509338ac6d2790915ea3e51622b905add49227f752e96926f3f88ca4b09414b4e2f9)
(u 7 10 0xb326c4a48123d161262fcfd46b71662045fd2e8f4d87c889cc924448810c88124da52151896be4359367dcfd26b111d5a51217434c44c1948a2ca52d7ca9431c5ad64f2183594495151463cb45bd05f22dcba9245aaea5d277110cac19489328c92a2260a2d729f))
(br 141
(u 7 10 0x2d5129b18222d1247444a3546b709239847ef7493c92909290a254623e7fb4d2eb10913c840ad4b12465247d7212249162629e469a4aaca48c542e520bb2911f4944a9416a7918790a26b242d7216f890ae1850662db50b948912a2790a5629a4698a35ba26929f)
(u 6 9 0x4a67f231570729294c7c25c514718fa6d624a54a444ad8539dc7c34e764dc8d3ef704d96f575184fad4ab1433f936971365ba8e7e638971f45c8d294a4412761535624fd874fa25a721)))
(br 124
(br 125
(u 6 8 0x4fe471510b26e5e16f6126e6f212762dc638eeb196855cbcb0cfd4f4988b1369731d7a283614c48ea4685d3d5f27)
(u 7 9 0x4542dd3a2aebd448612ea42925722e4b748c9c7b92f8a85c945cea15391454e9125cd864e0af97a47152c22be7327a79f447dee9089d13ac11393ea448e96190ae64e3dd151570fb73898855d5618fc9e8223ef7046abe5f1514a5789f2bca51793947d153ec9e9e8b))
(br 144
(br 146
(u 6 9 0xbf28434869c49595947255438b1359164939a5421267f94c196c2839a465a765958ce447a7e21d7116e5319eaa8b79f996c215f0b34d7e18c8f4fe0eb9)
(u 7 11 0x509825909cd1c83d654256529609a4839392a9a65bae49c939284b12c97211e31af4b323a50e168b44858964b9bc89cab29490250962592e6bab525e9f93f4bcee14ac1524692c2b9047ad54a4750b5ba251624eb1638b0ae497a4e34c679269b9fa257afb))
(br 134
(u 7 10 0x91252b123e891259da5e314608ab9fb4c2c4f244a6e3ef72223489ba5f3f16b2309b7d8795aac6920a562a447d90b3e94f26d6ab19c97311e298ef4f16ebf5c88b116b584daf48ba7ad45bbeca89a6859775bd05131b)
(br 99
(u 6 10 0x4548ea46333392e42fe47498a836aac408b0c8ebaa4ac40d7497da9636c542c25ca5b49259889cc954f838b329f2310b27cab9cc1eba2f4948fb9ca849491b25afb9cac47d91b4f8635eae67f27)
(br 94
(br 164
(u 5 7 0x48c558fb7fc543e889458895abdc33c8948858bec6928289ab8589646989b5ba256b1b)
(u 7 11 0x23af706d9cc6c9285ada51210792a45721f483912224f6b517244a2e73272824748ed448dac3155a5123dd1b06799e361fef6ab9f4489128b09b5886b2844dac4b24551b44ad67208b9c81aa2c299f68220f2792a45733f))
(u 6 8 0x127a2d7448946810914092746eba8b2725ca361fc36902917bc941ed422054a4f86b55ad44882def71ba08f746d6b49)))))))

set_option maxHeartbeats 0 in
private theorem b112 : ClosedState 218 (0x112000040000000000000000000000000, 0x2000000000000000000000401fff410000000000000000000000000) :=
(br 125
(br 147
(u 7 10 0x638c7b2a1455a54a38c78b8af85a945950a304b4d95754a95d5458a1833d5254b1d17a558c15c8a0af58e24c9f88d47af4a0abec3152ca23692214932ba9895740abd6e4ec8524c3c88146abd4b4515e5585d56347639434dd4f8ea172d)
(u 7 11 0x5ba75374448b85119497857ec2bd9bd563a1964beaf55a29434dd0b96c840c18694714693b0cfe462c247dbc4dd7c10d166388b31d1e2dcfe57d3c5295686a8a2c4ab5fc612eeafabec33f9985567f2148e2f15))
(br 85
(br 153
(u 7 10 0x1118ec9c49e22f71ea0df1d7ba4e274b0cfc26d02af8ac8c8f93d04facf3788d164e1d46b2227aa3e818ad0432cafc0915a4893c55ea09fa2c9d1588b4c358bd31c49add2212a615351129a8883d0de65c49c5522dda32d)
(br 147
(u 7 9 0x9ba5a7d2462465a2235d205174f29629f4510b3db482167a9391c5c4f6d223b6121739093a2c466e24e46217394465ad12c242895968715845198e48c462a44c49d952d1651f9134dd4f46c468a2549d12a4ea043586bca837d9c9734a45eb41)
(u 6 9 0x48c27f2312e40cbd1fa086b13991a062f1516918e699945496242a9a0653eac673558bc8447c8ba791f1227d102a298e34c9b489be82f7)))
(br 105
(br 88
(u 5 7 0x1278accc3c9454551a0fe9b299151e48d554fb1709b17e7e10b2d3f92710b42cb53ed1)
(u 7 10 0x12e4cc9b10d4dd3cde5f890bd499c551ea921a2750d449174cd72af08b608268cac11150a68222b3332b15520de3ea055e0f5456c29d4342929b91a2222c7d24ed149cdd7a9f045e0693dad161229f0f545512a96592112a245ea13a9f2be8b2726e99cb616b7))
(br 95
(u 6 8 0xf72468fc0c18f5b52e2a146536966b13749c2c4fe525068a9ba6e071712d5284dadc8e86b96a9606d1)
(u 7 10 0x2739552cf52d27a96bd48e95d5467a96c0c13f552967af713d8882bcdf4111e26c614eccec3150b98a93e49c2a4b98aaf4de2a49f1964d9be661eb27688a915e22a895ed045e860a9465936bd378a5112bd45ccc136b193b465a97)))))

set_option maxHeartbeats 0 in
private theorem b113 : ClosedState 218 (0x102000040440000000000000000000000, 0x2000000000000000000000411fff410000000000000000000000000) :=
(br 68
(br 142
(u 6 9 0x9b14a4b89361086bd85a868a8da559ba89ea0693da4bdd67128511e868b4d55024347bcdc54c6f120caa52369b0caa9b09c45652a2b375137acd94ca525690b340dac54adc0cd2e4dd66aafd)
(br 160
(u 7 10 0x49d1b24e23e37470f6434c618e8d98c4d9ec4e15f1b08d4d8f68f25c8c22a9b25d1e1ed8e0fe1a1c43995c7b0e226c928d8d9bc22d5223d0d057338e71b4dadc9ea2aba8499c8e22132722a84c6dfa81)
(br 172
(u 6 7 0xfd26c389fa0ea9ba9837a6e5e5709c924259c536b124e4548ac36461370d14afd90857a6c23d3657b4c90bf6367b)
(u 6 9 0x425491279692db09249e9695265a851498a9612aaa495389969c484969329214265a2a2a4c552d388293891c8a3217e91b2dcff2942b91a0de570e28dc48e41ca2a96ac415c5b8d9fe639467365))))
(br 84
(u 6 8 0x45a8423497559071655bb3d167d12e338a55b8e2830559752e1fd4a9b20e2052e22ccb26cfe134590da65086204da529c4d61954f41d9e8f)
(u 7 11 0x1fc456b29108f1233da6c92b114213e4b4d38895f4cc57a0a44d626c4dd648ac45621fc144fea10de49f423f8399ac9f9fca291091c6e7a4fe5a26e2ab1046cf64fa44d6454fe1a71558d64b3390973f8ea0d6ab25d0224e8f11a174fa9b5884b936b10522c8817e93d1ff652a759929fd4309)))

set_option maxHeartbeats 0 in
private theorem b114 : ClosedState 218 (0x102000240400000000000000000000000, 0x2000000000000000000000411fff410040000000000000000000000) :=
(br 138
(br 92
(u 5 6 0x40c9fad26d142fd0cb8b8a0adcc4b028f9fcccaa94321)
(u 7 11 0x9f22e7d89b38899c24fab103e92672099c853faca92ff34848d337fd24498ff1784a8420c8f2188d5a4da909410499fcb4a123452cd68f99aa499a76a389f15c7f9cc12a3eca5a414d5445e72a1ac89d13f45e671b11a4fbfe9a2674940c99ac29d0e24e8b639c3499c6e8289))
(br 146
(u 7 10 0x12eb1244839214ba84284b13485a4cab1242a1ac8a3a5d231a6833909f4291a3447d1a28d589430911e4446a0fa5d23c35a44595fe1768f214b8b111a6b26e7fa4cdaa904b8be2668d22aacd613346922ab09111b3342a5d6216e914ccacc853a48c579ec428fd32a5d26b9)
(br 122
(u 5 7 0x10313784c8c2aeca576222268327149999396892384c6c4255d1a355ac8d1426cb21)
(br 170
(u 7 11 0x4b4faa9246b9073868248a67a5365a890d225c7b5c837abc24a7d12952421a6724853d09224dfb1d5c83465a3f6ca2432da6da445e9b392424e61a267399ed651229ab8cb41b4e31d54994304d1348974cc5b23a6d3f57211b45e7a6510b9e8a0dde1a2929a5a533b8cb51285)
(br 74
(u 6 10 0x2464cc918dcf42889134ae242489a0cb4284c1848fd5cc749e8a4a124996ab22373d11234cb69a2e5090d2275132d3f6824247eae63b751a2436d242496a24fe488713064365)
(u 6 10 0xa09c446c74449833d032c8512fd1522132144cb49ea1a23b693285c91b48d133da093916268c24b4a668491ba6a828996849d093f6d2650734490d14d042e67a8d10db48fe48cb6ca85))))))

set_option maxHeartbeats 0 in
private theorem b115 : ClosedState 218 (0x102000040400000000000000000000000, 0x2000000000000000000000411fff610040000000000000000000000) :=
(br 125
(br 99
(u 5 7 0x44c5425cc6224e327045a9512fd42c0ca6b2251e5589722506a9)
(br 87
(u 6 9 0x10d09b84ac433d164d83a93b3342d0623c4367e9b49aa42367e13f8a94e9e45c24dfb3f328935fae41dc8b8d88ad851b9f8fd8b82dd5d3312fa0bf61a4545a52d32d94194610a6d2a4829acd564289)
(br 75
(u 7 11 0x25e77090aa59e8b1514d92128f7b54845cdc448a567cbdfb1b28e5f85faa49b52c953f65e7fccc08ba4c56de5265f270ab46889133a3c253614b2d11a88acaa0c54369114c66725548a928e6b33c93225fb3f)
(u 7 9 0x2746b5596f2de6b4d8549faab017ccc6b0cacf54a6ce71b067aa53623cff14a2426554b3d6e0864d9566f1438aa3e4e1bc8f02737a6c49aac2251e14a44c75feb79981425f49b2c33d529b0ea49aae7e8b))))
(br 95
(br 84
(u 5 7 0x35a448d23c44838986661864a2831549612831174246f478afaf715494ba14a30c95171bce29b)
(br 132
(u 6 7 0x12516e951664fa14216164552546ae44f90d4d865b287e9bc614a84dd7d518aa24858937e8734d8fea1)
(u 7 10 0x122692e447d69818b73f636890b2349425c88311a9b44840d6eb91415248ad65368930ccc14e82564a1348fd23485849cfd1a5316e7e9857325292236539c83fce54210b57a4d722bc4dc6c348fdac915a098513170892e6062a28d3f49b7b87ea24468952951349156b9026eaa85254a544ce636d1)))
(br 85
(br 160
(u 6 8 0x68ac4454a69113aa116e7e891a48b19c9a44684922c9d50c2408b8accc8da456e24a8aa448accd1ab909fa44c7a79151d4929952ea9)
(br 150
(u 5 7 0x29a6912534523390429f56250c241947527e358383a9f42c64a654b838ccc38c954aa9)
(u 7 10 0x8b0ce45bf44b8a945c9c8ea9e99814aa988cfd0d92bdc1a6921acb19c8fd5c897295531b0a1143754a94d7a8a1234aca9b8f3d64b091399396e0b33916958943094d8928b114d547aa8427ef7929955224e7b87524ef66d1ee9115e4bccd1b23)))
(br 80
(br 155
(u 6 9 0xfe9f0f514a894fa0c1ed3e42d8e93112b314f294a631c9eae69f328a5448488fd2ea7dea8b15222f4f4491756490aa445ce4a6c25ea2254a19ea908facc264a9b)
(u 6 8 0x1bc3786f0fe8b47d4c9d9961674725d16ff31220e72296931b12e478cb46d060ca44b2d0b4990914a8945b1cc585b32dfe05e7b99e9b8d89346c54844c55253fb2d8f23))
(br 75
(br 150
(u 6 10 0x13f2ca83254884968ce40fe95275822ca2164a6558c2426e4a26c350fe35c54753e899d54a507db0a0e4dc94caa913f8a91637837da44aa2b499984da15a231c23eca85254868c79fc561289)
(u 6 9 0x224b922aa90892a6926f04b5493e37ccc8688aa36a91527d9fc944d83f937692890d2d33f3283d64f494353fa08f54fd1b09042acd1a0c6b12cd36d1))
(u 6 9 0x103084c0ed21b48999a3c5460693cdc4f9eeff08496c67819ee1ed5eb91094d8a09a34922b09ab9494880e689a4a6e671b))))))

set_option maxHeartbeats 0 in
private theorem b116 : ClosedState 218 (0x102000040010000000000000000000000, 0x2000000000000000000000411fff410400000000000000000000000) :=
(br 104
(br 105
(u 7 12 0x1dd1a48d26ab0fe25a870d6a49f6771fc4b50a498858897e7e2ad1b8fa8c8f8893fa6caf83b97c3b90a4948dd16224f9f88528e1fdfc5591c48557658f842cfc8d955909ddfe9711746c8dcfc51937233d8774b8651d48da15129f)
(br 75
(u 7 10 0x13f4bc4948dbd6460d28f2ca719680cf3fb2c851bbdaa435956468f74dd7c969235667e3d4a3a472d8484dcb5ef4320e296b53ec446ca52cb6d22cb6d1f64f1461c556652b246e8e2ae23419f92f136319568f10242a7e4727)
(u 7 9 0x9e47a6c9b90949e5223e36a3136638c529442a34315279699546fb0a55b8838f652a0d3e40c47dec46d12b720e11f1b91b149fa0e4a4a3c6e4727518b70da444f73f05b47a944a50d2793e28cf516d1f234dad41364699e3624d8e247270fa46b1546ab)))
(br 90
(br 84
(u 7 10 0x518a34f9f44f835838da2dc9f5287aa8d2e8307f4192e3d438c0d46890ca8386552897b2a960d62dc0c8dbd54620f113d556147b0994f5081584caa523aa0a967da4640cb68965a3c888b66584b06347c8d1224608fb2936233f4b83f9945951138a3d4a9b)
(br 99
(u 6 9 0x1ed4a8f25c0c643a8596224f67f063479561c47f41825d1e4f9ac7f3dc9c2ac2ca127b4fb143d9570b)
(br 79
(u 7 12 0x79252859eb272927ac241969e1a6a19e9237a9371b0810f64dd241c9370cfaea2b1b0ed64f24de120ba929643a92240924888419ec3a2a9e6530327a0922ca0c7d29869a0c84b14ca0f3114dc34072858492914257ce4b321)
(u 6 9 0x18aa32d215f2991a6e9b2366296e112a3698224f650abc468af47aac2264e225a6a38b84a542af1371eb2393a8e0681))))
(br 125
(br 99
(u 6 8 0xff0a3c9e7e0eec57fa8c1fe7e7fa5c3f86520c44b2d520a9b2b2d49165a3cb64e8f11591a36485158b8c52a67e2628aa05232964eaf)
(br 84
(u 7 10 0x7fc5446c3f97b51cb6ca18b1b8883165b1b42453cffbda2f15a0c34586aa5549bcb49d893a5996cb212421fc62a8e5a21a7f9fca38a832a6e4a18b094b52502f868777f93a4387f147772ca7338c56822cab0c56233f)
(u 6 9 0x51a731b065aac84579396162246e931515914848509acd54ca425153c90912657c568228caf34c8496e629a71b4cc426da46d8a1ff414455969cfcef0d)))
(br 62
(br 105
(u 6 10 0x9fd1490a731504eeb24e68315222456833f3bc3447c7f4d9212046d57c0c518519dcb78f8a37f89b57aa4908909ee9a534890d2449ee7e46caac3451c949ccf6465cc5520451c6e2a9f)
(u 6 11 0x2cc5195e40cb61fd96a91ea4f4f59288ad2484a4b2196943165429ea8ac9c7a96d8da529b91a8429b5523646a0a1a3153e598b09174fe9e653d496c1c6d2cd5242c49b144886d4faa58eab))
(br 132
(br 34
(u 6 8 0x1032a4b32364d90b2469b96a5c31d494865a24ecb23694a6e46a113645d0d9992d908a9126c51c58eab22a8689b0daaf818af5493d1158b9dd3ed3)
(br 27
(u 7 10 0xb30da4950254c0c4d8afa875b1674b42e5a9724246c7b13e3d5029b9b831c63494845362a929b446a363d8b6dec4f975368191a845c88d508a931d8a27c3692ea931ccaab1498a849c5c8186824cdaaf81865bfd5224a55314535127521a29b55909953ed3)
(u 6 8 0x2cc4dc0c859fe52e469724221525102f59b88127cb331e46a10da18b0d99923908329ea71126c563aac819522432730aa79dc40cf53ed3)))
(br 139
(u 7 11 0x40d1b11b85863a4c7b32c9b46e46a106395f15a092746e46ab15e0be815583fa05363149b0a232a24a491b8aa853ed312981a3626c2d8c765937235088a8c7938a18dc8c2a48f1e62b4155823696a09dcc5102b913ea108d6089ba467936a6da645)
(u 6 10 0xa91615a5525c96d94c0c46e7e16988aa65a9710331e6e40e46a106d4b91148d523dc8fc6e1a908c522291aa58eab20e4b8da2a64227c53e7e7786836952af27e06d3)))))))

set_option maxHeartbeats 0 in
private theorem b117 : ClosedState 218 (0x102000040000400000000000000000000, 0x2000000000000000000000411fff410410000000000000000000000) :=
(br 90
(br 148
(u 6 8 0x650d6590a5bf43d9e4fea12722cb4432cb20d641a449a1028f26c3f4d63fa0ccaa90938d67232c81cddfa89)
(u 7 10 0x35ce41027f509e47e9363f4660af7ea043f8af389fac73d8810859ea42c785a241fcf20e207371204cb030d6cb548a91526506b42b1cb083a8ab55ce9fa8144c7418e409fd4206a6112d858a2c363a712164f9342a31d9190b27d1d9b838c750b0f29f969955311))
(br 125
(br 142
(u 6 8 0x48542242a13069269182790d15b8389855e89090da6625e48bda68a2369219490d5c8bc56aa2ae7fc865aa9)
(u 6 9 0x11b25ad10d20b3398d9fac729228549348d12dccaabd13210a2c5e4e0af5962e7b8a9492bca18d86b52432aaa509a43291b5f95e8990d642a662234c718f178a939272691e454e5a46aa63711))
(br 95
(br 104
(u 7 11 0x54a5c4d8ab5b8359a552a315285b1c8f91faca2294bdc9d91d48d2d0a9b6aa2afcec3fabf4b35896c748d4d91f4de17030ca474a6cdd234684a4eea90ee42a245263aaca5269aa9290724e8d644d365b1b)
(u 7 10 0x152948f788c344dc0c55b1c54903486b2055aa65b6d42cfd949844a4d221a533c8909a424e067950894c3521115419370307f4183fc0d362bd565324640e5a196526154c9491a9628c50b1c85abe4231c2858f4b7e8a59ac195270b24609f839ba6e0651c6b42c1aecb234dc578a630d563717))
(br 145
(u 6 9 0x8ec85031570d054cfcc7559849489b235522c2a946ca686894a8607252ca5947b27d4206b8dcf51546c5c08151adc51acd1a25b2746d56d1)
(u 6 9 0x2cc8f89b19622a911193a36d11822244dc9566a1022d8eaf99a4a3442a64aaf090a2cca275a2c14b8c7116910909bc61999214464aa90b24a4d25b49154b45572d)))))

set_option maxHeartbeats 0 in
private theorem b118 : ClosedState 218 (0x10102000040000000000000000000000000, 0x2000000000000000000000411fff410410400000000000000000000) :=
(br 85
(br 84
(u 7 10 0x5f4194d662d344fccb1d0651669535859a54654980cb3f8a90c6d629a41356a2831512e650ae8593eb5358654981967f4141c5a9b58a5d0b34983456a6d25cb335a3449ed24c5f62cc979b87aa2b652669fc7646434598b54bcfe5a45c21c1639cfc63a5c9f9722375d35ace8275)
(br 104
(u 5 9 0x272591a424cca3aae43163648e4e95046d271f8b68117234cf28d358eab5)
(u 7 11 0x12a6963a4c4e4b24a5021173f349494a5398bb149487baccc7498b54342d52e494b57bacc85b1cd65054921aae90d3292a2050d256d211e4d93495a49e449e6e596464365b293aa44a08a334c46a4c93a2a7512a22b391175140b162e0d33a98b1b3f61ab9)))
(br 79
(br 90
(u 7 10 0x244a92e42841ca92919483fd74a10fed13c9415c83e9428b26d525d05109b495a4f2134490450f70d269e52221b3721b415c84d974a3549d41e44b99ea919e4fe2ab9a088dacccf07b1ae373f9b8d31a63dccf8d96cada366b18a3f9ee4681)
(br 80
(u 6 9 0xc51525ca4c7f11626e8b60996237173d9a42fe4a6795d1b4a9454f549843916a9629743792931d1b918bf2ce6e2fda681)
(u 7 11 0xc12a43464e54840e764dcdc81ca456cd665ae42b951359ee45cd199c6d1b2303055261998b92a64a0c14dc0ca0a671b8b8f70ea3052362c6da2bf08d60860add221a232a4c608dac50da4b883609d552d3)))
(br 91
(u 7 9 0xf2912e4305a6236cf7d8cf5aaa4518a3182a969868a8c8aaa5f66920613651d06361a31b7d8912a5a619ea95aa046084ab06063041a582a3688d31fc6b095b28b98a8344ead33ee8ac1548a348d668d)
(u 6 9 0x23a17ea3a09d426c8a810fb459a4a08815a892a843a822d0502b59facc44dee12eb90b53aaa6370d2460a99dc957e152752056b03))))

set_option maxHeartbeats 0 in
private theorem b119 : ClosedState 218 (0x102000040000000000000000000000000, 0x2000000000000000000010411fff410410400000000000000000000) :=
(br 142
(br 64
(u 7 11 0xb30cb549422cd1b2334c40e4a0b75f42cba42afc18a7e8ba99c0caf5c87b1fd42b50fd11b699f6a98a8b92f8bf5984dafc15e9515e65aa91b5368a45e2afb19657ad512b711727a83cfd7241d521fa25c6d54abc62a86e6284aa89a1362a5a98aa9a49333dd2715293a2a7ecfe3eab)
(br 70
(br 104
(u 6 8 0x12d1fe236a3919a47f9dc60a4c968ff8f8972cd26ab084c8cbe598a9146952d51224625573573fc4ab4d82b7)
(u 7 9 0xff24ccf2ac44adc8d9097f9561732511b91c24b59facc60860b4d2634c6997469a4ed67f8549276b22a8dbfd562cca909569b047da256f1712610951c6e462fcb50c1b59bc5fa4c0b5b096d72424b58dc8d3e4a491ae44aa2467966448bf23723b3aa56f03))
(br 52
(u 7 10 0x892e4a916640cff3d8ff49a8449ca9918fd314a95f84b982a9698a945454a2e46e07252540aac154b15429f18a2ca8fa557224c8d98ec5508975ac369664bbfc36966344654bc8d52ab0a38d819512a32744558267aa5f612ab92a5560952fae427f754862aa913a42b05a6b7)
(u 7 10 0x2549d13e4e83ca7c3cadd2ac103cadc59aad0a34c51892b7182393152ab916a4f851bec51ad56e892464992d0bfaba2a305a7555b8d33f4576d2c10c15be24724b4b52d650dfeab25a12ac169ade5245d3f0ba38acc919fe970d14b9129f27e59881afcb544adc2ddfa2fcb538b3e82a9))))
(br 148
(br 70
(br 91
(u 6 10 0x1464587ec7d0946d533f123938af3d637170f54b6121097a86b61113393064e5052d1897ac8e36d109d893ada6c47e831b26f0b5f8c1015a0e1665a25a628e67c6c4f952cb11260a6e4703)
(u 7 10 0x11b0fd5a9092471b9faccb48b5c957e49e4628d6b031725a86b3fc9316a815182be072334d96246b91417aa4ab31365ad23188d12d8d17aad4ba4f4950de4986596d54c51a74560a7c5a88b166494daa99f848deb1b273270f659bf62e3d43d673271237ac6c2ea9a54d3f9ccb5a2ab))
(br 64
(br 85
(u 6 9 0xfd0b5658950b6b58f82ea44a97a9ac4a9ea9d0ca3485d8592f42c7ad048a931523d4922a4ba7e9d47aa8a5164e1edfac5)
(u 7 10 0x246a110392a12bf0f61ec40c927e856fa3f48a2cd032ead45489eae4b324b23508c51032ec2d7e146bf1463dabda65f43f4f6451d40c606509ea5d5aa7c26c9bc2e06554a2a4b418d82bd050b27d6a17d07106358b5658b545a25a6b7))
(u 7 9 0x2a454cb418666137038b9a2bf117608c15495ed30de7faea4b4ba7ead426c9ba2f0b8186f3463612a510d22a617070832553ec108b5195246d3e896982ec1c895aadc4a93a1757229a5b6ea491721c9743d66ea0bf5224b4968d43c96a6d0c73f4f247ccb5aacc2d4ce196b52ea5d52ab)))
(br 104
(u 5 7 0xb91449722451acc4e4a246d23599392372d44adc2cc9793a362a65aab)
(br 139
(u 6 10 0x2cc9316644a048abfc9ba372305f1ecb3408810818a97c409ecb3a3899c55fe2cc951225ca04a991aac27c811024aae4be525662045aa545362a7eaa512b7)
(u 7 9 0xd7230ca3baac658cb5ba2445b3c51916112a322d0611715af88db3d5e3fc245eeab25a8a9fb1ba4acca29152cefa17cb3226d61ef1b91849afc40ad4152a38dc8d9e2e4a91022d52a0971b42c8fa2acb54a256f03)))))

set_option maxHeartbeats 0 in
private theorem b120 : ClosedState 218 (0x1002000040050000000000000000000000, 0x2000000000000000000000101fff400000000000000000000000000) :=
(br 104
(u 7 11 0x5b388fa4191eab1272fa0e4f4859a7113da7c2054d4490d4a60e4bc9f11249cbe8f9193726e3b46c8da1afb2ac4a60e369126b11151d8a7b9fa8c369474441fe8e88cfc4f91f233d81ce7e4f1fc8f44a6c27e890c68f518715587f222a941838a3d3697)
(br 134
(u 5 9 0x1526523c4c87aa7d061d51ec513e7d1020cb59257413a8818e9c451a241d5524f94748d7a9b)
(br 122
(u 7 9 0x10a3c8fb49143210ba1cca3a3e6e14244a6e3615e7d55af44fc9e1f53e5553f195293f87141c972251ea911e508834f9151eccf2254611e41aa52e8115625cf6127a6a4a49e234920f2111ba694792899bed1b88cfd06c7)
(br 146
(u 6 10 0x4ad8f492a441c67a0e11bc88f165549715e9948120854a3c4691e4fa06927d07d408ab63826e9ab2c444793703549c44086d204369032b4853e20e836389f25c32a6d7aa1)
(u 6 9 0x204c7136bd0da408bd20440cdc699371b1f623d96c7a4823e8ebd13e6388f5ec4469bfc858cb3f89f69a067aa1046e57494f86d0ab7d87b95d258e2231508f38cb552c5)))))

set_option maxHeartbeats 0 in
private theorem b121 : ClosedState 218 (0x1402000040010000000000000000000000, 0x2000000000000000000000101fff400040000000000000000000000) :=
(br 104
(br 152
(u 6 9 0x24a5ba464a4f78899c85e14a3a22485579b8889fe53432a62358e9bcb42e4c7be95b3dd4742e6e2048d27e979b65293)
(u 7 10 0x10b212172d4a496aa28592da3bec96a5313179246859ee28c7fa3db65a48529aa9113dc2b6422cc9788d1e932b22228cc7a39113fd471425187f4d8832ad266d9f88d18e79214a30f79b9fd66049bfed26d18ac728e462d2f725aa187f49d1d2f25))
(br 99
(u 7 10 0x123129659f73712b8a9231272ba381046592d3cf5a8a344fe6226ef59487b14492cb4929f493a3c9c55946293153e4967f836a624ae2b49888512932d24a4ae927d919311dc98d3cf50531f4db2b49b14568ce3e99209f2f2be8e25e7724af5282a3cad270b)
(br 144
(u 6 8 0x5cc9d5b24a98a6f511434ddeb29262929251a749959492b7314947c92734d7b2bd1949126a1cc5251bd1c51e4a54e630b)
(br 81
(u 6 8 0xc525c94b4c93a92114419f67eb311562d72a992b948933d66ef92524fd274de6233c9fca64a28438a365703)
(br 63
(u 6 9 0x3d9373f131496a64de92bd2a64c51394a6ef9065ca5379889b9b49ba047fded6992c0c496ba26ef79c9534de4e24c73143039f95318aff4a6d249cfb1eeffbd9370b6a053e3d5317cca6af2b)
(br 54
(u 6 7 0x252c510394cc440d5a40ce32507bc95fe2574927f258d9251f2a9cc4aa9493c8719fcad577b0a13e6aa23655cae920ad7cca66357)
(u 7 10 0x1154915a81102103314fc0c5684992eb9318b928f531ea98ca4ee4ad314fbe47aaf40534fcac988ff92c0d0224ab95e8b912d95dbc7aca5f2286b6a0450d025327298a92450af34c9ba4af44c53f03172256b9b789f9b898a047715a9f94be6ae5b)))))))

set_option maxHeartbeats 0 in
private theorem b122 : ClosedState 218 (0x1006000040010000000000000000000000, 0x2000000000000000000000501fff400040000000000000000000000) :=
(br 99
(u 6 8 0x22aaf27c3ccbc16d124b92f10b88a7d573721611b4715e93558b5a8e5d13e934bcb450ab61035f928af905339b8971f4a123ce22ad1b41b243f89d0f68d578aca233329241d1d1efb)
(br 63
(u 6 9 0x54bec137337dd4c09b3b952716488accd2b13f54c8df70d12e0a9a5a568d286464948364ca4278765e8fb182c925d520afcce7efb0e228d5a266714db2410d46a140840a853f37)
(br 81
(u 7 10 0x12925c4b6da549338d92728492a36532325226e1a8d91b4a50d308810714dc35292471b22b24ac92f549234be1afb0d12469f62847b449f93896a7c1c6668f54aac2f8762784f23ccf4089f93c57e668f54893aad3f37)
(br 153
(u 7 9 0x27c4f09f509920beab8d9cc50838a6c7c83716d52836484daf48daa426ea686a05f605b38aa49f05117e62770862fa0556af10b4f89f4184ace277559210ee1347131d9c4debe5793767cac7d867db55f1b896db54324cfd3697)
(u 7 10 0x276366709b8d9cc42e5e67a5c3b863216777c97aaf0af0377c9a2979390310b9399e20c67d265e970a927e567c891b3e1aafab96c33c6557857a6d4215238abd560370cfb6abe499fa6ca92529bc9d2f21)))))

set_option maxHeartbeats 0 in
private theorem b123 : ClosedState 218 (0x1002000040010000000000000000000000, 0x2000000000000000000000505fff400040000000000000000000000) :=
(br 146
(br 100
(u 6 9 0x19446b1c32aa4599524ac97d7d2363a4c63a8428d66548552e24563cb4638329c553110b3508b32bd262cb3f0dc9fa3695a9645518af1fd3703)
(br 150
(br 99
(u 6 8 0x32a3c314f2524fa24ce2ab0c5aca9a1947128f27316caa10b29c4aa2a52715b0b32a5cae89d15265b2a9a28ea6b46e28d)
(u 6 9 0x7f5ea8499a42ab14225d1e28f214cd57531664ad520caa15ecdc2b6221525d2f6b212b549c4a1b2bfc0718aa8d21ac9710cb55b2c3425c4ba3ea625e1a34c99a5e6e0714bccc1eea69ba8d56d1))
(br 145
(br 99
(u 5 8 0x3ec49cad423ee867f0f2aaaa4144795594934542c50f632a0e2ac499eda224caebdc9fd1e568d)
(u 7 10 0x3fd372861ef3f7f881bde6e346524351b22a7bbfef66d1ee58e7e252a1236064fd2920737b4af67f256a489ba3606207291364a50d95849ca5a3659fa8c5084daa67e1e4b2d561a32c9b23606136a12349faac9fa5da333))
(br 105
(u 6 9 0x266795542bcdb03086ccd21579077faa4235723e8ff1fd42bd26228e0e4bcff4bb44888a1534344cb694b8a18a894a4cb7446629f)
(u 7 10 0x23411ab9b4e3c63b2c1c6d24ad3f3c8a8ad33f46c442291dc78204ff3facd961369f24f5348499cac4aea33f88888cfc4a67ea69ec7fa9aacace06a10999e48ed54ee1444ae667923465548234faaf24228666975e94d1036b26e83d649b85791f6f9fc44223335192eff14207db2cfe5656d1d8efb)))))
(br 98
(br 134
(u 6 10 0x1414b44b54612d506aea32bd266512679112429234d9593fd234f89b8e23706d1dcf24534526d3126659234dc27d0b7d329331b4c73c89f1dc49b1e820a22fccc54a8c3ab1e5aab)
(br 150
(u 6 8 0x5748a284aba4a7c6985155aa44c66e9482f9473da8d56d10d15087fa8df60a9344e2510d14697c689ed56c7)
(u 7 10 0x4c42faab18e8d95c8c46cb94a656d32369595514246d258e31df2fb14369848e9268a843e66eab2aaa4b4e563e4a4b1c7f8fed17dc744fccf95836863a4d117ccdd560daab13746d46d10995581dd647d51b1df615e6d17224cda3bbe47ca62d127da73d)))
(br 138
(br 134
(u 7 11 0x246fb0a0b05393282e8d4be959504ba554c9b29947538aa4418499c592b70648fb3266265225062acb6879a4becad875b6b24e29b12f498959377b3f8af2961def72d51857e04504e32d594a0d2666d3)
(br 152
(u 5 7 0x11128e88d044acc750985222812f5737d141338fb54869d062f1b0ad6491740da729)
(u 7 10 0x40c1c15af9a88819ccac969964ad723332b22695a0543551a6234a6af4c77d83fe5b0712e1c4b6954938d58efb23a48e232b509131a72b56d248b9a65265a3e6260f95cb245bd428d972d3958893e44fd4950b1df73d)))
(br 170
(br 66
(u 6 10 0x9f1570fea164acc8ba42f93447d8524a630ab47c966b913e59a86571d29290921599377c9532b2a6cdda32d097195f6146835b92b1473d07e4992e0fcc14fccda70d)
(br 50
(u 7 10 0x23490d356522631d21abacaa104963abc559f669b2c1a22edd426e93ab86165ab65655caf32df71d015be8ba8eaca1a689272710a960d9469891a0c714dd5d5e1a7791c5970d13798838c84f9568a6c854257ca90ee5493ed38683f9755b0ee4352671107aca8e91a0ca394d49cdda32d)
(u 5 6 0x31d5627da6cb0b99e89986abc3e87ccc50d44863c850d13685be55b2d)))
(u 7 10 0x569379884e6233768cb449d1769a5a49d1b988d17d89ba842a91aab3ec7cb24978b9579374fb4e573d13d1237c9518eccda70d0c79684ca24b9222d19e94932c96aba7125a99868275a32d11a5b91b2e4ab9391b12b36ae5a73d0657d8795b851cf44992e2253f3369c350b65)))))

set_option maxHeartbeats 0 in
private theorem b124 : ClosedState 218 (0x10020000c0000000000000000000000000, 0x2000000000000000000000101fff400010000000000000000000000) :=
(br 92
(br 69
(br 125
(u 6 8 0x264a9047af5533317b55c6f17e66931125453542e569705746d33a78c909a7ecd65e0a71b236afccc62cae7eaf)
(u 7 10 0x23a92a6b2b1279aa3a929359582d92f2ba09119bad4aba66908fd8695f4dc81d2e4a0674b127370be4e846d2d5f5096c498b53ea5e56c9121b0a9e24f5713efd26f219889f25c4b93a5093f5716e85c844fad65705))
(br 73
(u 7 10 0x247032067b1fa908fd3d8b324e9f40c4f9664ce07251274fc4cb74b02a6673f31854cfd5efb15e4b897998979090508d0eeaf232fcf72de49e6e972ae2360a7d87164897bec760bec910290aaf05b7abcb72b)
(u 6 11 0x81a7c4f8204612d4ba9f2dd2c27e4e15ebd26703928c2944bf98c2cfb04ae0b034f82053f0513ac917afb5784155ef92229f09a4eaf52e7b13e07b8196c234f6af1529399d42b3)))
(br 80
(br 94
(u 7 10 0x44ad48989b4d657051fe44e37151534dcfe46e2a46e6b3106d9b87fa374944e2a42c7f5acf4ad89d4192725c23e4e8b9bbd4328da16c9704ea6cba0da9b47a2e662756508bb2b26422a56a274ff2647b1264da3cff25)
(br 84
(u 6 9 0x27c931498a88724e4a146870c595a4a938e9a49aa2a0d22ba1c9392b244d66e28e2617ea392a3428311a48ad16b5508a5ad266a13b3514b81ca427f299bc464a81)
(br 89
(br 64
(u 6 9 0x28caf2b31b146a69218285b28d1a44d234dc46cacff5125297aa622a8d4a4f5a0c9c959054be430b20a7f8939bc83a998907ba5d4ca5c2e525253144c2da57258d85b22ca3292369fe6f35)
(u 6 8 0x1b42764b212367f93b351fe474aea430593a1669065948429ec878d9fec911b4a49daea9246c46e56ff0fe51a766a8d))
(u 7 11 0x13526c40abc95a6a2064e18c714b88157ad44095e93a164d8af08f8285d889027b17e931112056a8b9589b22d1b23c4a51b57a066a9f15e102b511b3789d41abcf61927f07f16e56bf4988ecac57846e6b412357e5aa054620c8d902af106a5881578834fad51703))))
(br 84
(u 7 11 0x1350c93a8bf0711d662c99a9135262a11195a8d6aad052622a35a89995e937db143065a5f87126e0caaf38a2c9f9371f27199a4df6071a0aca751413acd489c55920e3032f56b0d25a7d9554b57e2064ae22a305ea04fa38a2d6a194ad10340a227d1332a6a381937889c592149b8929b0a051b25)
(br 96
(u 6 9 0x20a8911622d3a1f664a2d36b71ea31652316360bd4d932fb132c986abc25c4ddf2c94d881afc4fa5cc949ab427d2e1129f11140cf59aa057e10340ab5922068912b81b151aa3)
(br 76
(u 6 10 0x57a5c0e28b46d6e0f30d57bec08b530ea7ad061a1f55e1dd03568f52bd7ac916e1fc971ed5a19228a046291a9f51afc4f8bd0af56912813d888af47aa05061297aa0cc5020a0e42408f538a2516b5)
(u 7 8 0x18abf15efb0ad9b8ad948f5139584a3314ec14242f557857bd60a5f84d9bcfb0fe4ae0651afd5a81040d6a719283da6cb50af4d87d5ba761a2bc579468d059a0546b57a87115e810939ed270322222b0d388a315e9b21a9ba4d02f910e25aa324a38abd3621a7f07b40a1aaf49acd5ac9))))))

set_option maxHeartbeats 0 in
private theorem b125 : ClosedState 218 (0x100a000040000000000000000000000000, 0x2000000000000000000000101fff480010000000000000000000000) :=
(br 85
(br 80
(u 7 12 0x12913d4a67e6d17eb32269a9139f86d2fc8f95c5483aa61b44460ebd2ce92325134c47e88d63c967e12546ca4468d31d24abd22ac90db059590720f494f44c91b312d27ea664dd2363c966a610b33392b2d9079989a944b363a744c8829742da6636cd53e445520a31524707222829b58ec5)
(br 92
(u 6 9 0x17a215f23e4e35127a868b595d04498f9308af21a7ca4ca33110a6597a1f2fd3093d43495d85414c4ea082da5579596c579667cbf526811072ce9211a7eaf44966ea99f9f311)
(br 84
(u 6 10 0x11108899c712658e26e757ecc40c3114a91d444e325155328e21c6a20aec93e6621d4611fa650a2951f28a9c6830d0a24c8a09c49ab2df220f35282f925a9bcfe22c5)
(u 7 11 0x5067a98d5c922d9fa9510a3a93a49ab48687ec4c499c55a4547549c49b4c9e92d98c2d2ac918a4c52a071b0a8298a5656254ad2667eb15f21f465ab44c4ea30a54658eec56389b28250662fd28298a0e7cb161a99))))
(br 79
(br 136
(u 5 8 0x12325b13216adcc450d3f96a0a26e47251f24b61656e625ac9ac2c9aa7e1363de250b81d6e4b37)
(br 80
(br 149
(u 6 8 0x1fb41098a4d1a24b0322b5740ca4408811021bc39251ff4924e7ecdcd2a9c745bd57949677faa656c1b4732a98b699bcd41ec9b308fd26e5cd5d26134fe1ed8b05)
(u 6 8 0x94cb52326a49c4d8f7238295742e53310bda0a5226f0b26e8b1ee6b13246ac93f8e8613160a27f651263fc0e524a4ff09b81cde6b25))
(u 7 10 0x4346115b3115a81086d05312e88156aa44155a0b5869468215f2315a57cd66216b032bd02990c546886af48eab5a655c4761b4905baba67035f84dd5b3182b0424685ab840a34f9416923e5059693749d1348c4293b255eb441272b46895a16935f9035a8919273108d252fd49cae0ab9)))
(br 100
(br 134
(u 5 6 0x22652e5f154a422eda2d5fa699414c457b066b2b)
(u 7 11 0x123ad9ec9a896d555a5c9359ec4c59849afcaf0a94d4c2253373facc24d2a5797a17c930be4a9fd673d5089ad546082facd433d56894bf51528250cf5732b17e2fd662a463a52b33f93a0f64a516af102b308f3d90b45b1d5a215054557215a54b1c41895a8526bf1293f87f45acd2b31))
(br 94
(u 7 10 0x18244cf454c942057e0dda62056b0d13627442a5d66d111a2757e699414960ab916a23b498aa6a48c9ea932d8988ad84d11164d90544826a04ff3f82acd5054552749099409fe2d335455273d9589b27459a2a4de7e26e469313a22d8e7f90b2c31d9b9fe4aa1)
(u 7 10 0x31c69885a0c9b5faa42fcf218f1196840cac658bf8198f3182ab44b8638970b21a9b24a429ed7e2468198f31056cc4b97c98f2b82abc5f857ccc57912499b454d295797e7f818cb22d8ea114248e8232d5248c9ec1c83a4725818929ec8b63894a6e811124bd061ab5)))))

set_option maxHeartbeats 0 in
private theorem b126 : ClosedState 218 (0x3002000040000000000000000000000000, 0x2000000000000000000000109fff480010000000000000000000000) :=
(br 155
(br 99
(u 6 9 0x932627caac2f516498b315a992f6de7f1564b5253d4de3d6362fa64c4eaf2f1665582da673922526bf142226b62847b2269a55c2e95af57c854e4f8f10249a6a2d15388a1e629f)
(br 129
(u 6 9 0x6f1661f2b70c992acede0b53da6ebe7f05d226d29996abf1ea98a4a182732e4811b92b494b4a6731aa9254c4f20a19ed5d6f494205f2f52d299cc6529f)
(br 79
(br 136
(u 5 8 0x5456f0c195d5c5096a315a61ea754b8a13fc9c3166b1b1a2959f333)
(u 7 9 0x69adc929a68dcd449d264c66b8f0fe998c14953169b2c9396a14d8bcc6672d07cdbe522d6362ac5b1564bbf4b50867f938811f36b56666f505b25c7ca2e4e1f2d314d9a9335adf32714d9ac6dea12e142c13e517270286527360b4e5757))
(u 6 10 0x22e4e1353e64e99a2e9e6f09769855bd6372f12b4b89369afc2fcb52b4257774cadda610cb31176f57e4e0f5609557ccae667f))))
(br 99
(br 151
(u 6 7 0x274930d189a4b2d092cd6a249531a385c95693a6c14bd856d8450cf6264adea49c3d45a43d8e6341)
(u 7 10 0x99d0d1325a2bd9250d7f311394cebe506df2b0de24c98a4aab1962b4bd459267faf9530df571f24ad7312e635f57889aac3e47b5592f2d22695a63054fc9c4592617c6b559252f49911649d7cfe1925b131649bc98aad5e0af4c9ec198b34eaac324e22e9314ca4d7f47))
(br 87
(br 152
(u 7 12 0x57c82a6a486962429ad2efe0c9beaa64ad7d54c46b919249aaebf2724e8d96930321a5cbc81844dfea6126c920690d85535cd1c2a69daf890b265e2a6b9b4cc98b824da6b9a392c13394be499c0c4a5f281904819ce9e484ab26681d8496d4e8e126d33262f77)
(br 146
(u 4 5 0x1214ea5c3252995c549493a2e526b3)
(br 149
(u 6 9 0x89050d547dbd6de1f25b25ec29d1579787cb4e9f290a18a8255263abd4c57caac628fb0e6d320a8aaacea0963da649f2dd123f52122e33e81a7a8f330f96994f4bdf63e4c182d5d26b9)
(u 6 9 0x4a5f32709532ee646eb71722f4322e8da520f2ab46c205f3291692f4a6ef4f25e22e4efb27a4d4a9a533d8b8b52c29ecbeae3e4225f290882be55b6126b550c95c94b94cf64f13))))
(br 63
(u 6 10 0x24f6f09f93d7c49cde7d9a74f133a784ae0a7dd3c5ed7e4e53ea60d1959ea92ccc346567a9152ce4b27b7a74a1a62999a614b89a637f5be4e2cd314cc95b4e9f29)
(br 79
(u 7 11 0x46c98c0c32e56d323624b4b4b91b2572969cbc414738d85c86e496de27afc988b995c160646c254cb94cad2504485b871b89f3169d3c2d8b529e12b49ae6be44e97050ea62aad16504224a24acfa256b949c152d4b92946c62aada727)
(u 7 11 0xc92421dc8b93a2eab0b36484590cb35b91b14d93a668b1ead355d3c4d80b32fa4d2eb91164ba757a12eb327425d6693648b9344f50e63252e5f08bb24b37a9bc16eae9089799a749886f7cb142cd2b4b88b1669734cde24e99a2c4596695a5cbe9355cbc274932668dd1d2e172936984ed3e06bf))))))

set_option maxHeartbeats 0 in
private theorem b127 : ClosedState 218 (0x1002000044000000000000000000000000, 0x2000000000000000000002109fff480010000000000000000000000) :=
(br 76
(br 99
(u 7 10 0x10332c24692d6e0a4148296a46cd6a271123388434e3493b80ab2355945262b50565d045f8cb24d573105fa565191871838ab3edf21052b4876f1fc9315a5596b473dc44ab9114d6822553517e4658c71839494d512a1)
(br 124
(u 5 8 0x459a6fd098d04fb45898aada73317e54893c14bf3ed6e7f17e2acbf288832acbf8287aaad1aa3)
(br 79
(u 6 11 0x16a60dbc4f488ca42d6067ae0d466b0d35a91b04e91a227b0f6ab156570c19a827c0e463d49fcde226b51d6c0771b08920d7e559ad46224c14581ae46512465f304e7330d6829a65a844ab5427f)
(u 7 12 0x1470534c60afc4c4c15fc345a8ab0f683ad62e05f98a0eab2d61a8b0bf51a0e1379aa5aa39891b051a096a0e34196a8e1a1470707f509ecc114617ea32d68e999c45b8a14456a87222448d3918a160cde560b5c79145a9c454c8d9488d54e6b3781a543f85463a714c4a9a3b118386f34c51afd82a9))))
(br 85
(br 104
(u 7 11 0x1c8d25f0727b24a510839a4398da2c86d34a851b2915b25b33918a183c7450925368a1988a10fa8d1ec509b6470502f9851a4ac8ed264651c4f92d46cce0e152509747520e254f64dcda690a22d4a32f8a33d93d36a367f111268893a0f2934452a4e424e927a9c4999379ec451af9)
(br 80
(u 6 10 0x2571563810c5736a7c36b1c36aa6225d11563923257152b7078e9174ad2309595a6b0706d548876382f45cfe22690a30f636cad2a1b53e1079a94451c5e2b97c998ae499b58e8d)
(u 6 9 0x4cd1a8b11146a543e91146a7c1452a428511c499c451af90388ea518e8289c46d20e752465062a4b60e69889411fb310cb91896144de0d698ccd26710b2cc57d32935a0c45f2a9)))
(br 79
(br 80
(u 6 8 0x1b415c93948c7ad846e66852464ce6e6d8897491a0e0bb1b07665ab65644d252b72b828932b67b15acb20a8b13721843ada671b889a426ce622d723042b9755e8d)
(u 7 9 0x14117e468c22bca3311f234c3a8da28ad622a905b498234a33111b1182891c456ab920a6982e889348399ad1aa35f8889a4348f61eb3328c8c8e92d88c1d6ad10e65c95e16c4a65a6b518398b7031f20c26b46a8d7e2a44aceaad6992b2261728d95ca434d5a0ba891268d51d6e0ac1))
(u 6 8 0x2891b052824ebec81afc7d8f982ae4435f641881a6c4aa8d7e28d031dc8b094bfd469546b040de47a2c2251e5fc0d3608d1a56b3f25615e528684fcae8d8dafd46d1))))

set_option maxHeartbeats 0 in
private theorem b128 : ClosedState 218 (0x41002000040000000000000000000000000, 0x2000000000000000000002109fff484010000000000000000000000) :=
(br 63
(br 100
(u 6 10 0x4f5250ad282b2a566240e4a13fadc0d1709546cadeb2924aff0a97a8b34a8959ed5a3ec46cad42c708bbe56560899d1c7b9893114f4aafe2d4ad266a9ad9c6830d)
(u 7 10 0x184711ea5692a8110d4a8bf4eb04959115a97e3fc7cc35f6a9088ad552257574cd231fed315b056089a9a48d204c73fd429f0c22250d3d5523d4ff1a70d6090318f228b72b2833f12740c99cfec29d12b23d1641492c8d96c73fd42bd))
(br 73
(br 99
(u 6 9 0x284658bd0deab05ab92ac9c26aa1255927101c55ef52559217f2b12b289fe5faad4222c1ed932b5ca345092b91816d1f2b64830a547f8dea12269f9c556a9)
(br 81
(u 6 9 0xff2347d85ccfe56bf1025484bab48911a30a558206b4ad6ebf5ca7c5852a549420a2f9152751412285bcfdf2815caac2047ce2d7245d030d397cae5215a712dcd32a61ac9)
(br 153
(u 7 11 0x1495ba041c5565b90d56b242756e16e9ac355e34cc956b042b47f91eb72f5a60ef0d648951924ad5e715589fabc4fd5e8f3fdf6a917e6495632c4edbc9f93a34d1f613fd7aa127e81845d7b7d4a6622ceadd061a1fe07140abe9e8b4fdf615efb0794797e0814795a5b1c55ed332656b9)
(br 171
(u 6 9 0x9fafe56730e627c7123696971024359215efb54845aad426d11a54827e9f2b819132a2a1a6a3e68f2b13595cbd5e13e971f25bd6195abe4e5b)
(u 6 9 0xad10d988e2c91023fd7aa1081468409c55e045dbe5f2b69a06475353e4b7d264eb905f5586497e4e152398dc67818869fea91ff871fe2a73f4b0a15599da6262c90bf818bd69a86d26d)))))
(br 68
(br 94
(u 6 9 0x27a7aa1a22686d84c3410ba4e5733105d54a041a9494f6722833d3d69a0fb4904a1acf6c2a112e51c6b2d857bec4bb4e66c1)
(u 6 9 0x46b04a124e5092b3d51b231021ad1abf0a195a63050bf5a4da56d464d495a1b293e666d310217e4b5054191aa3608a0a0412e367d8d68d5488155c35a8ea31417dccdf2b7))
(br 99
(u 5 7 0x2e45ea84c91c426aab11ebd50a3427cc9418832729299c5d1c556a9)
(br 81
(u 4 7 0x50aac2fd825cadc12b1b15f0d4d8955b91ac9)
(u 7 9 0x5995d1a5babc98a567c92b1eaf919d1625621dbd4757c9c339471ad2e2bc649565b95f16695abc5f4709793a36819acb75709f1c48d17a9b4b8b71275e93e9710632536af0ee65a2c6e15a9b11a28536bd15245d42ab0ab57a0632516b70bf54a7cb733))))))

set_option maxHeartbeats 0 in
private theorem b129 : ClosedState 218 (0x1002000040000000000000000000000000, 0x2000000000000000000042109fff484010000000000000000000000) :=
(br 148
(br 73
(br 122
(u 7 11 0x4cd04f957cac13f631474b4ce474f13e5be562fe07371636395b81a662fcafa5c5c156c7b1941998d3192fda5cbc5b506316ab0aba7dad4b4a96f26b4f9b9972715a6895250891a34bf5b84babc3dafd321fb4b56c4ddfab6cad933f)
(br 146
(u 6 9 0x12f16f67b2b44b2c3408db2d3e473504fd6c5fd2e6f0326ea5ad252d6626f0352e472b1922cb2b2d251c0e0a2851113f039b8266ca691ec285029f2962bc6d95a36473f)
(br 152
(u 6 10 0x97d054b434fd21b6524f550c9143893d9f21d43a8b53e284890d53d29e3ad542d727a7a7e168969546cd49587ca6b4f9187cd5e261655b67f6b1f29ad2e4f05)
(br 134
(u 5 7 0x99056b4ceb550c9608d3aa96d1a6c1b2a5427cb4aab514087568864a558335)
(u 7 10 0x34555127aa9274acf42e42b6aed17cc140cb11d8d27b69273dcd434e7a0fda5cf434e7b654a9430f912ac169c76aa2462aeaac8f369f247653e66a0f9ab9210be65bf6c2ad1fa4d6aa55d1127f21b6ae455d3e2b4b95bb460b2b)))))
(u 7 10 0x105166829fc5faa45c9a27aa3415b052fcfe2fd522e51a9921a5687fa8ca091abf8183f91aa326d421027b2349b2a55ec905f1bd4231dea05fa05ead118ea146897a5c4cd02af4d865ccc4cc842866a48e4a7ab1d52ab046b244aafd058184aaad5e65890aa455a65eab7))
(br 146
(u 6 9 0x5342f51a5b93f9a91d0a9b2b24b69ff3511a4d8febd28c8c2dc6892750d35595e8a6c0c136bd254a3656492313290942fb2cac99ac1c8e846cd5321432d648a108a284caa926c68a357a97)
(br 122
(u 5 8 0x24e8692740a642ad1a12e44d04c14ccd40e2af55be49b97d51d357d9394d6462347f26e82bd)
(br 154
(u 6 9 0x1f2265133d0a24b913551a216590bee7a27c68a36ab07182142ad282993067a41c5fb06aa68cac13355a892d688bf325820fc408e2731925fb06830d)
(u 7 11 0x22e5064ebd32448d924c4d17ccb51d0a91c438a661a0c9909f22e57a68cf42acbf5bc350a1f655be4428fb60af41450a60b252b6501d61a99a09212544acb4a0c359216f2112e255832b1525bc363b55)))))

set_option maxHeartbeats 0 in
private theorem b130 : ClosedState 218 (0x32000040000000000000000000000000, 0x2000000000000000000001101fff400000000000000000000000000) :=
(br 138
(br 159
(br 92
(u 6 10 0xcb2c23269a38af4b0a93112422bab657c579999eaf0a4ccd211c93329895db490d56fa11a64d2460d568a4cd35868918934509767ccc32c8455a8ec293)
(br 134
(u 5 7 0x12d0b0d1ce24acac3f8a3a38af18a9aaa2a349c8c2b433d5b7fa09472c7414d6c333)
(u 7 9 0x31493bd444e7262899ac5ea0e25891140b15577d1337aa7a314f516264ab58e524ad266c555dbc15e8160a224467a2bc44502ab2958a102af07164aa5eb4508f588a3ac458ccc2428f58c8dea08d52b1c9d0e224d6215e7140aad8a2ad1332d5b61)))
(br 147
(u 7 9 0x5242dcab4598f4f16e1267adbd3a639fc585729e8b9a493d058b1eff4315663d3c58563497aa3c24c892b6c21ea9516144ae656314f52d647ae69e304ad9e8b09545882915ede49dcc970e260a0692af)
(br 167
(u 7 10 0x5b98d2b1365b8cb26c86972b7a39873050216ec99bd5a8b12d8b8b71fcbf958813047f23e66d312d8b89316f6f2d2a2d2c2b495524b949d5e56182ad047ae549958b9525168199abc9183fa2c40abe66c7)
(u 7 10 0x63afd23017eda93b786498ca55f896a8e960b72e6de8f172bf69cacaaac2254cb524c4af6a1a3ede26c4192a7f2767aa3ebe24c95a6ca1a5c2e5528b67cccb791e5f87f172bf699235bd4b638206df2b29290a5a2db3995d2d5f17))))
(br 147
(u 6 9 0x1eb2112d44c89c168e1076d5251744e7ab10af898a8c5e3a0af89a3b5182b141ea8ba7811d3953d16ab97849a9eb731cfe44c1dec29d1ea62aac44d163db1c24ed61136189ae55f0b)
(u 7 10 0x10d08529488cce1ab109d8b92b15f1786c2c3fabe45d5e3d425d8f4326cd39f93d13f32bd450dea26af54ec1e6641c9fa2c415119fa5c415139f95583abd9e34d4313d57ccc4c52d4f55ea1857cf697172624144d18c2af2b22d5f555ccbe1721)))

set_option maxHeartbeats 0 in
private theorem b131 : ClosedState 218 (0x12000140000000000000000000000000, 0x2000000000000000000001121fff400000000000000000000000000) :=
(br 123
(u 7 10 0x27d670705b4fc4c27e8b1113589a221370d96a5c0f6b18690d4d8445624ad7b0d4fb4c598c12462565abd2e53e444aa91146cf4227691e91146cd44a4cb0d2162661a27a7f88cb54abf040ea3319492d4ac2153e12642a7f4731918a8ced2d296a293796cae1a22c95acc244fd9ba6e3f05)
(br 129
(u 7 10 0x4d98e1c5474558a3c28e564a5371f25611eb1316464c5298580e69b9b9728d1366f8fc141fd622c56ed314a45d264ac4dd36b711198a56a5628294b794cdd17858519272b42c9493a25b5b9ba6e3ebf)
(br 147
(br 85
(u 6 8 0x274499139e91199ac445dea22e2227e5f1bc1c5468f49b142452f27d8e29a6f15a9f45c2c589414b449c15462741c4de932ca446724fa8282b15171f)
(u 6 10 0xd69d936a322696a5c13f2b8b8c58889482da4c839ba7e16d318a1eab1226939481fb372e53e8b0659b96f53e527f11649b1e162172909ad444fd75022d68b32cdc116934bae63f05))
(u 7 9 0x14b0d17e29486af6669d122434fe13786af53e558bf07f9ba7d6f0b22e2247d958ab839050e2a526e41a165455513f7199a161ab104ca8d7e2268ba4c4ce6f1155844556c722e27cab95b4e1627e93146c52fc12f319fc163efd))))

set_option maxHeartbeats 0 in
private theorem b132 : ClosedState 218 (0x10000000012000040000000000000000000000000, 0x2000000000000000000001121fff500000000000000000000000000) :=
(br 134
(br 123
(u 7 10 0xc928aab20a698b32bd920ea62a3c0a5728512b179c5568b0c95788aaf44ab255234cbf4f87eaa4c510ab90b6489fa9507753c7eae9c5566f10534c3dafd3e41495afcd35e8b326aaf2aa9a92aa964838d84a98ef3923f111522fd22fd559f42be0a42c931ec9b5f89131c95bf55699)
(br 138
(u 7 12 0x3f65e5147fa5864956811c6aeaf25ec70fd97b4c91854ced0b5f89d0af40922935585e93f2f699f421649aac42eaa2e69ec99793f8fa2c216c72bd924e5562e72f69c5c8fa4617b2f6995b3f44192ac109b3788f9c516ad64859d5b97d8c38bd55733)
(u 6 10 0x3052942c2bd174ac4bceaab1376395ebf040a555ed38599e1469934c5795a11675548638bd334caad8afd)))
(br 122
(br 138
(u 6 10 0xbd102b746c8c4e89498e7d1bd221469f2dd02bf09d5e88913a815bb4c2bcad63b24126953881f52a933141d47dada750229e7152522ab)
(br 129
(u 6 8 0x5696e4c85fc5d272933c56e6e2fe524142f536bf4ec7c15e9d25a98b25059389d4de3e132b734c9bafe530b)
(u 6 10 0x4eaae2e1272b33c9fc7e0b2107116da9a52834de3e2964e98aab8b8ab33c26556c58889d31c5b4e247d4f418b79bc140afb5cd50263b2427499a055ed312224481948955fd373caae1727)))
(br 152
(br 98
(u 5 8 0x55c4c264b9a2c440f2ab9ea0a4f6ba222aba2c9c9da4e2b4bf132ab898286399d5524caae22fd)
(br 92
(u 5 8 0x23f3523f0511785d1444d0b2173509194c16ea42e8b272ea8291142e8af7)
(u 7 10 0x89c9d6124f29206bacd488a16819132cb117bd148589da98f745d0ba2cb4222ab85bf48f86f2657e6486490b9a894c4e0b752a72d93882c2dfaad25a82905514fd17ef78992d8b831e4f7524efd2065950393d1449e8a63cb61689)))
(br 137
(br 123
(u 4 6 0xaf07eaae7a9512748e2ab917e2fd3d4ad56c5)
(br 138
(u 6 9 0x97a961272f47eaeaf10b5ee5ec710532696859572711a2b4b0ae60a1ed0b5f89318ec5559f45857256856ae592157c5c7d568b)
(u 6 8 0x1439a89fdfd5b552961570babcf425ec75699e27f2b62bf44a6962e54932224c8f9f66b3d6491f2168fae48faf2c582822e3e93172173659ec2c1028ba693d3eb155727)))
(br 143
(u 7 10 0x42d034548a89716d81afc4eb24939eeab9ea549e8b0aae2a17e4d5936d8189bc144eb2445aae4ead09badb0593816d02ab8ab14556420c555c9c93c2c585922657f039a8abc0c0e6da55ec3271274fedb218281bedf3b32c1f67e629eeab316b08ad6483b95b6b55a2e2ab9)
(u 6 8 0x1174467a951059499e17f032c32785ab4515210d3b5cd61633e222d6b0c9c42edb2182ae40ab57c9e1612955bf62e3f622c5))))))

set_option maxHeartbeats 0 in
private theorem b133 : ClosedState 218 (0x12000040000000000000000000000000, 0x2000000000000010000001121fff500000000000000000000000000) :=
(br 139
(br 105
(u 7 10 0x2567b2109d2567b2d22a1035125ab109327582959e8526faaabf42ae931562862bf45351157c55732b1534a67a10bafc9c132c5aac0e8a26e9d14585a565b310a52be160c1529e58a5442e989388cb9cac4a2a9ec18a9371832917360c544ce626093148c2c1c53644899d5435d15153eac65b0d)
(br 100
(u 7 9 0xd640d36157279e87ac9d0399ac47e92d81c7c7a8a2d56067e9454f64240c2be632796c2c2ac8b5c8ad2e65612658dbc2f95b10349388609148b4ad1438ab6a4b1dea2724cee2912b29ca92b127222c9ba4b061b15)
(br 95
(u 7 9 0x3f4c54548f8556b71f908f58acfc45521aa9314565a1329b2ae7e21721a5abc13d44e970b908f58ab1c7a83153ea314663a4d4b35894bd5311378fa629385898d14a48a2d6d2d263554aca4262c5ad87f85cdd3703)
(u 7 9 0xb17aca47acb45467a96862b2cbfa9f5ba2cc44a5eb27058dd42be23457ac544e96223e9327a19622c57e8b127e6383895438a055f1527a4f6627ac9e464f44acc458bd448963150b17a90b98c9e5aab))))
(br 153
(br 105
(br 134
(u 7 11 0x29f2b1491f646554aad9c4ed035b9787ab046b149b0a069f1509394854d7d4f09f53ca7a7e9b5496927f55499845ca2e3a4754f95bdc548bd2dd2242c5746b1d87d24a4c294b238a7582106651c4ae87f359f5632d)
(u 6 9 0x5595ef593cc52b18a0ca46b166211ec57ac444a972156c5292b93093d2aac514faaae4fa2a4af13abd1214455253d02ab7ac544454b48e4e4f4bead2f5908ab4a65b07))
(br 100
(u 7 9 0x23e90a2ab913788a06304c78abd4498c18a8a37ec3442d5e1526b42d26244bd21b154d8af18e932744b6228fbdd566f15e42c7ec35262b4f543536126589ef11435567d26a909314861657c4f63e989657acde2247cf58a90b4d45563efd0b8a554960c561a8b)
(br 85
(u 6 10 0x4f4515ef313d43dd3e63c1d0d29e09d2bd3e7d7a89f4fe3f15262948c542d6b3f61a079b2a3aa2c9c1171f4998afd1459896513ec58fbde233720e85898c4426ca9a7848c46630d7b8912c62b2d)
(u 6 9 0x2630d09d8393185c847a8a4b061b1513627cfa2966b32d3213628a9b7bc1c8f9ea24ca929e8f984359964da6663030bd0fab17ac551b23))))
(br 76
(br 181
(br 150
(u 5 8 0x11f1eb0510b41926bf21620aad2566247d0b7ac9c9e8972fcab86bdc989ead3)
(br 147
(u 6 7 0x47d1109b469134455723051b16222bc9f85b4c585722a37923f61629394a5ea1571f42c4495762a94859518f92e6305)
(br 123
(u 6 9 0x3f41fb118fc35132c647696bf25295b4c26f498e9499a90744c9bc467b2313b8e8578af232931d959490fd5cca462cd63e4a49a935a8c7c9ccae1b05)
(u 6 9 0x11321a34d8a85cac9b898d5c24e633f82c7c62a3e47c47cd685a0c47e461731faaa4d7e18b1d69894c8d1d09d2e66a274b9988914ac5f90b3d56f5794c7e0b03))))
(br 167
(u 7 10 0x23e62c0c44486cb5eeab10d42dee42c35a169326e06bf05cabe3e1731f81885cdc2adea832c298ae64e2632903da5731bec74a498a4a553989731f0de4197e4c55155c35ef0520a2e483b163a2e4fd122a2c9e16d3)
(u 7 10 0x34cbea4e7e87baae4631462bdc24537035f8c53d5a6790fd40c1d68af75c891c9c91c0d8a8d0972163de0eab5690b7a8a586cb458507156bf8f92744cab9352072927c7d8a4a4abc7e1a484c542c81a5a90c7deb05)))
(br 69
(br 167
(br 130
(u 7 11 0x1c48fcc4186a249c42e72a88a45e9866289038abd8a49d5a1569c9fac52b6a226f2798a0432d376291f7aa1ac11314366e45692911029892247e061574fc7dfa23f6109347d2331939612921fa81b08d360cae2ab9)
(u 6 8 0xdf0b08f1be1af71232d21a0834fc9e16156f516ea39032b8ab4c516623de1a24f0b12d98bde2240d554b63e151445732b28a63bd460c362ac9))
(u 6 9 0x122ab2623dcc58392f86b4c42e6286b245ca267a8f786c148e87ac9e1686849aae2737127b5a1a858ab96885c0c7bc359224e96a42f50a5b090349d82c50ca25290996c283ae60b1f))
(br 138
(u 6 9 0x48c81afca2b4c4157220a96bdcaf55c7c5f92369c34aba062360a03f23e0af70b6a2abd561265e88155bdc51556af5f8918b9aaa0b453f5a72b)
(u 6 9 0x86d55924a60b1f2460b964cd63f0310d949050c9aa857e060b0d9585590daab25058fbdc26ac934e1648e221eb291eb3982c9c40e3e888b15451134e1b2d))))))

set_option maxHeartbeats 0 in
private theorem b134 : ClosedState 218 (0x42000050000000000000000000000000, 0x2000000000000000000001111fff400000000000000000000000000) :=
(br 160
(br 138
(br 134
(u 6 8 0x24448904246f224482651020bf4944ceaad0aa5a8b348897dcc1263f59d3d520ca2ad953525e75569c497a6628d06184579bcac8ce8bad6b624e2646d2948445cd22bcce9289)
(u 6 9 0x5249aa425553d5088dd255b1315b4095b5e9272ca15a81246eb29a4bd4105494095a3fce22f5422b4819c59e2b4a298e712852725))
(br 103
(u 6 10 0xb389ab488bd48992740e162067d2b63725089031448cb5506744ad642102f59481ccfe4a136711527d166ad15e26c535ea26370d)
(u 7 10 0x225ea92c5c245eb0d09aa86264ac599941dc5acfd2e12691599827d0c157a261af710d7a8f51ea92a5c2261a7a8a11429392aced23d4a3921af89397a5c499ee40cfe12e7524d5eb31359e9297a8b34f44c95f5786a26b70b)))
(br 144
(br 68
(u 6 9 0x21695a3eb921642eb294c34858a9a5f554de3e15597a177d26e1d465aad961b3305ca2c9b1730b8fc5c458b29a47b8a8b943616fb)
(u 7 10 0x284436ca6910d7da4a7b22651e1a18f3d2b4a3c3463a1b253fc2c133496ca6922f2f8f8a4ab4496ca97a843292224b2f40ae62a4344355b6125263a845a64a598818aae6169326e2bdf61169b9f6a5328c3ad486ccc4290540c9454bed5a12e8124445a6572cf))
(br 136
(u 7 11 0x23ef70d23d91a930b33f86d0c752cd5273d0c23a96527ead9d66a94889d7c31c6dc2a6b379e88acac0b5b2accaf1fa4ab422eb322e22e567dc552667ae40fbb4cd4639fe163ec85cdd2667bd41a63e1162b8d35f2caa9cddee23e94d959e27a9ca575f1332f3579ea72a2cde170d)
(br 148
(u 6 11 0x4947aa4b03434a4828692b38f881b3e4b05115a489fd3d7f2168bd6c8ad25ea455611ee56d1549b02b0a44a4b061a5846791749d464b4b27e8188b25e938b85ca4ca147c40ea3253d6163061b37)
(u 7 11 0x47d0d067ad6268ba2a7a831cbd85a4ccf92d44a497224a718a889b0889a2e45cfb8aae48abd442d2667c96a28122e868a89c47d1c8933dc44ee2cf268b8c34a5bd424ea2b98a85a94ab0c3512910c7858c78a85462f1f14a27a8b59c2c116b32f5724958f1549842d8eaf22eb32aa7aaf512a1)))))

set_option maxHeartbeats 0 in
private theorem b135 : ClosedState 218 (0x42000040000000000000000000000000, 0x2000000000000000000001111fff410000000000000000000000000) :=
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
(br 103
(u 5 6 0x11bb5a6446e7e46d3f3315a7a856a7e1a4355244c34c3572b5)
(u 7 10 0x5ae7f330ab458b5b36ab9fb442ae6669c5c15eca256a1a784add4f5596664fcab34c4ce567aa862f2926a27cbf958bf818a90953c91a5aa64157593c93254b44ea09395cccd32a63d6569aa844b94a59ad4ff0b23e86a9e0ca2fcf30d9982ce931f4356a142498ea99060a6e3e8da7da2f7)))
(u 6 8 0x5248ba72a10859ec979cb44bca924193138a645598a0ee45a2f1f22b2b49ae424c52ad517509313d53204dad8c5a4c7da369)))))
(br 104
(br 98
(u 6 8 0xf73f0a189a37310bf86b04524d24085aa256e1ed564fcc10772857e69cc5331d23a0ab4ccfc4cb0424d6e89a08638770baa1a98930baa19ba666305)
(br 123
(u 5 8 0x11311b44d1b352368fc14a0a0a99059c163e89a4a44d2513e5ac368224a8fafe72bd)
(br 133
(u 6 10 0x60d04416b2548bf2ad3331166263374356e13f31167395e8c14c9fc40cc759839a1b41608416d2ac9e4a91039ba641ba4e63ae662930bf4d9321a63fd3d1f206bf5b8bf0b945a370511b5eb4d3e89)
(u 7 9 0xa340c4fd573717a9a8c14e5318eb4c4c9655c8992e66227e6d2cc69951173659fa5e930511b4a8a35c839a6c5ea8426d7ab59b827eb29aaf5a626f3f14d25f5b8dcd44b9365b85b95cb94c937116b94fc84a293b9b8a321d575ccc60a89))))
(br 96
(br 148
(u 6 11 0x4aa64a517d234a1a4a622661a2851f22f039b8990de4ccc50da0afc8189f09fa4c5c4fa2c4a972999588b45c24eba4ca2f698f856a7c1e6fa45ed2a586b4c4c827d7361266561352ce9e8b2666305)
(br 152
(u 7 10 0x236892a42f5a65f852afcd337ccca08499e4b9225a610289137448aca05734f82a2c8e94a102895e8a5112bd859214343c9522aeaf44af59efb26a17b1b43490a1b0b7d8a2a6e5cc2cacc6da6504282952866a572830d26ab95f8ac98a812e60a99)
(u 5 8 0xbf34d052aa34e2e89226869731517286c2c282995f90d2931b126152974094b3f1594bcddf6cf)))
(br 92
(br 152
(u 7 9 0xd31f7351a6194937dc743ee2a449379488b3ee6a8d2667d84592b7dc2c285a6475f7154984588957bed9ebd2b24de522f294912953163a42c85942931f6cf9aa64938f742e3a8f82857a5113e818a88f97a8910b44d3d3224c44c2ccf7d867de485a7f293164b05)
(br 148
(u 7 10 0x2244691740aac991266984fb156a1565aa061a28411d036116b5192d2c0b530d445ac84a14c892a4ca1468ab0b0da64a62a844499eb540cdc2cec29089fa7c4989fa7a2c3153eb5242999592b0935999f6116681a4449a864b05)
(u 6 8 0x812f45e9330b0aaad53234d7a82c7c34d7a4960a12efb4161620a81102bd8aa4c07b55195f608b9aa656a0af45bee0acf)))
(u 7 12 0x21a50cdc22ca122e5aa266f1f04fcce2951628c9f99c0cc839fa2cfeb5a585ec368250457c75f71524a5557e43525a0843526434ea44abdf70b15550636236a322d6a27eaf24c4492a112bd86a2df6cf)))))

set_option maxHeartbeats 0 in
private theorem b136 : ClosedState 218 (0x402000140000000000000000000000000, 0x2000000000000000000001151fff400000000000000000000000000) :=
(br 123
(br 148
(u 7 10 0x48acc3fab4508920fe7b34ad493a16b920e057750c1aeaa26d9b84dad434a0e40cdabf1263face4a27c85afc858f62eacc4dc92c141a943d98e2b47b4f83d9fd66544891023a87f3692536b115a1cc4d9fc9758972216a509b3fa857e99)
(br 164
(u 6 10 0x59a849b15a990ff2e63e0b635a34d326c5696ac5918a8a3444a6cc58da7c88869cac9b8fa36234c534c46c8f3ca6e46b1)
(u 7 9 0xac9731b237251668d89995c344f8ff564f22b3374489f5c8c125d331f18a4954a2f44b6b61feb192da4f210796de486a3e18eb192da53223f455cc445995b4956217ea52d2b14489708946a7d721ec5fa9463ab431ed2b12e53331)))
(br 148
(br 141
(u 6 8 0x27c69adc998fa248f848d6d3fba84924444eaec1ae9253d6a2c524a28d66504449f48fcb6b647d251064bbd67e49646b1)
(br 147
(u 7 10 0x2dc9b4ec528575051d5b93b4f841cfaa322d56c5083a0e7647c834d8ba95a8148c4c53fcd91f4fed71155ac4b494f4ee0e566630b14f41a6e4fc55ed29fae63e48e2613f559176b52c59ea2b4c2e6293)
(br 129
(u 6 8 0x2b462a8c2351d498bf628bf47e16a51364744da358a0d34c95c8d4989bc7e16b726e478b72cdfe28c339a69b8f8b706dad96a20cfe9b2daa8a8e7eb1)
(u 6 9 0x52cbe1a11158cfe0e1125f8fd6c56e3f490b96995127e9b2dc83a568fb4d6252cc72564d96f3f12f868abcbcbe84db6cfe5627eb9189b2d6e3ed3498838b98fb4e1721))))
(br 133
(u 6 9 0x1130d24a304b38fc0c5b94d11a7ada5664dcb960c9c928c12ce3f1b11f819375a48915663a6431ed2b993cc4638c74f95634c8fc6d12434ab07552a0ec74c844a6445a7c69a4d7321)
(br 143
(br 141
(u 6 9 0x2835914b4914d0fb3fa4ac43697f4c8b915cc50b49b9724713f7fa0834c97bf89f30d6d3f16e282b723d369289)
(br 147
(u 6 8 0x13b14144953b4937aca0462925564f22c532ab040a5d562428b448a6a7e62d57b4d04ab89fd04b11cc8495cc526b9)
(u 7 10 0x113491130d09318a69a4aac545624ad124d455adc8b0fe4da5e7e156991824bae41570725d32b10ffada921464c8e445d5d728969c84698a0ded5f0b2d053149ae4409fe1a6935cd265645838a24adcdc4de622269281089a0c353703)))
(br 98
(u 7 9 0x24aab04ccb623032232704cb06822c497a833f48e931b0995592d47444896c8d333113311818990c14c9134124a4d6ea4970253c7acbe5b498dd6c162448454dd33318184ccc64e1428926a97a7e91d263751)
(u 6 9 0x15b4c43890b2109790a0e25f2198a648183cc464e2244c4e644d6e43692364c64e49cb712ed390ae448e0650c2acab5118f2d16f3f1fed39093f222909f447cb63749))))))

set_option maxHeartbeats 0 in
private theorem b137 : ClosedState 218 (0x402000040000000000000000000000000, 0x2000000000000000000001151fff500000000000000000000000000) :=
(br 92
(br 144
(br 133
(u 7 8 0x287071131f2530d23e5153583a1b792aa1a65355f6d8f8c28d340cbc56eab4786d04578af958af34c69af455d5e69a2e5e08b57d564efb2961274b9889dac864a8eb13181952b57ac44b9668192767a76ab25)
(br 103
(u 6 9 0x40c4b95e8b23620447d172f24b4138cd452caea832b0979598c2845052640a5e567145c9c27516b7)
(u 7 11 0x2ba9918e41cc241cb33ec9424d325a869cae832916131c2dd1227f2749a2df71505bd56825553f9284fa9a599828b0b3b2c943057e25d5a1a69795d05262cd2512e995886926469869d96921323955eaa08b4c96e39b6d05131f)))
(br 138
(u 7 13 0x23e244a3594af95c444d6528f84fb045866aa4ca461cb655c4656256818446c32bc2a045141aaab61959459faf54928a60845488c33598a2c58433e574988ad464871163115ebec4d5498f8aba8a63cd4fb2065ea9215b619aa2e6341)
(br 123
(u 6 8 0x13260ce4162bd4363e18b3f92c4492ae2a4a4e435a64ac51657712969cc36172921a6385b244c7458869028b21a99a0881a1a9131e4b31)
(br 129
(u 7 10 0x1324958a16b2b16b2567c442235d4589ad7532314cf5a860d045acd4c0a8b490ba4c88b60d763e17e99132b58693716a5b4bf16b6131a5ae0449da5233f92ca48594f49d3f3091f0b6cf4948fa174f4589f94fa3b1492ca451895a8eaea2c7ca2c2d3331)
(u 7 11 0x4361631583390b76792b31c9cc358b110b5123259a90b4d56663ca49891f8891f2f2aea9f299a822ecacf4a4446bb1f045d959e4c6165763f2b216117318f8b594cd566163110b647d0b48cc57a22298ac424d5998c2c9890b83ca58f27)))))
(br 100
(br 146
(u 7 10 0x2d59e94c6c2cabd679352f4c785a222f485b1e63270a9c7c938c79bc2e6250ca1c7ca8cdca98f658cfe53030b33e9650d386a744fe1a4087d59ac63e2dc59902ad2caa1678bd31ca3857ac72e6315a41cfa18f6540c5998e4d18e6350d545753a2c853568b150a961721)
(br 134
(u 6 9 0x8b099216b594c0c33cada6f0b9cc6c0ff534be9e2a7115a8a48e2ab6992985bdca4a6e1325908356e167dae897c2df721)
(u 6 8 0x29e8b2529914f45863bdd3218f157dd242d69253ca4ad652524fb90ab433d1b88859d3c81ad652f5216456929b82f64e47e070b18e81d3d322570b0b12b58f15042c528b44c85f731)))
(br 96
(br 76
(u 6 10 0x27c93a42bd2a694a6f03044c863e98a84207310566aa89a0c863e49d3985bd4ae8a39a847ebb291033181b1426890c2c5fbdcb22169716e51a0cbf449393dc53e6294c0d8b0d)
(br 125
(u 4 6 0x44885c8467c6e730d10d2428acc512bd)
(u 7 9 0x253211214fab4c5044c7e42f51159a8894a607310799c8ad94855d3e5d13e8123ebd44c3426e899893132c93cde72113352cd0d9486790d62ce49694226f0362ca6ba18a509a417b2740e6e7904e974815b886a425d2b2a1926814f847dea86c841430b93a2b315ea26828b)))
(br 88
(br 144
(u 7 10 0xa49a469a244368e20cd34fd1218f474b8f51ea94c8eba990fe27d3613e690c74c9c44c96440a261a2644cca5eab52162657a63bec69897d448d83ea7da71f0c7af8c7c3d1cb242c41c593ed1e7220e3fd2f1f12e34d395e57a15a9763d1d3325)
(br 148
(u 7 10 0x15d4e4ad0ad63a1b4f1ea62858656c53d60620ec53d58e062926c288c0e1ab5044d24a49b60618b496390b2465a8b5d45070386a645a5666390b217518687a87d62a16c78d8ff47c13ec7a8891d86bb37122092612671ab492b3d49b5acfe0725)
(u 6 9 0x17a717bc948392d988c71b4bdb4a6426e1eeb71b86ce45a8c77d8992d5314ac67c960613f869671f07fda67ea8c95ee13ec534c3d56a3b19c69846d3cb21b45ec8d323c9f63749)))
(br 76
(u 6 9 0x4ba832118e81ca456a622f4948b59bc0c9ab1e4a4952947ca9a833513e3da6e1af713141e6a47c2d6a29194b1b868b51374fc8ca517f3181923098ca66b27123a3c6c83a6292bdd8ec5)
(u 7 10 0x49c929fc63a06c51257b99e7922aa8aba7da4a0ff1513ef72423fb3ca885acae2ac5348496a2f7287153cd243f9ee1fe8dd259e11b34ad45594ac762ce40c563d3d1601fcf66962a7c16765348f64fb3d6a18f512baa8c0e4b29))))))

set_option maxHeartbeats 0 in
private theorem b138 : ClosedState 218 (0x6000040000000000000000000000000, 0x2000000000000000000001551fff400000000000000000000000000) :=
(br 100
(br 138
(br 160
(br 134
(u 6 8 0x710b13ba0c9523e40f12bdadc568714a8952ca3aab52609338dfd490de5ad6d12d310651d170de5acbeb60f2713052b0b)
(u 7 10 0x93b1c63af4408409bcb5ad93f2f49f8a37fa064a47d85267670e2b51fe8b4ac0c4cd02156bd206b60ba911668d2f4498fb2848615caf59a064a0a3228de45a4c35ade89312358b315d33b79fd2b1722e948205f7276392d16743206b734dff49))
(br 136
(u 6 8 0x15f18efb16a28b25162b5af858aa4b2962c77dcfc24d1a2a563170c71a4639ec2cc821052a8d3f8951a47b25263a35261c4b316a7db1d6349)
(u 7 9 0x91a9b891836516a7dcfc31e1642df72b040ad6e30d10b8b87db1271638fb0955c62f0ba288bc2e3615fb2ccc2166f21645afc5c5895b25616fb86cc44a8569844192a8b999392b56a09b5b254a4974979634d05f58ab62e2072352e4b29)))
(br 129
(u 7 10 0x2563eff31c33e3e85c9491860a4c5ba16cf2c49692dc4aae898fc342051b8f9454359e1bc5150226e371f33c45c39a89173aafc4c90622e6f0fe99ada4aaf85cc4468ae15ba0c5c116824951b1f4982351695c7d0d678af23eb31458fcc48fb3e165253714d5aa0cb8a9254c956329)
(u 7 12 0x44d063f0d21b0b094b3e0e2acb2ca45258e4ac9b2ad52b111ecf88867c9492ce463c448bca415e755598e0a945e8a8131c962664d52b45e8a811623aaac97b1c5b3185c9c1374590d4ca2f3115b9489915f1798a26163ed29445631b)))
(br 136
(br 138
(u 7 10 0x204ff46c0febd1a631556679a6b21f72b12aadcfe7213f4fc8e52a10f21433cd6424e79a288ba34b58dd24525662cca4c5d032991846d8e3cd645e8469658f497dac44a656af840a7ca289fa7e527f13f92a2e930f24691b25d6ab191849a3410c974785a8cb32d645a91b499fac5f6a9)
(br 141
(u 6 8 0x4d4608348c154a7c60a666e3448b89fd153999a7e46c526250854a5d6a18a7b30451d52977d8c4aa4b6d6441ca4167754685f5ad2646b1)
(br 147
(u 7 9 0xb351467a3c58b1c598758598a2d27926562ab25647d29498a4a82b4a7d8ad3145a39492928bd142bd62ab9989f29e9333c2d692b194c8c948a9cc4c18585b956d12a49c8d1949321b4c154a7d8a3047b07eaf93e9758822d32b513e45a859f37)
(u 6 7 0x13f6927f370d2142c14cd049b93f91ca47d9394a542284b511e2dd359fd0532cf095a5e6e55c54ccd3f9193d0fe4d865086b554ccdf6b1))))
(br 104
(br 148
(u 6 9 0x2a5a6b72ac2d56e12362a171b55a0483a1624e8dc2d5649d1b0890baa362927035ba3441d562ac4990785b4d6e217032171b5fa642ad2383a4e23ea30a39ba840aaa326e7e96ad6064b47fc8e36b1)
(u 7 9 0x5b9571b10b9390b8d90b40e828d10b93862ce5318d91f90881afc699126293130616b7a0a644e5564f84cc0c9ca741a70398886b4e42898f84491b4ccc48dce616bd14d96903a090b07f23d430329a42eb31b98838a2438aa42894299189449334120641d2e12f378f9031530799d6642b1))
(br 96
(u 7 12 0x10d99b4e2abd040e6ea10276172745516d323615e892a62afb5e88684ba24795e96554bed6210742d3b2717e50c0d1b4ccc48f99e554aac7ccf10d8f99f414c93326ea109f24c86a751599b4c2262a67bed7a112548aaa7f0d4184daf4a94bbed6321)
(br 88
(br 144
(u 7 9 0x86841aa65a99094c0d3620c7191894c0e6ea115948e0e265feab0a94c8e248d2d46c4c912af81813e9991ca60e2dc4ca4a594e2a97fad4136bd31c868a49c62aa9b293f22499a082a60f33091d867e57c56b2fb)
(u 6 10 0xaf6395218eb5a0883d250d0aba4c5e5a1533f45d0d91c5416d9fa2f237fc6c3fe92495025b5521149ba05421234dcb286841976929f296918899ba04196438aa0e44aa56b03))
(u 6 8 0x9f05183a64aa883a75331f20627e0e226ca24707ac8d34de3e13e97d64144e3658aaf427d5a3a85124d3329))))))

set_option maxHeartbeats 0 in
private theorem b139 : ClosedState 218 (0x2000040000000000000000000000000, 0x2000000000000000000001555fff400000000000000000000000000) :=
(br 123
(br 90
(u 5 6 0xb1112bd0ea588492072552ca42a54a10b7f184949ed3f11)
(u 7 10 0x58acc0ba7594a2207541aa5320899cacd7a2976925242e6e65085996535513e13242a4c9ea0e162444a4fe15194f72d52afc4c4959361b47f3da5d622b49b0d220e163dafd4a0bdaca6b3917b4114a295824cd632921656e3e1853199c453ed3))
(br 129
(u 6 8 0xc52f41fe16a516e0632d46d464fd36b10949fcadc7d622b51f42c2526d22526b15bb4c9497a216830675ba6c62a8d32129629a51d29e081bba63299bc2d4abf)
(br 141
(u 7 10 0x1412769697a2837f8fa7425b315f95616a5facd313a85ea7c4d662bf14ab544c2c2a5561135b0a35b9533f48d6a5444468e8faa52e05f99cfc4bcbcb7ab699a169f1419fc7da6b1016d4a9acb6720a9918b544ac45595d3057e99a093911ea91565fa6622c5)
(br 144
(br 133
(u 5 6 0x835fa0e7f1562956a51d075fb1c2f4ab8ce93979634ee3ed3)
(u 7 10 0x5051d03ba965a1573ad5426ebf69a95272914a2dca0d467e5066614a930b55e94a8969c7c156a9638652ac968b72a67eb55192d1129b0ca5b4b6cb496d4486338754eaa52e075aa96a4dcaad6d4b2924aaa9794a6cb3313b9f889adc7da6b1))
(u 6 8 0x42a7cb544af42a6224451f059226b30b9c83489b5b25e8304962a6641cde52a509728d5714aae8d6b59c8832744ba2652b1)))))

set_option maxHeartbeats 0 in
private theorem b140 : ClosedState 218 (0x242000001000040000000000000000000, 0x2000000000000000000000001fff440000000000000000000000000) :=
(br 95
(u 7 10 0xb62e4a535a1c9f05b4facc0ef1f958778d82ba649f35a8c2556e1b54a9b14a6484fa949b9ae964d84fcaf6f14a64d6d1f8d91f2634f1f22f929becde168323e22b3f4dc25d5799a2e5ba58ad96d362df4f4de162533334499d065693)
(br 130
(u 7 10 0xf9485290acdad4f9ea4216a61d843e6f258d59b5cf6531f0459373fd4f59448a529cac9598eb0d72504c39489b9fe8911f9aa42b94ccc44569e22b4f4f9297f88d89765c9d9e2b34330cac9865654f792863e67b6b17a7cd3e3f19)
(br 140
(u 7 12 0x14b4f14b1f2b29f29e7f94f6787cc7c7cd3e7a294b51fed31729719e2053e83aca1c1864fd654a0a9906aa8ad64267592e8d7655e87b30d174cd920fb5913ea5455f227cff24e43b3e83210ff07e9613e0fad452b2452a366e2de27ad41c9128d324b614b45833d3e76cf2b2408b552a7d06a3)
(br 100
(u 5 6 0x4dc4a61b4b0a5d061a47e02a315a30c7fccc455ff418685662e99c7e0321)
(u 7 11 0x951522f52b4b4f4a3886a63337f8d14ce3f2123e7f8de3e5865e8f912abd9ba844c8f95290126280a1b2926280d64a79299fcf50e4a4f94a89f3fcaa84c93e5b1f90b4c2e559808203595ea243d5062035944a6452ae6425048089dcfca6bfe1b4b27a5296e42d2b4fcde52b5)))))

set_option maxHeartbeats 0 in
private theorem b141 : ClosedState 218 (0x42000001000048000000000000000000, 0x2000000000000000000000201fff440000000000000000000000000) :=
(br 153
(br 79
(u 6 10 0xfb1260772ea0e367d8ac2f50643a2c2fd2614a872fc1f8528e44e5d4196c5290e4ab2c569721750617a5d29596056490a28c8d446915266b)
(u 7 12 0x811526928467b2c8e9214a61a8a852a6cfb0bd2a59ecb13cfc4083f8d643c84f72fd5254c449acf75e8bd4acac698bd2953633d961965d1acbf499dc4657a7c8838684997c868f98c8a726c717ab3c405366f908cb17247c80cbd366f358bd4a865b3cff25a8cc7d0e8b))
(br 143
(u 7 11 0x6b1662b20a8b07cc9d1b458c90f6999588ccac7bbe6d6a726a8c90d94845d947b42caf93241a7e424f50d466d621b191332914a2a7275e93f21bcad422b216983e91b2ec84b0a7b1321c95968a10f99e94395ae60a4ad1b13b90e1c3e60a7bdae32c3041ba8f9af8f925b354ca3ad1)
(br 159
(u 7 11 0xada0a2b72f86c851d46c4c63a1332b86bdc4ad867d9f220afb98931a0c54b0a7a5853d958209071546d1d98897a0c499929986ca4bc893689271931b84852ca5f7011867d90d4c6821fc529926b1f69380865dcc64cedee07badcb452d6a7d915a0ced9f13)
(br 147
(br 103
(u 5 9 0xa58bda987b1310ea3dc657a83bd93c658b53da7c9890512665c86328b)
(u 7 9 0x8c886c707c8aeea4ccac4ca3a6f04352d8e599159588b14c45acc6b0c38a89ec149585cacdf5f0ee4655f2331d264de17ab32f8f51534d602bd27cbc658fb1972926b013f8449ea5d0be95859ee2d69a9742e4f6459bca53587d9740be3a12453159ad269f))
(br 141
(u 6 8 0x33c348eea5142c919ebd0fb9790133e6f1d05ecdd3e2947aa7c4f87ebd97a0c4065a0cf97a8f2d3b87bc34d14057a405ea99)
(br 123
(u 7 12 0x10d4d52b0f995a76659195ed14594e6c38959544913c659419d8acb29cf265942492b2a89e256bd32ca0cec5632c95d94e793b4895af4cb10da0ceef64ec1be565513ca0dec2832bb29cc5e9969d96edf212764c616435199791d4c62617ca121247632bd32e574b)
(br 165
(u 7 12 0xaf97f2124298c4c4c915af97f2b25642d7e07f24df72909394a3b0b4f9131f30b67cdc2433b8a92b94bfc202bd8c9f29a884c04aba773125a26e833eeca808ff5062b191418a99ef590915277298695f4a6572f)
(br 105
(u 4 6 0x2bf152430b3fc85cdc5062a456de42eaf2f)
(br 171
(u 6 11 0x5bcfe5f84fc2e6e7fa5e4052942f260963dcbef6431fe978ff248ff1c4868b25e21641af9064de3a5b)
(u 6 10 0x1acaa27cbc4ae6e2f65e4dcfe27d145053b979299b90ba3c844ae8e4b66e5e509979374bc65d144ad0ba390b97a6f21c990c2562b2575f20e8e2169f9b93b4ad0b9796c2172d119bc883a0c565f7b))))))))))

set_option maxHeartbeats 0 in
private theorem b142 : ClosedState 218 (0x42000001000040000000000000000000, 0x2000000000000000000000201fff440000008000000000000000000) :=
(br 105
(br 138
(u 6 10 0x2e4c7254810a72e5164aadc1732145890ae462ca51963a94448cb949218ca7c3ed46435020d30d458b2a84539073b63b24565126484ceff218caf49da322f4a7cee56f9)
(br 165
(u 7 11 0x7ca530d0a7aba7e63c6c2f9fe3e52b37c744bdf31901fb78cb63a7f172627c8cb948938ca7c9f8763b92f4fd163dd2995a2e0d32d2f53e73202868ee2524a58a809a65a1a2997a853a7d9613f0b1354fc057a4f)
(br 57
(u 7 9 0x47d1723e4f10527dec5f91f2791f23f9f7bd1427e3e8b91747c9e2fc85a3e4fbdcb48692b8e853def2b8c90d3463f5725e8297e47c53cb49e17b053f90d344bdabc6c3e5024a9a25e82f656f90fb9692b8fca48d8a795c653f6f)
(u 5 9 0x10d23b01049a5b2b86be42541a53eadb091b9ea0211ab54d4a586ca4869a228482a4df319))))
(br 95
(u 7 10 0x9927c14aa91ce367ba6c1d55246cb60eb1b8f88da95ea8325a7aa3e13f3313f1b16e3d53f6f3982dc9f3985b18e4f9a49f2d04f4cbd69616a8bc7e2aa312b5198e1d4a322e85b1e962de4ae7e25a7acfe96a3256f73984fa8cf714b8bb1e2a93)
(br 125
(br 81
(u 5 8 0x3253f2963464e1acc328e6495c939f97c3989dc35178a87ac5e4e7f115328ee2965a7a9269f)
(br 99
(u 6 7 0x17a7b28e1ee2e02b90c9ebe7f0a79bc3f8de2b9387f17aa79be2a8b1014a5065f4de3d502172659ad4a9f)
(u 7 10 0x25e4d82b4f88b8c7c5e5ea70bd418de4088d49a7e4e730e6549ea508951522a67f219982560b2b45cb7a7e277934fd3f21939fc6794e5b8bd4f90d4842a65e6b256661529b0a952a7e7e12f37a6c4865ea717aa78feb709e20cba09390df41a642b735a7e4e8b)))
(br 100
(br 128
(u 6 10 0xa5a8c8f8196e31586813e8e61c9d1590a2c267213f9ee4841bd372f45aa422d4e1165d0cb214daf45cd420568b5e9272a65ac7)
(br 140
(u 6 12 0x6f06b9090e7f0f967a5e1944f1f3053f89093c51cc3329425d41517270fe2844d94ebd45c6c4ad4ef722a8b87786865285f2a314b949ee20e2ac7)
(u 7 10 0x2534a2d6b2112b47e42414771468b226c79ea842a4fe486aa26caf9fe7a55415cf626153213e63ead2969694b4b4b2166d252ec2053af4cb4507d196f22a54b2ccd6124dc65d2e5210927d2ca915599c5642302731333286b9a8bd5ad2ca928a16489604d248c56830d)))
(br 130
(br 140
(u 6 10 0x11f93af4a58cb3dcbcc7e4e5062b2112f639ee264a109ba2ed6a59419d9bc05f45c7ed6a78b5a4559a0a0e4ef90b91345e9951a22abd5087cae42ab275ea9cdf2b)
(br 152
(u 6 8 0x23a898b91bc83278e74b2b24ae524d4a70d2c35cc545c90952d3750884c84c72f465a7d0609549cd485c8423f2d5391f5ccacdf27)
(u 6 10 0x1279ebe40de9f252c512957cde4fae6c2aa8a0be4a594b4dcaf9be4f099ecac2b493cf66a958b95564224e49d4e26a652b58761061bde2a5e44c94d53dad4f93cf5f31f)))
(br 90
(br 165
(u 7 11 0xc722e530d10d4587318e13e2b2dd464f2dcb4a10b34194a5a5594663af5093a2d86cb09922a398f527a264216699808250fe2b127459ee4f21699a0273848acd4c6b2ca8a8e6454d649c9f212028ac4c4fbde32bd)
(br 147
(u 6 9 0x89a7b0905f95d04409415ec649792a26484cae8217a35cbc5ebdd218c9bc84a52a085ed4d1701cd657a52c86328327e8f88b678484ae8b0f83f33d063dc0ae7721378693d48caf53f37)
(u 6 8 0x4d52d0c79bca5411a319007d166727a7f998afa6f2126e16d1f99a8c13f9b418bd1ea5ea7e6f1bb79cc44a524a50d2b25ec863315)))
(br 80
(u 6 8 0x54a52751099a8ea8d3e42a51a455f3191293a91a23ea37cadc4252a25e909749abdc959b83fc7cc7e423e541979748a91daabde32bd)
(br 65
(u 7 10 0x3d62e9f8ea04a0a34869178e8f5a0a642a666a6846ecb4d86a2ea50a5a9873454a9c9cba46c9d92fa5c9c4ceca13e39399278a9745964e4f9091589af41fccf998f717a8bbd927b593312f2e8d651c9e764b499af47ba4e96f9)
(u 5 9 0x194388cb551665c8ea26e37c9ca90ee6597b4b32d142461a2e5f315172a5)))))))))

set_option maxHeartbeats 0 in
private theorem b143 : ClosedState 218 (0x42000005000000000000000000000000, 0x2000000000000000000000001fff440000040000000000000000000) :=
(br 82
(br 140
(br 124
(u 6 9 0x5f9144989326c4bda68b1788b631298ba665b12fae92f4ae9e52e2e0c2d399a1c137172d86531d4227d964991f24ccb18e32a851737)
(u 7 11 0xd3136bf0c7ac90d31ca921a8ba690d1987724c8b2f0ae952b910e818ba0621c3c8fa9324e8b63c74185158689e9e4a329f058183ea4c8b2658e7b07f9646548841aa4ea18e931a6870c293a068b2061661a83368fb10ed322e81a0d029f))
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
(br 90
(u 6 8 0x459471111651ca44f94144462f51464d98e103889ec834f92740d164d088cdd365b8a4ca5114f839a2d8e69)
(u 7 10 0x5d24c28c7b8a951c450326927373d44984752d375186924d4e2dc207372693626f03216c749a9cde31c81c2c1a493689f24653181cdd070502a6226924e6e21aa37a85bcb4969dcf506939953113283fa8c93adc3f99ea93c845c348bc9c53b1cdefb)))))
(br 79
(br 130
(u 7 11 0xb995a4484a54424da16ab915744657094a903345125d005e7395c252a46495c26ba42489689d4346b24a5317f8c2964849b4d1889a42e52a0732ea4cb750be4222989a6b24c5727c8aeb445cbe42e62b2b14e5ac0e32464f915d8a8ab9bcb539cacaec0e5281)
(br 124
(u 5 8 0xc25d099d644390d02a91722ba5d9ba84d30935092abf)
(br 136
(u 7 11 0x2fe5a5256a9117e891032a57ea104de36830e6bf172b54a854becd3152bf44822c522adcc7fa6f311064588717e41a54e71b5097449da215a7327b0349e922fd2a28489bec41afd5275152255137d8f769929073b7a0693c649b9038cae56a81)
(u 6 10 0x8a464b54886950d743492740d13491429517ea90957d9a62bd035aa04448398b2689525d508930b268a92a111668a24424e6952b22eaa4ea5645d3ecd3292948bbd0d178cad5031d))))
(u 7 11 0xbf1fe3a8b5888a728e0ad116a4bdf6102b79cca988c3429ca35a97e29cb527b1908153cc60b03024cdead23e958297ef922e42e062d502344950a1689a47d96a818e90317e112d15a8399fe8db454269206222531d5040e72728e6e8db444c63a4c617038285c97e9506d39873948835ca85f2b7))))

set_option maxHeartbeats 0 in
private theorem b144 : ClosedState 218 (0x40042000001000000000000000000000000, 0x2000000000000000000000001fff444000040000000000000000000) :=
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
(u 7 10 0x63c9c09ea369b0d998c92f51d93c042925ecfe66254a727b4914ea4b1c49ae65711149a0863d24446925ccad0da7882cad0da38a9414639598dc4488ab2a520aacaf67f310c9a6a822768ea2281126a55c8399161175f3f8a5112c95785ed643fa953f270c9448a53fcfd8f21))
(br 130
(u 6 9 0x172f927a9a852ae64214b5914e45d85f31f09329d722bab990811f52a9ec2b97c8af29e15f4f5cd86532b00f31d4abfeb20a740ab4aba7e30d0629d5e95948a525452a9c2554a46b0d7331)
(br 100
(br 160
(u 6 10 0x28411b16d6692ad0e20ce49d5d121359ea25952456a0d2489c425e99e04d2a2a251a0944ccab451a55b0d09ead4ad86a4e31c14e6745d6a56c365ef5)
(u 7 9 0x26697a930d02cdc54986c84a2838a961b2923651422ccaa5868a4a958f011023d5fe243493d49395b97c058e4bc52cf5491454685e5166552c042456a0f2591954b2186d7c7a9023d512508693d56a594889f27556843602550196e24180d151b55))
(br 105
(br 160
(u 5 7 0x8d34ca45152af91494a881ca41dd3f494697b31044b1eb23fe92f5)
(u 7 9 0x10d09f8e97b010f29a9492e63a1ff495657b31172126a586be445d4531f4fa48a5236622d45ca3449a961b290891e6b2644b52567fa8498a369224229c45a4e62a55c85ec35f35f02b53e69a4972262790f3490b5aca257a113590d244d24b98884ee5697c35f355))
(u 7 10 0x49d592b286d244094ab905156692295730114fa490332e1b290c77a8534d21f49146ca61b4123646917889f256549263291494c50d94a348bbe43d9033d50613f3318f1749a96962a48d3e43d4ea4c51ab7037cc4f53a93146a7e82bf))))))

set_option maxHeartbeats 0 in
private theorem b145 : ClosedState 218 (0x142000001000000000000000000000000, 0x2000000000000000000040001fff444000040000000000000000000) :=
(br 82
(br 99
(u 6 10 0x4a8fe53a32c308b5394f4983f94e8b9b88b8ca8425cf60d615c9c9745ad430c8b24cfa25c9322d4ec91173d926bf12a4592e538970de4fa2cd612a7b22cfefb)
(br 92
(u 5 6 0x35a2c49afc458a7508935fcdc4352e19516fb01f73bb2d664319)
(br 50
(br 148
(u 6 9 0x3ee4227efb86a5c8ba43270fe2852a25f0d45d160c24bccc4b89e834fd2c3ecc36784dd2e833a8a31f6973583ea0c9b30cfe46490a7efb45aa490a7a8c8a79b841a669f33e9703)
(u 7 10 0x49cf713e9712e7b1272a4fe9b09f1a552a315245e961933593a2c3d8834594e1595ade45653f332334f35c0c8c91396a7e8b853e7b3727b194b60629b853d44deb2bca2e2b2972a5f76590c6c4b62226b794c888bed5228aa940d930d))
(u 4 6 0x538c92fcc34b129a787726d925faa46497f03))))
(br 94
(br 134
(u 4 4 0x4d48493548ad4449324d61295)
(br 99
(u 6 10 0x1069724c53a64989211927dd54ea554659a9217a8a70d6975aa2413f211172f2ea84143373ec32cb6124c857bec37ad51295)
(br 141
(u 6 9 0xb68d44d0891a9192249a731944488924853a24e6133592b33132d5454e32089acc644fb4e42f512f133212e91d13244c843992f2f358acc651d7bad47a83296b594482de3b491a65ad65324761295)
(u 6 9 0x9f07f25d4e7b13e2d49f4ba0c2554e2dca7208b2c84d28b25e7b844d66429b09b1423ed365d14e449366b9089ac9e264d5ee28450a9c4ca7d2a73))))
(br 70
(br 154
(u 6 10 0x52c54cb4aa8d13e9179e92a2dc84a8c45aa4cb370f720693cf44aa7a73212659b90b13e2fce632c5e97290a2c7d9260509aa96f25ca940e6e44e5a45c619314fca6970d17e25d039b9a6b9)
(br 74
(u 6 10 0x1324fb596e2dc925f44cdace62ae69adc0e6aa5c68a935cc742e4a4a9b37c29474b4a4bee8a4b44ccdeab112c22bd03ca854cfc8ec5c9b8b94c51da5c0f0a4fc7dc5e8b29)
(br 90
(u 5 7 0x4f96729237490b9599144b622324299368b2229f94c348185ca7e22d1)
(u 7 11 0xa9122652ba122b31ce921cc6554c6c45c5fa7b03ae8911ce92195532915234c446921f552491a2738d81ad731132d542229f869660735197311688a9064d756668952292b32a652571128b9a2733a88bca48691743552c917e17ea98ba1a1536968c44cb45))))
(br 90
(br 100
(u 5 6 0x9926c29caf1b1123ec344c8413d5122bcfa8b07b448f52252e2bd32c7)
(u 7 11 0x172c3035ae52a093292e52211439aba93b44f29f0b75663663868adc524d13ca7e222dc20c9126921244ca1e5429f949d48d8951fc2a8ca8903db1d12755790d1ea48d247d8566bb374b63e11495436222441ae6f5981ca49a12b292aa2ca424ac7484a3a5ccd54299))
(br 74
(u 7 12 0x2fc1cc974fbecac8acadc920e559398848a2aca7d8e4b48dafc2453efb88832c2c571a67db0c4b616a59177d8fb4b68a2132d9aa7e5275065bea5a25a6f0ee798ea221033ccdd554b4bea5b294d48d8a231cf296c757e5f52d0ef350a23ca5b1d699494a4aac7469a5a5e48b2627b9bcd54299)
(u 5 5 0xa11a49bc4434d118da64a5850b1e7a2cc35aa65ec9))))))

set_option maxHeartbeats 0 in
private theorem b146 : ClosedState 218 (0x10000042000001000000000000000000000000, 0x2000000000000000000040101fff444000040000000000000000000) :=
(br 74
(br 134
(u 7 11 0x930ab4cfb030a4da67da3497a7b2d2fa0f69a4c8a3ae50946889264848fa225728dcaad40bad37c94b13ea5ad2d34084512696a96bf152a5bed324b49fbec40c931085ba24cf17e931e95b371274b46dd49f88d2fcb5a588d09346afc33d1a4cad66e216bf52e5b35)
(br 152
(u 6 10 0x4d465085a6509a589927e82bf18e1335d25d4152e5681b4c42e56fb052e4eb39f85993f279a89714149d2e56224a72b2c35060705)
(br 125
(u 6 10 0x24c9689324e678a5538a45399641bc852e56a724d42484a2c5d133d0cf8d89f4bcaf24e39aeaa2a4e2e2572f2971753c615124dc9e1749)
(br 143
(u 7 9 0x40c529736120640e2f3d0b52e6c228440932b5a4885ad56b575179ecdc3a8a9ab3039e8565218d9245711a3a93273a4cb481a8aae8b5206c316a61ae6c21575395754d87791277c861d66076b1f34f256b097240e6e2fc93b9d767b05)
(u 7 10 0x1372bb0511d1378ee053e0af53c154a0825f9a682a4d7361103368a140d324269621375a090b2176d06d4f839a8533099b9112af0b82cf453e2e6163a24d7e5a885dd68224d03126bf0995396111746d75269a911baa844cad66f49)))))
(br 82
(br 134
(u 7 10 0x4643f8d265cdc568b665856a7cc74989be548c8cb24e6f65ae9847d8831ee7d1c592a91f68c92d5c4979743e8cb21b69fe25b212ae4994f2f3de769712613f374f54f030d27b8cb40d4e0d4690693092e7d07627c92639c48c91a0d4833cae5274b)
(br 140
(u 7 9 0x2a4574c2c714257996f91462e96a4f9274cd96cf065a934b8b8cb1f4716388b10322d2445aa43091738be57293296079aea2c194f2818b84089336d74978f3496381e53e22d244f9b465a06061035ccac82a5f3b32df2a7)
(br 92
(u 6 7 0x12b1ac117058f9f6cf12e0c606117053489f10e8b50a9c45e5622d4b698bf13e45a866e0ee63a64a7a2e0a12e9f2a5f693)
(u 7 11 0x52d1f7f94b3ed8e29c23e8b5399426f5db68458faa77db1e7a4d453c0c7b94353926c798a849ba2e6385d4c35d0ca63a5d4b95849116652063e0539b4ca40c7c36902fb9e8539273747e9252c24cd44154ec70bf4fc0e62ad))))
(br 90
(br 134
(u 6 9 0x8b27c25c489ec65a1d66112911f516c908b44a64448a327d9e11fca922b30ffca9229f7ba3409e6b09f5c8fa617b884ab48cae4519f59e2bc45b3cb722e9f538a58c94b99d1719e5b9f51281)
(br 140
(u 6 8 0x1f59f0327c6494eb314e450ba3a9031729f172b331c6215ab322d24097a4accc77b95950c7d678cb19e4fc0d4e81)
(u 7 9 0x29ccf27c27d4f1727a53b1c4be929e85797223a6150a7dee0af56b241a5721165d50a7d4f2b1354f9054dd0213ead09f56cb692204244694fa8413379909664dd02899e822d324fcdc48481b68819ec15731f)))
(br 86
(br 130
(u 6 9 0x206a718efb085d8657091f2cf1ee31d4ec323e9e8759886d00e220eb0b3dca7379fe1d427f2bb0a3298915260daa750498c2495bed029f)
(u 7 9 0xff2427c86d9ea925a4f98ca7c2436d2a9212a4fac9232464c76488d11a8132845e324b6929f2322ef19a4b24eb450ea13ebf10986b26965240a75197e45bac365a02fa8da64257e21d429f1598f90986b266f35))
(u 7 10 0x8936cf47bc641b4812e67a3ecb9988a49f42cdeeb90fa525127519633451724c45fc36962970d9683ed242dea184a3f3d0cb311462a89132c366f350ca1fcf724c40a6a891124988b8fae67a27a6d16681a244f90224e6ab99885ccac30d9e49c0c33d164cbe63305)))))

set_option maxHeartbeats 0 in
private theorem b147 : ClosedState 218 (0x42000081000000000000000000000000, 0x2000000000000000010040101fff444000040000000000000000000) :=
(br 129
(u 7 11 0x12a46cf60ab97c92d26b0590c7c8f8957f91b5f84763eff11ab982cc45f9924f456e8e8fc865b0d0f62969da0d1649c43ccd9613da7cee1a32d312433b7f846c14b513ba8a7aa55c8234eb55090d96769ead42e51662d86a51279ec163719)
(br 134
(br 75
(u 7 9 0x47c226428ccbc8c8a09933b90bdc56d3b90a3e1927b16acb092fb0a344aa33b89cfc9ea3e16f44ad45ea549ea964228a653d4b5222a58cccc1f45e9968a0ee8d2f66a2a26327c8b5a92a544610a745cf54b1b)
(u 7 11 0x174a514a5bc672fe7a390f946aca2367a4d146464fa498f728d7e232a30fe445471bb79844f51a28a8d329ea4a9115a95725ef71352a92b1b05b4d4aa7a8a35a92b33c084fe2697abc8cbdc112b590a333309f5a9114ac6ede7317a32c4d225654692a1854aa9))
(br 140
(br 124
(u 4 5 0x2e60a44d27a2a344de0aad)
(br 144
(u 6 10 0x814f88fc1424512c945ad444808359b299454d96a59ce6e7f8752d50515a1cd13658daf408b13e964b8e6a29e88146cc31028da7ceaa5)
(u 6 11 0x7a934569d43de8a7a96a89145399fe26697a6e733feca0ca9710639a88ad12e833a89b1529789f82a2d135320a1274123f054685955132d14b2aa3051d57a16c3a9031108153af56ad1)))
(br 141
(u 7 10 0x68a5c256425e89f16a97689ec16b210eaa95689ec452a16b1168a8c4d65a13e9aa7f3706d68c1622564bf2a49ba0a2b49596a5e431f0ad5e88eaf4a4cb44fe6f1168949296548a4af5114bcfc4453e27d362f5173790beca49a29089ed754b14b594b448666a97d8d12557f31)
(br 92
(u 5 8 0xf6d14b9218fcdc44d1f4bafc7c89ebe493c863e48456b4663051a22664467e972be42fb)
(br 127
(u 4 5 0x13110598af48fb44346264166225deb21)
(br 155
(u 7 10 0x12f2132488a42b52624a94b49d5a49d1f3e50968c14848f5263059081a28b93c163e3dc5e8f665a5c9da8e262a448666242fb9fa5c485ea98c9e2265090d64f98f84fd337dc847ac9e122627ac9e1625c4bcfcf721629d9727898486cf331928296b2716aad91fb58977dcfe2273)
(u 6 9 0x85a0b2147ca09923460a7dc4c7d92747e0a47498c9c2f5121f7314a83aaa47daf55a49d2d68c4c82c7ce745))))))))

set_option maxHeartbeats 0 in
private theorem b148 : ClosedState 218 (0x4a000001000000000000000000000000, 0x2000000000000000010040101fff4c4000040000000000000000000) :=
(br 140
(br 149
(u 7 11 0x4750520a54eee7cb24828579674564955127454153e8d0af2853215eb364ad4498b50408cb454b896a2414154654bd145ad444d89b3f94e49d949a28aa0c144bad51223b551ff650d129d2f453aaf40c78ead27cd154db284f89f4b16f7c9845e9337ca5ea2a5)
(br 141
(u 6 10 0x32450493abb11a28d182a3422257accc7649325bcbf223594fad42a6420979e8c31186a943aa829994929e5e27c4f8feb32a244a6e6ebd)
(u 7 11 0x97a7e6e0734fcde8627e662670d3fef64ccb3a921261a7ccded69b14229f274bd7a165aea92932660e36d29d49978a72ce6ebd3593713f330b35e852a7d272f2dd2c166b5648538975acdd335e863a9ca9ccd4acb)))
(br 134
(u 7 9 0x47c56a7c19444a553ebd1f2a511f23711468af19535282954c89952afc88909a58b7a3f1130844d3b88cdd4b0894cd052eb5061282890c2236baa59968a1128d212ad9a828e826108940a5d6a23f3d0c3114854ac9)
(br 152
(u 6 8 0x34e6a424849a4446128182a7c3a884c150241586296bf34ca5c153295111849114d488c15a261975514254655fcd4a197f054ca34296995f9a629c63b0e0aa5)
(br 149
(u 6 10 0x9bc6c415a34105fcde268e8a7c760af90aec766e2aa952d6822e44cb460b210a19e8b523a1ff75a0a56921558ed5c1d66a1d51a2fd2a5ad253e3445a850c75a7495e93d0f99eab59309)
(u 7 10 0x295551494f89f7ca7f3503daf425d2788a7e6e13f3d1494fb4682b50af938ad90b244466a8e89bc6e42bf09aa7b057c93709f9bc6c2257215a5ed65a305908d113e64d7c4f97a5f91b64d5430eaa2ce7a5149dae5a30514e49c975aa662644da369f68cde231f)))))

set_option maxHeartbeats 0 in
private theorem b149 : ClosedState 218 (0x2042000001000000000000000000000000, 0x2000000000000000010040109fff4c4000040000000000000000000) :=
(br 130
(u 7 10 0x49e570926a90be484a42b923a90896a8327898a0889b08c72e6f327959218fb4431c5a6bf2b0aeb1e5e31d2b4d64f1384809f49d5e4f130aec9e6e127275cc7df33d2c62f6d34b921a589518e7f24c4ad266118e7509315f6163a8b3d0934a8a29cc815ea264e24ec724f3713d4989544ae60731)
(br 58
(br 155
(u 7 11 0x889595863a23f799ab442fe22f50c92d3358489740e22254ad0ca63a95f33d1ea2483cb4cc92d5021969712a44d2f5e992a72dc4a9a228495a684ab47267ca7ce644d5f2272f2fc889a222711b488ec2489c47267ca7d8f491497d8f5226a5cd5421671b31d7f31)
(u 7 10 0x2956e4fb4cb512b45df66992b3ec5395ad3324e745292484bccb63e23f2d98c6c52e5a9592b13190898c84ff5f2bc12aa53d926bfa3913064d867a254ff5f2e6af898a2df6af0a125e5a5a54d4c5f69f93896c4cf54c65ec7))
(br 68
(br 100
(u 5 6 0x2b73527a2d7260f2b5b4c345fa7b110a0c356b21)
(u 7 9 0xb5444811132fe6a505114aa343ec814a888a5469cd51a9f0474aa32cd51a2bd114749ab4c81afd2a12ba4d053526a8ec842550d4f47a8ec456a99044e6345328435f72f7a90913ed30c74f95efb4a93712fa0bd490c34242735ba222129540d256abd))
(br 63
(br 158
(u 6 8 0x8d0d346cd49a864cd55a65132f5109889323d50d64ad440909469f20c34152c9ac9d32950f930a9615f88cdd1f4ba4ea5)
(u 7 10 0x3d44362690ad44c97a7c89749e22952962a57e908bf4849b6509a3d696134e631c95dbcbf2265fcdd1f4bd442673731c7ac6c4c94b794a94f0a5989e449d17bca569626f272dec789899c3459c6c4d62e9bb1d7e61))
(br 73
(u 6 10 0x192ad15a234ad2acd4134a1649325685e4ba3ccbd7af5029d16979e8f9309031d89b9f69734d7214e9f27a6f2fd8ea52065c98e1a6bd3985ca1ad331c8697263de4c231c7318f4b17f0349e7a95)
(br 158
(u 6 8 0x324ad0349029f88992b50d37c85acd5024d532950f9938d38192f1031f2bd2e29b2110d96be472237592071119269be4c2a5)
(u 7 10 0x3d4242694f9925ead47c8889ec795e8794ca54a5a5e9092126d945a869cc5215287a97a4f2430323e11cb597a5c4a192b526d4413e79a5a262d4a390d649319aaf4a5978f91f669cc4438a52f4f245de52a61)))))))

set_option maxHeartbeats 0 in
private theorem b150 : ClosedState 218 (0x42000001000000000000000000000000, 0x2000000000000000010042109fff4c4000040000000000000000000) :=
(br 143
(br 68
(br 130
(u 6 7 0xd14642bd7a731215a91d265a297145688a2cae324dc4cd4e6234643270bd6893d4de324dc8e8954cbfe6303)
(u 7 10 0x2628cc743a840916b5348689cd272a51b112224452a2633511930a2e68c451a9f23212a5ac8446cc66a12a34ce76f2332710d3451a5aa5e22991a6978b54b6264d43d6b2b5073096654bcb42d6b2244f5b2c640d44b81b4e42bd0ca15c65103aca063245c54e064bad642c9))
(br 73
(br 130
(u 5 7 0x25c8c9cc6884db44e7370d1699312571981bfc184e21274fb451a0997ccf54a1847ccf52ab9)
(u 7 10 0x4a9cc485fe266ff1333a9cd2f2d1037f8f9868955c90d9689b9bafc9a9039885ea6b039085f9ccae937999a29788b4c4f452be52186b242044ae06ff3a84c9f497af5ea0c23b206ff0c227c8ba883c8c28b9eae54b19))
(br 130
(u 5 8 0x2e4d310227c909f28b9b8a55cc9c95a3225e431b13d8c8a1a5dfe3e5475342f5a3599b97303)
(br 140
(u 6 8 0x264c91651d592ad03ad54f590af411b9ec453e167654bd924857ab52061865e1941cd447590881a043fa7c3295e50a2e7aa5)
(u 6 10 0x7b4ca543d642bd116a51359089f1e4b988ad4908ff2431b50844e627c87590af4196427ca952f2d13540e62206a59084fcf52188b4c2961a0c24bcf6221027fa36ad43642c9)))))
(br 158
(br 82
(u 6 10 0x96c6d0d12b46d374b9378194f27cc3110d212e7faf87d9ed5e4fc848b9025c90589864a6e9786be4378fe49d035798631e5e0cb3746ca68e488a0a614f88b13745dac93a073b09f32b2df319)
(u 7 11 0x16640a644ae1a84a22c90d30ea0f33740c153e4d5051167c88b639d592ad0d22330526646e9e04d23669b79cd039bc453e4348d94d86a2c8d94d86a043e91644b1d92b502367384a7e22435f224e8dc244fc44f93a8c316a1cda69f4084ac763dcdc2de7388bec4d636d322655d038892d8dc153295))
(br 140
(u 5 6 0x7f26e9f14fa5a1c3f95ea32825787f27edeafc8450452d961a19341af6372f)
(u 7 10 0x8b40c485fe9ba84d31fe8d87f116ff2429f9bbd49b8af12eff59d460a384c5c84c76965bc4466f5f05ac74c95193757e22ff90cac2369528e5628288cdc1eb4997c6e42fb14190a5e0f9529849769890d054705edf6432f7d8812944252abd5a82f49b6518422cbda0a25930d))))

set_option maxHeartbeats 0 in
private theorem b151 : ClosedState 218 (0x52000010000000000000000000000000, 0x2000000000000000000000001fff441000000000000000000000000) :=
(br 98
(br 81
(br 143
(u 5 7 0x5644e62268c349c869509a29d0f60c5512b26145ae43083ba1d861c5110bea1459a2ab)
(u 7 11 0x14588c5d2f0a15253b9f87baac429728b93c4c8b94910d2e6673b978c08c4a9292a09864e29cd125e67a2e6f19061a0879275a213a2adb4b94254325061a890d186824ed1314e899132ae056d11eb95089db02690d36d515a251c99cdd2714a5ccfe222caa1142af2c29e8a19cc46132b))
(br 87
(u 6 9 0x95a3e08f92c16c244d0da09c48ca3e5f92789c441a53a1bc7b5c8849b48b55a84227394670247c27c66a2232f723249d3d2864b05b084ae32f72ae9ec4e8281)
(u 6 9 0x28516a708b8fb0c4f54150aac4cc565572f8c8d12864a29461ae447aac3dd1e2865ea795b4c1ce4e818b090f4b2832f10a2b67f134594d08f9c62247ec2425433909b9a47d8c88b1164395d05eea9)))
(br 78
(br 146
(u 7 10 0x23217a3bd7d055ca44328fa4091948d04b28999cc47d65b0ce4fa1cc315682e8e6611659e8d3ac8c5732108f95c831533343909172d331c3d936af2e8b2c551f0ef33518570eeaf5fa8425f0b6991f23284ccd46d1)
(br 140
(u 7 10 0x28a82b3c53e5624250a9c51627419385c94f4f22653d065f15068c9d4620aa757c7c50d1305757e4f6b45893a5f4155861c9d2fa594529e68d34b28afa2d0656f714a4ec7bd16fe03b569815650a52d95459b8750b3dbeb2a2c54a5539512773d5157333)
(br 134
(u 5 8 0x12b4d4ac972b8a442bcaa9aa2a22a8948895d1535454c34112ba284cd272b47e6ad1)
(u 7 11 0x1518a921b0ae44093715ea74482fd6c1466db7a9c82cdd422847722d733d3445066a485722765055e8912245e42b9105538b98a8971f5eea19e9391429dcd5a31309ad857249d3316182bdc284ee40abe7a4d5a31f))))
(br 99
(u 7 10 0x444af1169da3445e428884598542a5024d1653cbe3245c93a5ea70a590a82939288b13f92a4c97a9e27150ab1a2a0d2e3248626f709bc465a97857c8527212688ad1d455a2442a4e832f8994352c52943473172713dafcdc2b6822caad909a22fd427525e57a9c828d64f4d13c8a55fa4e4b0b)
(br 87
(br 134
(u 6 8 0x1d45687946d043a875456821458ad051a810aa5282b4e64b904713ac443a9418a875173154694a91)
(u 7 10 0x444710471366f56844a368a8124a3de322573325692c2cf7b092504bc9e4a75224506268cbdea68f0a17b9251f52603199c6512ab06d4151222a6d155499555a4d5251ee5fc551a23251a4c88a4248a250ab9))
(br 81
(u 7 9 0x67a3e811130d1095090286acc4562e256f768a12bf1375b8a4a05662255647c1163d8fa4c24d1e22b5924e3ef75ca145c9174485ca4c27b5f8ba262a0615c8b999a2cc37ba9423d2f998d14259e1571924f131a284cadee2deb94362a29cf743434a04448da1169342ae422d2644aae3ead)
(br 84
(u 6 9 0x4544adef1347c134408e6759b875b0ab43a97158440e1741bc90b12785a3cabb28a0d162b250cf968679d5154581d6cb3710aab7bc648a845b3e7e9991515a7507588a95ef0d)
(u 6 9 0x2ac21d0ab91fc45e568912f2155643490c954b0b17a4344592eb930d4a0b9ada8b97c6497cad56f72565c845aac45ae54aa7)))))))

set_option maxHeartbeats 0 in
private theorem b152 : ClosedState 218 (0x42000090000000000000000000000000, 0x2000000000000000000000011fff441000000000000000000000000) :=
(br 81
(br 104
(u 7 10 0x11999a8e4967f030f54b612436424cca9d2e332f05b9d9094d841d4d450d33745c9c9f892cfcf624d2da593f9dc4c40c3dcfe1a2b4b5409194ec7c2055a2645f9ed8a08934d65095a834cb4a4a331f065a28a7d064b03469490d64ec5f3dc4c328f6a0c04468f640d49a0c950b1b)
(br 69
(u 7 9 0x1958b3f1013d67e15c42a0692b3034ad67616a658085ac650144c840ce96236b32d81b12c4664e8f95c9fd2c274818cced070316550459d7c80dccb64fc8accc1b67e59d4f9dc0d06272315526924e6f0d)
(br 89
(u 6 10 0xe280a34a091a0e28d1dbfc3d41adea99236a74251a1ed1b5a95c4665226c9fcee1a24ab996cbf52e364466e6515a15c7b5a8b78eca94051a81)
(u 7 11 0x5393aaf0c2ad23654c4f4fe76b51321ed4e106af07a8ed594050644ad42dab503032261a45a96e7621a89a3f3f23f030ad9fcec44e7e81d2cd620632a32c50c22066b4cafc14e699da4a424a09a4eaad8d884ab48d9099fb1536a9))))
(br 87
(br 144
(u 6 9 0x1529d0835a94a2d49d294cb0d0a586a370121a43497c666613d5ac3413d6b19a093f7da24264918c8b31328b5a8819dc1ee32bd4e8894f50ab904348226d03873784990479af8414b9f6ad)
(br 134
(u 6 9 0x2368fa042a93a22a11b1538d044b9418ac04f32f0b38d87dc05111524b613419fc4c2a68258422ce244cf665d05024cd1b8888dcbe02f7)
(u 7 10 0xf709389cfc5ce4e8d8411e45d40848ad4855c84124b053de6a4bd052be41c4e7eb31712e845a37197b92525e4bd27a9c660a46c5c8b38dcd412e81244f7531093d9f73f89af42457249e322e2812464b03)))
(br 84
(br 69
(u 6 9 0x4863ed1236a5a5e90c94a08cb4ddee20471282d197857ec265346430d10334903a58a4dc5413465e236274ba359964224e23e66cb7bc6493a3643834d4d0b9088f46dee2d44d926c50e232af65f01)
(u 7 10 0x29c1ce4e233370c66f7ba3c8096a0ea7356a5c19e067b87ba34feb3097899ee1664597881b144390335ab4d244cf746a4c4849fafe3646c2cca0cfe36bf056d4d3f9985e97f472cc9b9f73f8dc84fe2f490ab52e9b))
(br 90
(br 69
(u 7 9 0x24280acc5e844af45ca156699125242cb5ba74868cb0ce279a6420fba5af63617a34b4434c864e81a9c828895e83ea1c4649284bde1a2e43486593e6615920c6682899083d91b9796c85292204b9979a5a297)
(u 6 9 0x4f4fd2ecb0735392f031035384ea3ca725d9629c7a9129741af42765b1ad2e2063185cd248327a5cf6d107f8d9274fc5b1fe060cb41a943da65eeb3))
(u 4 4 0x344909a3190d1569730d)))))

set_option maxHeartbeats 0 in
private theorem b153 : ClosedState 218 (0x10000040042000010000000000000000000000000, 0x2000000000000000000000011fff4c1000000000000000000000000) :=
(br 134
(br 72
(u 6 9 0x4686562aa44592e5fcc246865a2e7ab513a1dd8aa32268da662272fb99474fd4f2172fb1865908812cede1e4712245a93a4699676af)
(br 78
(u 6 10 0x5e98444a042b4871ec93309554f503590ee308bd4085d2a83babca91f645a046120d14b3a4a9ea7651d3f89a9e22453a26814870225eaf95ecacd4c0d54208c36513b97cf6b269)
(br 84
(u 5 8 0x2b4970c246549408e222c973485992e71204835904325c5a2348345)
(u 7 11 0xaf029c8bb8845a4eae555786144af41e4599854630281071a29ea7957a3422cd60a69ed64f212e459858e27a6151838959409e55ead1013c86144902206a326c2f51240a5c8215d9ddbd1725e4bede8be042f5124f47ba24a325d0359348bed2c45d033302fd6d12204639167153cbdeab5))))
(br 122
(u 6 9 0x1ff3f2f4459492cc44a05462f4815bc97d152957c5c929fe49451a0451d2653031022ea61a48ada971792a4e204bd4fc53d765ec7)
(br 146
(u 6 8 0x2069d22e81c6c81827ab6923fc53e071b348ad4ec1d55b4913b0320d6445d3f07159d3e074520610aa92f4e211aa95098a91)
(u 7 10 0x4855b5512962d241031b8b95963cf451521aa8c718f219e91ba4c4c93849d8e5511b93d6491a49338192f16640d3b6f15a277813484e99416ab6b2c7056a9e76ff90c6449e360893150abd09b8d95622c972065ec6c82b51555e96f9aa76b211232a34beaaa4d420aa4ca9d3168b01))))

set_option maxHeartbeats 0 in
private theorem b154 : ClosedState 218 (0x40042000010000000000000000000000000, 0x2000000000000010000000011fff4c1000000000000000000000000) :=
(br 128
(br 151
(u 7 10 0x4ed514cc99a4a4ce4228a8d2f2b8ab29d0bdacad61a10235b16ab0ab5798f5b14db9840a8cb52a5eb1b8bd541eeb6173211ee1e55f0d9d9354942fd8e57c5d3355d7c3d4529eabd5a8b343546294f5515520a1b99eb171eab2c94869519ad3d8f4b)
(br 97
(u 6 9 0xa90f23d502b514e5a94654a3422d46434ab5488b24e8f63a9409b8fc35214598e47e2e5353b4d6069d)
(u 7 9 0x10ac72f68f2710a5acd445e429295f52e6618eb91eebd14e49df692a96ca6924e51d4d9f893bee6a494fb9d89dc96ee1255ca14929f621afb5792763a9431d4a22572b5b29ec2ab0d7b89eced17928a3a233f147179393d0afc367aa5ddcc8a7b8999832d150d0af8991f7b97eb2d7c86a8a5cd2e6a8d)))
(br 144
(br 92
(br 78
(u 6 8 0x92a2e770fbaaa4abd069b2a5e85869106856187d9a4411867da4a613db1c9785f498c34bd0e30cde494fb3d95f0d38fa5f8b2b30d0ce8bbfcd28b)
(u 7 9 0x6113b574d6b514a214c2c3085a5e815a8c75282f516790bd45a055aa7095a32554095a1e54a1f662c6248902af24ac742a4c528795e9462f55e4be2e4fc5788b31e7f6542df614e7b2cc810453c947204ca0343d34a2d6a89))
(br 86
(u 7 9 0x28f55524574fb63a1a691333ed25b28b2b1cd36d0da34cc7308c70c220c35192ca94d26ba1fe0fe8563d964aa521a47d3b9287dd6c9d94a52ecb252c8fb43512294998c79d9a6321d486904a518e2bb3b869a69359)
(br 80
(u 6 11 0x244aa861b1eda48a140c35523292db4aa133aaa7acaadb6f2269ea32b6bfcd2495229d0ab4595e2936d1873d4958ea5)
(u 7 10 0x29c529ec5a8289a5592453a1a54b6526624c4ecee4b2f0acad4a59f62775dc8a948212faea94b58c86914d564d29d08f20d52638fb30cee2d44f53ac32bd16a52cc347f9657d8ab99818e69a6ddd0b9e8c49ed0b03dd3626fb2925b50619c9353cce1a89))))
(br 136
(u 6 9 0x11ba4acc3dd1abd45c5e98e4d62efb18a2e6aa316ea0fb57db57e5b5550c35c91fb68af31e9f498296d9ecac528aa8c77dd251a22495a9ece4a5335f8524a795b1e7af5)
(br 140
(br 168
(u 6 12 0x29ea78d94fa5cbc9493b5e98f49057d3e52979651732f5e94f30c05a9c461b78968e1ef47a7d94b8aba9297b24a77a7cbd8f2b094a9d25bb8488a330a9d25b288fa8d8703)
(br 184
(br 72
(u 5 8 0xe2b307bca51b54cac7f92b4ee370301ad168725ef75a8c314f2f5193b5dd6516a53cbd5f0d)
(u 7 10 0x95d34998a995d1c8fa9f3b1394ecb79272bbb9ecc093b7aa34c287a986b2564f554b0c15953d3c1554eb6cce1a3d56d95cbc97861a489da677730e060a546853d4ec734ddc54852a346963d94c314e92cbe56a1))
(u 6 8 0x11a61acc5a851d5f455ecac5791b51c0c28e7653c9ed665f0d25e4e4b28c382d56564a6064acc34a692a1)))
(br 148
(u 7 12 0x1252b30d13952696f51f6051c5c51cac5ad25ea2d45ba8e1b4b0c554a1afbb8a44958fb206a4d2e4a0a363bec38ae227f9111b8522f75a4d2deb51292416da2a253ee34b7a87a8a3a8d2e4a1eaa921628cbf46b1df6a1)
(br 168
(u 6 8 0x2f42cc30af6deab3fc295424bdeac724a17b7d22e81d7e3e2cb8b18e4957a9adbc2768129e3caf6aa64481b6df656b9)
(br 80
(u 6 10 0x4ac2e6ab7d1864ae5f4d4d45e8bd5f556415654d45edbd7d5c9fe29e5e65f2b63e044f5133d45ea76de29c9d7f892a9495bd58f71)
(u 6 10 0x14e62bd45158a7a90462d24869ea92a16434f5979c49585ccacf51ee4ccc351c36be7d814829a58abd7c2d5174bbc8b538c34a5bd42574b3ee8a0bf579475f1474b86b16e291))))))))

set_option maxHeartbeats 0 in
private theorem b155 : ClosedState 218 (0x42000010020000000000000000000000, 0x2000000000000000000040011fff4c1000000000000000000000000) :=
(br 123
(br 90
(br 143
(u 6 9 0x1465b196226b64f5358da0c0f8cb41cdc21e5e3fd1a1971961a5c24813cc36f5744ca5ea22f64f3a84493d16ab)
(u 6 10 0x21c5f242ff2bc89a3646e5f010ff9b817cbb93e7f2d898af8d8bd2be5f0d1494297a1fcff5259625d5f2b1377f951978a0cac173494297a57cbeee2be7f2569bbfc93abc5e95e42cbe9b19))
(br 87
(u 6 9 0x47c5364ecb119978a9ded6b8fa268b2270b25e15d732d9090ae995f88110ab94bcaca091617e4b9d53225d4f1b)
(u 7 11 0x30a8413e969c8a130a34a58791426d9c91130a942931b958a0bfe2625f77536328509a9222dc7c3a8cb110559aa851a528870c6452563463645a3432919639027b42a8c9a9090ee509f4ea109aa994554fa0329ae1b65489d51a203350d1488fb65429111f471253194054aa9)))
(br 133
(br 87
(u 6 10 0x2fd5fbdcbc242969bc89d7e3e2837b1260f98e8b97d5c12982d0e3ea7c0c13bb4ab66f8f8ad9d44ba265e4169f1b044a0626829012e64210631d1b37dccaba5c5cd7e7b27)
(br 99
(u 6 9 0x10548490a6e2ea969e64e52d3749cff5f14b498a528a84a3444a72859bafc13c4050b690ee0de6b4bd6cea538525a37911717055add05120d62978556cf26f2fd272f)
(u 6 8 0x86cbc45c9c4a52d3fa424b57f0314e0cf2f2b6bf3a8a7afcff1b08d99c1fa5e3e225031698188942a2ca488597841afa5cde25b031032720a8f905a7c6cfeb5)))
(br 128
(br 90
(u 7 10 0x12715981a4e46d4b8b927af9fc1474193abcad8ae13d12236f513cd649d172831b3fcfc51a26172bbaa67b136c390c7c3449bada3e45c0beb65bcaf41449852f44babd4e25ca5a8c7ab1cb78564dc6cd72f)
(u 7 9 0x7d3a91b205ea8d156852941ec92cbd4a1ac930d6a086b24e5e451ed0ac705c9ed0a2de35a1a28a550f653bd636570fe8146a8c49cf628c8dafc84a2f134691345d27a08570a0decf293236a72265eaf))
(br 143
(u 7 10 0xb9242aaabf0d3c90d5fabc535031064be931b5a88da35461bc594de7b2268d2372f57a9c54e4e81837a6490a0c2e457b286fa989797d2636234a6c9c2d4af3f11a3d8af1b5190d46c53cf6b916a81055206c61be4e8195d5e89)
(br 148
(u 6 9 0x1fd2f0979ed4a17e7146b1c234f225d035fabc4bd521ff7730d2f2bd4a4bc9e85d97b1c97abc9aa8a2864a25e8325c97d2deaa3468313d4cb0ff4f05781bfcaf282489025cc9757cbd6aa7)
(u 6 9 0x11b48a84969278bbd42854a0a3509b484a36611ea7946b1c52897ce49729b2746abc8d90d45c88c6dea6584ba055eb5))))))

set_option maxHeartbeats 0 in
private theorem b156 : ClosedState 218 (0x8000000042000010000000000000000000000000, 0x2000000000000000000040011fff4c1020000000000000000000000) :=
(br 128
(br 84
(u 7 10 0x2fc47b2c57a4c1a58aa30d21dcbf3465eab08d11a9d1365f9164a504451a4bd234ea26d6a4bdea97171928ab458a69f44951e25c6b259575324a4d5f7653484f55c654688b0ee5faad4b4b4ab97a32bee5ea5)
(br 75
(u 6 10 0x18ea303da8d0a528d34eae4077249d4a507940a761aaf0d326d3a52aac6992f44d8e44cbf57af4319562274721c45a082bcbd559145e8ce5e344bd4688b3d49b29241b44f6b5)
(br 82
(u 6 8 0x2f44d8ab45ad48183dae4ab45a8c5e8bd93a06af16f429212da5e8f68525e3d9869654d2f1ee4ec7)
(br 61
(u 6 10 0x47d56d3156c712d47d3a0f546b457e05665154c5017d95350db4d68a1572a30424995edbce62f4c742889af64e81abc2bd3a1a2b908b479f5561128b05ed15188540c90af536b5)
(u 7 9 0x2ac5f8bd55b1c4bd569d057b28bf4688549e5eaf156b28d20ca9d17285978bf46a8c2dc42aada610aab6391310a81afc795793529a9a9942e4d231c8b27ad12ba142dda28d51881d5c594ae45e5e3451b3d020735a08cc5740a1d6a89)))))
(br 98
(br 61
(u 6 9 0x8b24481089a2e7311146579020b51bd1cf745d042be0a143292571151c0c445a63ec56d230957af42ada62369b5a87f2fc2791b2f91b5fd9c7a89d216122f0915f86955d3546d1)
(br 54
(u 6 9 0x222d32ca22c5722245a9a5eaf1961a52f558ab21d86a910a31a66186714461a0d28b086a465288b0e062c291252a10c22287da1d871154897cb50912fb382eb0c57a6ce4594ae21d8634c45a2a3)
(u 6 9 0x12944443652344bd888bd222d1b295c5867229286a2cd1889a44e5a32f1398897a21ca18b87722d57272a5a1e1b4117a3888f435225092f152c3948a9116549a454b0e22a5)))
(br 123
(br 134
(u 6 10 0xad5745693a2429d369125768a6515a222ad2a91f32cd45587326e36d754b1a2975681f6aa344569ccabb2a5d52750619c6523265855333909374b622a50a552c9e5754b3095217a1a516ab32d2eb5)
(u 6 9 0x16565425e43091a2344a988c7c4857961854d544f66aad2e612556820a342d9545146890bf519ec61a5da313))
(br 143
(u 7 10 0x8b2ac4b9375289ba96ca692268d1720d142ae546579ec9ea0a0dad10dabf4f4b2987139c854d4cc30a9868c35ca944ccd22a586971a27b90a7482939909172ee4cecaa9a2c07b9eae50a46b454622290a64a9c5d5e484bd26615765a4b449e844c9f3940cf620a908e44ce433db291124f21a9a2d6a89)
(u 7 9 0x21a891254bc244352e344579a3654eede11b4264a9714d86a95532127a958a5c0c65c2517928579dc8115e3ecc3528815ac846556a92d061a1251b55309081ddcf646c445197ea08fb97c5c28cbf4687b17e8d888a59087b494f5a0c352729)))))

set_option maxHeartbeats 0 in
private theorem b157 : ClosedState 218 (0x42000010000400000000000000000000, 0x2000000000000008000040011fff4c1020000000000000000000000) :=
(br 187
(br 144
(br 128
(u 5 6 0x7716a57af44788f328ab26cfaa9125a3a2e9b8a5c965ec7)
(br 146
(u 5 7 0x27aa70af538549f4b94ec7c4f5161f55217f470bfb18bfa5cbd8e4f55f0b)
(br 158
(u 5 7 0x1fe29eba7da2ec711757d1e226f729dfe45c57d733316a69d763e08f4ba9d5e8b)
(br 134
(u 6 8 0xa6a245385ccccfb4e93940d138508229c9d2c8a6a75723ec53ccd13951474ef0e2925f2e42bd1663a9eba7d822da6b90af45a9e6765)
(u 6 10 0x31c8b949ef2b0991b53345c7c4b825241baabec71fe4e4978fa2d736115e63895a9c5198e895c9652528f91c99a255b4908b5385f13ab906145a9e3e2a4c72ba99a2def19)))))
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
(br 84
(u 6 9 0x85ca43dcc262861b1652911ea12d22d4c7dc2cc362c44196414e8411945986c843b9361dc27964279f53a4cca32bcf75590328cf71f6af3293b4951e40d670ca7529ea2c963701)
(u 6 8 0x30d2fa5a8c4ec4f9c92eaf15330932122c56195f57921242af13261a8cdb032022430d3d425d564dc056a4447ba164963f21698910f63de171115b2120642c055ebd)))
(br 180
(br 128
(u 7 10 0x1255248992d1b6364b6224b511a4b1c5c90b63c0c4f513968a69ec5487b63d945ea075315263c2e6e52c92a5c25222f266ba7a4aa997c346185acbdf64ed2f92c8452e6e1475346863d6452cd729858a5ca463cf58622ca3292c72be5f17)
(br 144
(u 6 9 0x85cac415171f2165755b610ab569722e6174910baea2e14e85bed8f3d04e512c2ad70e7d85c89bca4b359aec344bc45a9c5ca763e13a31d4eb905d63a861725)
(u 6 9 0x30c44efa82c2c57830c2d8ea126a3d52540c21a6d639536138885b1d432917e31d49569ea0c785afd131139694f9bbde1a206af206a32a58b11)))
(br 128
(u 6 8 0xbd2062e54b40d16a3206af26ea987da9f1b3d98622f4b97b1c21a8dcbd16234afcbe664cc8d1172f8b88198f57232a599586a9)
(br 144
(u 6 8 0x11f2ba99bdc8c91fae9f64f4afc36676511f3dca7ae9f67b11fa4a324a4fb4ce1b2f0fa5c94e0cb20a327d2e53ac3)
(u 7 10 0x1532918a7a91740e522f6335118a4ad1f0c5a5dc61a45c4dc3b9174bc0c365212f0d2a43daf44e8ff2070d62dc5518ca445798ea110d7b9032a58a4350331eca31c2d5ef533d82fd654994f2918e89468a71035192d54b158711))))))

set_option maxHeartbeats 0 in
private theorem b158 : ClosedState 218 (0x42000010000000000000000000000000, 0x2000000000000008000040011fff4c1020400000000000000000000) :=
(br 75
(br 180
(br 143
(u 6 9 0x80af4aca0b030a2bde2218675494b580c344e88095a5cad70e2e4852025cad434ab6ba5b480d645393ab992c842148d518bd10d499eead69851d7c0d2a75cd256a03a906b25cc8422ebe36c053ad1)
(br 128
(u 6 9 0xb59d890c2d1b96a53472be42c46adf1b478d15fcdc9086d524a3dbd1e1ee7f23ebe57c9c2d61a28b0da08851a2b58497b49c86d2e4b2f)
(br 133
(u 6 9 0x1732131c215424a44e90a5ac85732b28a514bd274ea2435915e97c4d6b0d17e2a6af13a9e8b995d7e4e1c427642b905d4e97aa197c949e97ef5)
(u 6 9 0xb54343090250b1c3d56ad111a4bc7b0f6ad20686a354e25f0d4eca42d6422d5a23442e5fea2c6c68c4c5e8411b5a3099584ee05092ce45d144e97a3455a7523622e5e32caf95ad61af7))))
(br 166
(br 90
(u 6 9 0x998cc5c9564bd026923411f45906422250268a749788d4852f999495dc7b2352f8f81a6428b31c7a8d2d19ea9c409121a572548915e8a909e31a56810968da2e1a28da2f7)
(u 7 10 0x284a928a405ea1ee1de032f1a47b3aaf415f018690d4066a0911c61aaf2a4ea0bd54c04978c351a9dea8d156448d17b8448d6b980a1420a419083ac35024cd1f50889a13351213ea8a1f66a7512199a160223c7b0595ca15a29d))
(br 143
(u 7 9 0x2664dd4d2b266486aa969dca98ee18cab9de6a959252b4b590aa4508f74162218c7724a99d4e021735d25e34ccca98ef2590af49c935c8ab28289d2a76d03ea6cbf92d6643030ad2e4ab69824c895ca148d5189b236ab5a9254d43e97221c6dacc8481ce53ad1)
(br 151
(u 7 12 0xaf2a47bb4446d4e859a61eaa90ab3091a5caf47ba02d1bd880af6a64f1ea5792642cf75497a3dda32b216216a9a5896c942bd3a80c3666485ee772268d8a129c9394838d4429deb41157a090250cf4bd925a59dcb985889a377950486c9427b2db7941abc2602c7)
(br 123
(u 6 8 0xef5f99c351309e344c71b1a2848d1a091b808ad17a5655b6509e31ad61b211552b4b95e9a23fca0abe1b2b)
(u 7 10 0xafcad1b4a45052d2bc2798ebf8dc0413d559092dcf92b20b2d18e868fe80c86be31d7f0b2164aeee3786390b3790f2b3f84f6233321637c0ebe13aa9216c75fcdc4360613b90c36664ad03266a90f594b1d4eff))))))
(br 68
(br 173
(br 99
(u 6 9 0x505392828d896d0626f716f9a913227350e230c36829cc2c10352ea3358b92f2072d8dc0440e360a1b7bd62e5050186ca440d3a3a87dae5599a87dc2d014289d23c3da9d6b21)
(br 87
(u 6 9 0x13914148702484279476f8b85ac841f49f419ca0450636487021575f9ef112df214291144d0d9caf447d7e47e4303)
(br 81
(u 6 9 0x30dbc7ad2c7aa3e18b3928297d2cef0d11717e9929cda47d0303062adc7a8d2b53f8ab2e4b5479452149d12b89b157e45c3099cf70b58087aaad8a4f9782f4cc630da50a150314d81ce63ed1)
(u 6 9 0x156bd3448b8a78183fc04390d22ad22809eb575e88d8f6a715721e069b2ada2b515a4e8f55a8ee47d112969cc857a09eb52dc5aa9cab847ad49d27aada20bd5aa6cb71218fa9e06d3))))
(br 90
(br 104
(u 5 7 0xa3067868f59ea9c1a546c53dc22c7b5384395d36558b9292909a5471f)
(u 7 9 0xc6429d0e2a70818c6929a8911234127311868cb4cc5793d34a9cf7206c391b99c7e428b14e4863e0ab48c65eebd0f616f0d4643e8899962534cf53a1179cd44439ef410671eeee0d33da0a5f215391740c1ce1a3d51f8bcf54681))
(br 87
(u 7 10 0x7722cc4a5f351f645d4c6050a93a732b12b8c8a789a36c72362374f0aa80cbf024447bd06730d07d5fa0b0318a5f8c518a8f95ea62fd134f68214ea32fd13468555bc80a1494c9c2a9033997c5c244ea40409ec72f6aa654153a45cfb0ae34ccd0b21)
(u 7 10 0xa7116ab1720d645a756e1173308fa749f1727239b455608b5ba748d53b4c50842a75562f54ec718e1494e285270d24f40c243775ca142169281a1ac54589d06d5b89392f279b556c50f65c91f172695ba15a2a3))))
(br 78
(u 6 9 0x7d404a12e48ca02c718a1cc8580af48090528d218cc0c97862a445a98a4f9c87baf465a2ce628d2181c34216024651b628a77b8f713c8540e3ed1)
(u 7 9 0x62aac1ee8d53b1c2e6023ec3dda2bf4681cd22d162a8c234ea7b88520663a3480af52624e81a354e113408fb48af58aaf15651809ed310b1b4d88551b458a0f218c441e47d459c440cf2d1081ca51a1cd0345a054eb5))))

set_option maxHeartbeats 0 in
private theorem b159 : ClosedState 218 (0x42000180000000000000000000000000, 0x2000000000000000000000001fff451000000000000000000000000) :=
(br 90
(br 69
(u 7 10 0x14724607190b64285ca1503350752d8652e51b2dc4bbfcd31d0a4c950a466062e51917256637498fc144e85d4f94b20c8d89516e7993cdd4e0ce429a52ebd1f614f3347e1a7f84f9a4815c854dcc6f2e6973ee3627f39146202794fc9c524fb34a5c3dcea34aa66f11)
(br 81
(u 6 9 0x26e8d8536770d16f1b34c443d91e0ae7b8dc14a0a6a5ad1d4d4ba0731dc6d6e8d1ea47e0a9a8a0cee2281)
(br 61
(u 6 10 0x13e7f08ea6a88974814f9cc59881237114fbdc0b6794e94f030c69d80e63a133ec474862dcee7e25b3b8192117b1913f2793f130de7fc76964744a93e0e48131d263697)
(u 6 10 0x2070b29c03f2ecdcb64047525b25859273f888cec88c2dee9f0814ecb61d4d627c43ccd3f7da5c0b74b09f5ea230b7b84e9fe0627c4e8914f9fe36b3))))
(br 81
(u 6 8 0xa905bb15060cb4516f2546c648d91b5b83cacd5a2367962c141ccf644e960f71f4cd3612b110929a52b0511126888b14d21ad0a991252e83b5ba3636bf)
(u 6 10 0x8b5ca5d7b19166236b35eafc0eb4b8e8b7a088cb0d2e1262e51733062a6a994765a88c6df6222f710b81a1c8da5c8d90e234feb30f713295092852367588a6d7ea9)))

set_option maxHeartbeats 0 in
private theorem b160 : ClosedState 218 (0x52000100000000000000000000000000, 0x2000000000000000000000001fff4d1000000000000000000000000) :=
(br 105
(u 7 11 0x2568bb0c12b6f95adc42ae45b9722f53b331195ea5e0b98ca1abd95bdc8b90d446560ea2e67a8d0ea16e8f2acb99ea5427ca1b2af44c57a11b4b5ca764b0b1260c73ca65422749f145958a2cac4e995383ca3c9d0f74286f24d3a9f5e93f13f1713949cbd56c5)
(br 99
(u 6 9 0x2b4c30f69913e97aac8c91989bdc928b39b8852b497c4c4689f56c960a5f8ad275570b14e5f8a72fd3e2841cd7e9344556c5)
(br 81
(u 6 8 0x8f16f2713b3317e256bf4f986f70b79b9052fd72254b92fc2dcbf4aa2556206bf4ec7c8285bcdd420e686adc479124ea7c8693a995f84ae3eb7051256693691f3ca4c4e67e93c4556c5)
(u 6 7 0x494928bd8590d4bcb49c8bda5849c36568f90b4ae26bf093598599734d4f8a147d861225cc9449a8e5f8594bd157b19))))

set_option maxHeartbeats 0 in
private theorem b161 : ClosedState 218 (0x42000100400000000000000000000000, 0x2000000000000000000000011fff4d1000000000000000000000000) :=
(br 105
(br 75
(u 6 10 0x3593e992a22fc9a2f97226512172992427b4ec7c2acd623eab27d2a24c9f5fc044fd163d87b0694be42184459d66f694fd5a1ed3e1ac8ca7572f7)
(br 68
(u 6 9 0xc515646d3f0b3dc8da43012364456f42a062e6731f1425b8571bca14d8308e72b1dc97a3e4f55d6c629ee22e9cc86021b4416236f40d398fcfc4451b6294f4be164e4acc0e3f31)
(u 6 12 0x3093b1f23e97c2c274ac9e5564fb14a4a0242c81a742fd4255b16626d0ea4e9ee1e49bc658a27e0211d3d4919c9246913e792e63e42c85861978798fb166256c90a7449a22c53dc444934fc067e7b)))
(br 90
(br 75
(u 6 8 0x5349d0ce3d93a1366744c7c4e433a2509ad86f44481b489a9030909655a267f011024288511a8f4d8890ce694595f524f6f7)
(u 7 11 0x8dc2c42bdc426027bcfc0c22fce76f52e3620c4ea6e0626dee29c4851e40d7f0b0ab46e5a1e488a72952fe6f1f11149d36f7a6880a3e49dee9b093c7d16ab9fa244e53a245120ce3fc6c9cc0e16117270ff1b40e021544f93620d648ca929124e42c25eeb3))
(u 6 8 0x4d4959bc17d26b31329f2124266ea107fa3566264a9a5f852ca08275acda4af8db4d4bc644b95924c9ba72ff13284cd566bf)))

set_option maxHeartbeats 0 in
private theorem b162 : ClosedState 218 (0x42000100000000000000000000000000, 0x2000000000000000000000011fff4d1400000000000000000000000) :=
(br 76
(br 89
(u 7 11 0xeaf70ab4690b0103ac2cf746837c6c4b0f27b404127059797f0b20a1ed7ef742b1c40447caa8923ea74688923ea742a8c85a3e4e501116f70c796aac639464b5eebf9a90142c5f92624c42926bf96bde829d)
(br 152
(br 98
(u 6 8 0xaab71464eaac22c1e54288aad8e2fc0e7413caad465f03baad8e07626ab439aada651c93445467b)
(u 7 11 0x698ab58c42b1eb19152163cf417e891128d14e2fd12855184ba9c5f8855ca25a71f06d16e5ca25a61fc3c9d45494e3a9128d0939e86d3a8ab44a545fa158f0b152147055c89505ccf48951a157e22282a549a91b88a345c9525fa158ef7085618f742d7e0ff24d7f330f55fc7e3a1eac31a6b92fe6a9d))
(br 159
(u 7 11 0x15924d7f014450509f2ac8f956c310abf2e5a62ad8e31480ae47b8858089cc458abf519ec10a8fadcb9698ab6388087d8fadc82ae4156722760607b2f96f3d2850abf51a2409a55a7586275722028d05f49a1454a757e97)
(u 7 9 0x1ad6e4e842e368fadd0ad304f17d720e67f15669c7d6e0ab3940c2ba157ea30a35f9562fcab9a8c58eb1c1d5354158e2e63e2e5ee156414969ecab53b0c475116991f3de0ab9042a8e027b8a94eafeb697))))
(br 91
(br 68
(u 7 11 0x4aa3a750ce3f8bf39a3426c7f156738d85f8bf27a6e0607939c9c2ace71b0234f2734dc0c214ea408d28ba689b2ac4091b0113655c7e7eb50811565a9528d8091b2ac8d8e6329571115628c158a23b2d0c1994a788cdc4fa3a5251b058fa8c28d2a46c5196b354684690aa114647d5b53ad62247e0ad3)
(u 5 8 0x8d2163ea714e62a8c62882cf5a6548a93167e6d011b5f9fe160febf80a3552b3))
(br 85
(br 136
(u 7 10 0x2e4c512a53434cfe0212744a6295858a3cc439a4e9ccfd8ac7044a5602061449743989fa264e6962a8c5398a272c59f845a9d6611a47cd2a74b8ada3cff116829a71f07e3491d808a9a3a5f8fcfd12b5216174b39168d17e758092d0d33f08b2ea258aa9)
(br 130
(u 6 9 0x12f698b363c2c5190914731368f628d12c50731675d25e364664e31412ba4cfede93a25460449ce936f0f75d0895ca5da71f)
(br 142
(u 6 9 0x1ea5f96a9d16617ec79ba4f0b063a5493a493524c6996889534b37ac040f2d3408d2564ff3d8c716a6920512c51164b897548654ad2726f3f518348694ad6498cbda71f)
(u 6 9 0xb516a63a66a71ea49c0459afaa3c2c2e5a64050b638695a8a727f010bf2e4f60f6c74482a65ec759c2c2a66e2a65a69c7d1b35))))
(br 97
(br 75
(u 5 6 0x25475105308eaf7034c152a34cb92a51aa723e4088fc7454cd51a9d)
(u 7 10 0x4155af720aa704fb155a4bd1f53b4c4690511130a35ee1a58aa30a7408b94d54146a7447d3a34cc588842d4ec728e0a3149d9f9b428d8a28c82ab4a77b8b910563946a7a6851b14222d356bde7e7b11a2167ba858e23213a7f5fa3552b3))
(br 89
(u 6 9 0x25a9aa344242e856309e6364b88d1fe47d03050f284973117bad42048d80840cac8285f88c6deea3)
(br 75
(u 6 9 0x9551afc1033f809352771105f849092a888a0cd3690818283a9a6234d7bad48fa0212b51c15eeb9)
(u 7 12 0x26f0b22282bdcc513ab9146bf21629d8a5f9722fcb913a42d1f8e83f94e4d1fe753160a4e48da9d1f2370b0629a50af788ad69a0d284b14bf202b91018e9093de0a0d31f11d3c973013de22b59f9ec6297208588a8c63899a3e7bc45473111d414ba49817d0a3148d9ca8ca988cfd7e89)))))))

set_option maxHeartbeats 0 in
private theorem b163 : ClosedState 218 (0x52000004000000000000000000000000, 0x2000000000000000000000001fff551000000000000000000000000) :=
(br 105
(br 80
(u 7 12 0x117061da555c09172974fb0c544e6db11081a5c744e4734993988c2461836d742fd325549897c54584ab0b26e30e97175285fc2c5fa9e186db1717a17493c0c268f2507bd3e5629f4b8b9475045555d208612ee065f191338c903888a797f2512fa5ca61731)
(br 64
(u 6 10 0x4a52f1038ecc410b4932d115591111114d04429950511d4c4c24c67a79539174f52f4155f2b12f5595e1338bcf505256f704750b492bd3ba8cbd4f19)
(u 7 10 0x2bc57a94989314f94abd12b8486b4c666222550de6b8baac828a59291543429c9d37865c654a61a885117a55881c654a61988a51568588ae48b86f2963245ca3a172530230c6682217254742890330c66622071917e2e5419ecae2299)))
(br 80
(br 99
(u 6 10 0x111475270659419e904ad9b90927a56c2e0a42cab5fc94979312b449cf60a4c498a24a49472a662ad4f66e42cab5fc4c8ba7649c93cecc7a8f4b4589bc4d176592f14e49c9d5719)
(br 87
(u 5 6 0x1091be0ab70554651ea508b8c9098288b16f939be82ab)
(u 7 11 0xf65d1254d9bc0de8b8c97ec32fa1bd02ab14e1ee8f1eea70889bdee9b9b97e3dcbf11626c268ba8b7bcdd3e172f72fd8625421d021be9689a2cbe94140898d0622f755aa413f47afe8e889292e53226c0ecfe52c4ecfd7f2b5b8771378f94115245cde7f1113245a4d56a3)))
(br 85
(br 87
(u 6 10 0x2244ce223dd03190e240c14ae89792c3198911093caca373414379272a613314487903185895dbd592a5ee6f22c549f50341)
(br 99
(u 5 7 0x131127411119b9118b83117e9326293c46828910a2fd2649d3188a647ba7e524cb4453e5265e81)
(u 7 9 0x50499082d863e8123227e8219499c649f89599d05164454b0cb98832cce23370c34ce63190bd32cde409332332788d05eea90bf389410ee6112671a4905077528e3511338ccc63e1533f267190c24c9272633f54d0413e6104a8b44898ccd5213e734ccde22a3)))
(br 95
(u 6 7 0x52b1c8494aaf13d8b93952e12a318e1dc3c87a9309d95c0d46992068fa563dcafa085564a61c0e6226c9fcae22a9)
(br 130
(u 6 9 0x14b1f09d5cb1c4c572a308b40abc3097a4c63e29498ae424e62996389d2e44af0e506e614b4f818e681579bc13b41579191c451d0463cc53231c53abd0279)
(u 6 8 0x6f2641a6b2a2aa454986136a94ccc453889578892654628c99bdd531118e2e5462229927d526106d29d8e27489a2c65bdd520645b2755e81))))))

set_option maxHeartbeats 0 in
private theorem b164 : ClosedState 218 (0x42000004000000000000000000000000, 0x2000000000000000000000011fff551000000000000000000000000) :=
(br 136
(br 84
(br 95
(u 6 7 0x50aacbd17a51057975562129b20d7a8911b4f83ac6d462370d0f7998758dcfd36cf0fe4c8e212b7dda480861c6d0719b387dda427e371918e7dcb4eaa5)
(br 123
(u 5 7 0x29b0d1155ea8425b0d67ad44c58e4dcbda4898a24a58682129f44cdc44d067eab)
(br 137
(u 5 8 0x1f73f1414c55b23ea3cfd5689156465f6a5051cfd6acf)
(u 7 10 0x3ec7d91267ad41d4ce63916ab0895594927e9b225f62ad3719e57beece9514a27e9f09f9f995f633d6a13e9f9d444a2d5628467ad4349154f8a57fa3e4de7eab13e30c7f14a448da9f9fbeeea434ab045a255737116296371918627f334fbeecea3))))
(br 90
(u 7 14 0x1029f156257274fae425542559294244a902a1256828d68fae53e1c4510752153e638268d29f22d240d245122754f88545c3442a04848719ca55333f02e92a695084a9a44fa0573151194084fdbd394c85fc0606cf1560d295206cf18e869024acfd3289)
(br 105
(u 6 10 0x57a7e9893184a442330d2f55620a8b52ae4518bd7b89f16448af57ea120613f172f45edbd3940e7e103a497b310c740e922fd7b3f448bd0bf5ece45fc0d4a99)
(br 99
(u 7 10 0x8288aa7ca57dae41b67e1b6628a884a24952044fdf644e2e4fe126d55827cdb3f2173120b155e8af2ac9322a0a44913e619ca2d4aa117e22ed23ec3989f42aac93a94558855f9ee7e1070514aa105f3987b42aac17c7b42afe6299)
(u 7 10 0x255f62f57e84a44559137d848af60ab9055c54a54a8958b882a9606a10fb12abf4252227c4fa0c2326d8ba1aab5c87d90d8ca0c1c60610d32cfd3e26f0d26e574aafc4fd2b4a89fce61aab4c87b0d24c9154ac5c2fd864cc0d42a3)))))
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
(u 7 8 0x914745ed454122e8192f2fd7a7b0aea058e206064bcbf141a3b1d7b3112b9781a53ec713e61c0e0a25e4be9aa0b4c5353e5765ea0b1d7b150ba8ba0617e795e85f88182c0d5e32c43aac1a4f236a4c1246d159294747a30a2d8ea5)
(u 6 8 0x36a1ad3474275862753243431ebb1d414c331045819314c8d30deaf5ea4427cf613f058a99e16a9f2958e08b5ea2eab061458f2a56990517b151058a96c828a8c4cf75ed355e81)))
(br 152
(u 6 9 0x2a48ea84245868e93243450b1c22d2b035289329447a84ab0ee44a5444a572f5eb4c30d2a30cab12253a4aaf5e91509395a9d2523a85a658e079a48a14aa8c29d06af1864c88b52b4e0705)
(u 6 10 0xa509f818a563c144c94b510ab3c8da2d59e34d4a0a53cb4c9b9f640e96b515e31cf222a9f5ac16c216a8729679a8a043ed0213240c0e0a910819ee7e1a4959f6818a8790da3cb1d4aa1))))))

set_option maxHeartbeats 0 in
private theorem b165 : ClosedState 218 (0x42000000000000000000000000000000, 0x2000000000000000000000001fff555000000000000000000000000) :=
(br 94
(br 124
(br 105
(br 138
(u 5 6 0x10d464a4a3218ea592a844be322852192925224a8a748b8a1a7a4e56b9)
(u 7 11 0x97c6517024255b6d55424857228f219892b14148c5e1a184509050c2bf49d941845fd95427512220b315c87925436afd429d92c2c0b9a5a2c9925ea7cce324742b3194ecbc9b94f4994a29e5fa868f0b9283892a911538ca1a89049c961225e32a1156495094bae656f7))
(br 99
(u 6 9 0x4345fc94274af938a71428b97c641434b17337aae322acbf46626f712f50a1a14244e0a24d7f4716389cbc9689382c9e6220aa10f79b8a182d841c94aad0264c2a149afe4b0b)
(br 87
(u 7 10 0x9521a98a244ea1a1ee8955cb442e2e4c84cc2c92c7e5a1330b24b15a0afc274ea14b218f84ee826f2262e6428b29e2a156791722e50655c86660b95ad2e8b26c3797e2452f2b0de45aadef1913a2ac9d48853957a0c642ac93a5e17314492123e85cc57305)
(br 84
(br 95
(u 4 6 0x1874b09b8f9258a8c385c0c23d5649536f7)
(u 7 10 0x21a890eaad13a0c3652241ee73aa9d43c9ef259ba842171311279458b92252e4948696192cdc4561a92d05eeab08fc86065951f13a15fb0c4cb0c85171593838a752f08f2e8f2b188996850d953b21999110931be4aa122a5289d3a8506aa9294492a84ca9708f459372bf4137aadef19))
(u 6 10 0x584488a2cad15a0c345c8bf48822cd226e8e5d2c2be89ba39bca3a664ba4d43250b91464220a52c74b915721504e24cd270db1508d5c9cd2251c1234792cb499d054319)))))
(br 128
(br 95
(u 6 9 0x119424b5126c721246e3224b394648dc25a60cf4793b415aa449b85ad2d0b4e823e7e989fc9d8da6451d35368834dc3f93b195288f12541a652ea9)
(br 74
(u 5 7 0x2b29b884a44992fabaa2682b5282425424c91b47d12d3)
(u 7 12 0x18f19081a0a8e119a9a26b2b51422443593767a656a5d089548aca2426d32594acc7513375a85b94a224a9a3d942d513598c89d225a60caa90695c55319022499b2d1c56d1359a58a3a651d1472ad13599bad48fb4cd614b4dd32b52364ed358fb4cbb21)))
(br 132
(u 6 8 0x1e5124bd2ea912f4b8a9282979fa629d1a61e6961037d29295d1c49d1b98cd65e22e7f2757f0b04b9232f7d91148490a456acf)
(u 7 12 0x131262aaa6e7da742d365157599bc7c448fe0c34ed2d7e45df7151475062a18f159788aa83214bcf224b155f9214c49884bda531909315fc7c9784e9ac1444e9a68f6506927cc39da5f59908aca757f1554c645a9422727922434c8ea3eb544a648f9157daa64224c992a57f11))))
(u 0 0 0x0))

set_option maxHeartbeats 0 in
private theorem b166 : ClosedState 218 (0x200006000001010000000000000000000000, 0x2000000000000000000000041fff440000000000000000000000000) :=
(br 140
(br 65
(u 6 8 0x1521f69217d51aeb1c3e93a29254d665b0312d276b22aa52a76cb2113ea79332433b8f8b2ccc8f97f3b4b68e18c52cee5f0d099c4457a06a227cea09f3c9fe76bd)
(u 6 9 0x28ea71235384dd24a3a9df67909b549495988510ea563b2429a7d868a75e87b6383fa6d3eb518e5990d40d36bf20226d5e14f47405322569b9981d70e2f6da731fe97b1c5ea069297))
(br 100
(u 6 8 0x15b3115a1fcfab304b9ec8393a16c714f4fcfe4f53321a8325b498584fcff4916a3ea0e4e952020fe958683fa6cfaa9)
(br 90
(u 7 9 0x4f51d40c4b6069f21693b1c265699ea2abd1454c8952f5122a299bed232a337a4c4442c95ade8a0fb4d43493af69227d0d13785a4ebd204b58c62dcb2c9e7e959ec244490a2252e59d3b5453620c215069f2556f21)
(br 95
(u 6 9 0x12ea92dc2de127f11785848b1c9f629ec1e41847d2daa62e1fd3213ec50fe39ade12831114095252830aa53a2a4fa2a49920a9fc252a9b)
(u 6 9 0x404538a7426daa90a742603272b280a432d14e4053213d41dbe130528e998a9aea2a524b4ccd37a88aa9274bd24329073d849591175ba4f3d2a3339884ba6c9f89b20eda3fea2a91365bcf642fb)))))

set_option maxHeartbeats 0 in
private theorem b167 : ClosedState 218 (0x200006000001000000000000000000000000, 0x2000000000000000000000041fff440010000000000000000000000) :=
(br 100
(br 83
(u 7 11 0x950b58188f8a98aab54610b3fd3cff12d98a031f4ad6449cf63fd862f52d8084c4f34f85d2c5bd198fa03052a6255861863d90d45e167fa787b20b0b57822ede3ec463f3d10b418b33d8952a5a6256492052e2543daf4e62b4c08f2955181bd5479295161ac25c7e579ec3d9bc37a0d8f2f)
(br 128
(u 6 10 0x990baa125aa51f4bd0b3859a64b5525b88b30d46951664b6062a58e26cc72dc975e9ac3e8b331e7a12fa4b1d039693d5444ac557a890ff4fd664f53f25b530b54b9424ad758e4f62e2549ec157a7f)
(u 7 9 0x82d647d1032bcb43290203eb240d0d96a2e146832ee7b0bdac949a5d945689dd2483a58959eb0cff150f64186f2bd164d5494b89ec7d2f0f2af4490513926b09828599357f810bd2b6625250d9c9e4868c73784931e8e8ba94ff0b)))
(br 130
(br 128
(u 7 9 0x27e174539a6ba22d3f5295d61b1c25b795a8aaa758630c9ca6e99aec8411daca7cf227d124b53d15dac9746d4cb44485694484feb3214c8aec863222261d4c5acfc2d4b2284d23fd3f1ff214cd7672bd)
(br 133
(u 5 7 0xac89f5fcf497881a1a619b85aca58fda66b1928e4d50d978ac97f034369e27b0d40e6f39)
(br 98
(u 6 10 0x4351d232083b79168198ea79ca949c85fce61a68a64575518c9370d14d4bb3d8493729c9b94f3d2a297a9e2a76f2fd599fd6e729f)
(u 6 9 0x15929e97ab224f2b16f0db7ce45ba6a13ed32d33514d4fadede4dd4facc243c9322df594487926434d329d10303eb296a264256416a61dfd062956b9ba745089a614a24bc1da7ede11335aca9e331f))))
(br 140
(br 94
(u 6 10 0x42c4483bd653a49cfb538a73c89b07331d069f24e7da9c9735cbc978fb5390314eff8f95510607f5ae1d09574ba35d960321)
(u 7 10 0x2d68f92f99a7c20e3ec310d998aec0d0d8f8bf5ac6385a6459d7e14453a069614ec718b0d9792f25f332431f1335f84b1865f0b9a890c044f830cbd8f0b10b4fa8e42e9e28e9ad7451d34538924553b2d8fc0eb2a5069a9e5618a8fcac80d9d464042949986b157f11))
(br 76
(br 128
(u 6 8 0x1599c89516a6b9e923212b2955acb4e42bd17e13dbbacb5d91a6f110bf3c89bd6542297495656a16ab734e4224297d265b1d)
(u 7 11 0x5faa4d326a6984264e5ba845ba4efb206d39ea9c968988a70d353d56433581a1a27ad329e231f084b4c4366227e12bf9a83c9433121b398e8a30a386afc436733d88b145f881afe7a1fc8e9699aafcb5a58651e419479b4afc368fea1222b59b847e6b394c65b0b))
(br 94
(u 7 11 0x10b4844455984a54859e42129bb69011e6a22033d9384fcf52f858b70793fc2e96b50e623a953f8b7203275a8a724f1525e548954be4f014bc8c2262a2a51525f3d53bec254fe12f4e9bc909fd360ff1542c9ca75014b8176032111279202406e22882c91301aca553ed3)
(br 82
(br 84
(u 5 8 0x4065e90ab32d18a4853ad307f8a91162bec1a64ba747f4d9461d46f1f46291d4eb4506bf)
(br 156
(u 6 11 0x4b45665a50b148e9599682dc756a9d18e27cc71f62741f61aa75acf4d61552d5369d116554b53589ea79089d315461369d5f9a442cfe2967f49c9ba5b0b10263b4d4e29b0d31d8a79)
(u 6 11 0x10d34a4280c75110a7818bf858a32fe228088fa9d019081b5a662c0c2d34f81a2f0b4452118f013cd648098a0c55f8f48098b550974358e344932d14eb534885c7485d652118f0120253c44f349)))
(br 136
(u 7 10 0x47d4f5511f4494f3713d8abec508a13e90a5a8be995551465554eb5408bf0a93ea84eab70da18b37568ca29c2fed2c58689ec548916aa70ad5fb15020b59e9fc90a7a484d249cf2a710a4aa2428eb22d4a19e8855fb14ba17f3718b2310a56b4c62becea9f)
(br 142
(u 7 10 0xff5492f2d3ec404f240552d310b4dd55699f68102b4f254d24a21a28926290aa469a1679ac92120253a142157e2fd42c515996aaa9d0799cad4d20f3314843453726f592fd6b3940a7c548a91c8a1ac89cad5025542757f2d0fa4ea8418d3f9cad4d2b7)
(u 5 7 0x2129f246be99410953b0c1d90954a7da627d7f55)))))))))

set_option maxHeartbeats 0 in
private theorem b168 : ClosedState 218 (0x206000001000000000000000000000000, 0x2000000000000000000200041fff440000000000000000000000000) :=
(br 99
(br 133
(u 6 8 0x19252a5c4054a930de1be2e1be4eaf069cf498c164e414416faac9e493a2e41632a59ba7c498a0a4e2ebf)
(u 7 11 0x203210ef1520231cd413e7fa5e5a455921ad7ea920a5f8bf589054fb149084c69f3b29f2b8ab4c2569353cde10558b2d5e1eccb4fc9c9b8bf9994712da7c540835fd3cd7339d947454a7cce5624282a7c41ac59719))
(br 127
(br 144
(u 6 8 0x132970bd50677151960e3192de762baa0c6656cf2a654d47bd853d1e562ab352a737506b71f0a12fd520d244abeb513a58afc5297a58a5d3733)
(br 140
(u 5 7 0x11729c2d563472765754754656cf14191c5414a2c4f3375ed3620a7129e571f)
(u 7 11 0x8e84ac7d0d2665265b1564d0448d1d45d8a1471d6785a6b70517e64d74bdcb42feb7578f8a4a4464a8e2a2a29b091a5ef62b32da8aa424c9b5fb1667310a78e85bc759e0c99697b5ad5b8ed64bf8f8a32048ea942542d9689586b244aaf62b39)))
(br 134
(br 100
(u 6 8 0x4b6971547c8a8bf85a4c8286fa7a3ea708b5b88fa8e3285b3c133bed254d8ca6242c489f4b50915ba5682b1)
(br 130
(u 6 8 0x28e9fcc496a629092127f31b4a2418a85da66290a648e93d42e57392162a70b9b96f15e93a393515d85cde3f19)
(br 140
(u 6 9 0xbf9a8bcce44ed748fc86829914190af4909375fa94a8a3e0669da5c2eb4f9da0eca244a3276b5a681bdac9098ca89e682b1)
(u 6 9 0x1350b14d92154c8c4857a27f314e52152b4c4e69a4e63a28eb157cd342c5e8894c895c2562b7a0ad42dd622c4d633c8e96c4e58a549ae7612b1f0d18fcdd7b20e9bced3647e16bf))))
(br 78
(br 155
(u 6 9 0xa54fc2c4ce132310b5f96b1714a6884de55530f64da8eb6344a585c7c5f95d828416a37d5b52d2ae5a959999475d52c644cd3e8f88faf5a247c4dafc41a7d4b21)
(br 183
(u 6 10 0x12d5e5322fd52acc0451a0a475a647d7ef926696a2e282b51070593c245056a47e0a47d7f2113e6163a174d30814fa0c99a3ebf2426f2684dad4d32fc588cf8584569f3b4fa0d4b19)
(u 7 11 0xbd06b208fb1d32c3e9163147d40a9c5e87b18b1d4c93e830d32fd322557ad122e4b62a28282d6e3e53d1f4f6473f0cfa594b5a855d274589eb513653c14de20a9f16a4860a33c9f8cdf45a84c94ac55197d06475194844660a90c7da617d419ac4fd6258d7d52a6d7f53)))
(br 155
(br 64
(u 6 8 0x136bf99ac44ce32c523290813d3753136a3adc7c8c8c247c574f22d54b19a984e6ae5ac164f0b0f94e60a84a433d)
(br 50
(u 7 11 0x309475b131529130b17a5747ccb4ea324bd12d85986a794d99a94d70113e1f33d4b5321364fa0c47e0a8b52b14338a520c9e48445a945654a919e53e1e42a5363dd6c3cc2e3ea70becb53e9f885a32528bd91a7cf2b1)
(u 6 9 0x24c518bd44d6c2573d4f95b8fa9c24ebe34c9b2426bada97011054f932c50912d60a20b1f688a79bcacc7caca7cf30b17e8f891a7cf22a31747e7eb1)))
(u 6 8 0x58a0b0945c5060a3455d98c7cab9466997e18b395ac7449e8e2af3585882d04566bb314d63e2d4a5a0cbf99c64aa869c7d4e2d4bf588b52fd9f21))))))

set_option maxHeartbeats 0 in
private theorem b169 : ClosedState 218 (0x40006000001000000000000000000000000, 0x2000000000000000000200241fff440000000000000000000000000) :=
(br 99
(br 100
(u 7 12 0x57d492f50d2770745cba93b83a2f2d0ff35869bfd1628df7332ca2a27f464f612a7f61852a7e7f58cac3da8251828df61fcf65d2b5632716209a52a542554a7faf95e21a935fc2c8592b42c9a0d6bd2b6aa1c4d32a67e255011163da9d4b2f)
(br 82
(u 7 9 0x4e424c7ba5afcaca025667225cbf7ccb4a4888cccc3548c3164519a67225b272660d73d53cbdf2d3262908909a6924853154835946692a67207b33194a11465fcb5f2fb12b4bc86ced6229eaecbd2ba6825b5d85d1c80cbeb24cd274bdf319)
(br 94
(u 6 8 0x31c2c4fcff4b242424f993a162c552fb1f227c9c9f25d90897359391353f4ab4cc0aaa3587f9ac9db2e6324e1de5f5590841d556319)
(u 7 10 0x96aa4549a65aa0429df7113e444952224a9408d33ecd234c2555a09a31a7f332ebee2221420d4653a745f9212fdf6ad7ca7c978a7424aac652e0f685c5c85c257e127a0a5b092ab195a8a727ca314e4fad4bf0ff618f697152174feb586e27cc627c7f9fa0df6b1))))
(br 134
(br 100
(u 7 10 0x34cf2244792ecf4224ba3ccbc5e87945841a8c1c47a32a9d02b51413c8998bf4929a1a8506df192ea9d025954d25e55136465465d38ab4083208e23b196721535d5c56598858a5e718ca942da8b9f83fd7c3b9f6a90a53fc2e662775f2a4a59419fadd465045199d2d24c97a9c4fe969e9fda695)
(br 124
(u 6 9 0x97ccc2a50b978556672f8c8a92671991a5c2955e45d46bf13f95862cfe462bd3f1634799bec91a8a27e660fb239f848e6651a7c99a965ed3)
(br 94
(u 6 8 0x3ec50632484b53fccca5890a0c797d97128e25503415aabc42df69196312fa0cccb2a834b8ca5c9e9394a8b2ced4190884cf65ed3)
(u 6 9 0x7d9e469d541f51640ad452e76958af34ca397c644257e52531425f6276a5a8caf13b3b852ced3f338c92f16b2312f5195f19a68bf4842469f6296f091234bd4b5189f579671dc9f99c6682b1))))
(br 127
(u 7 10 0x255a699af426c8b99c5c9d91d23aa511697a591d0fb9daf5a657c7daa412ebd3b8aaaf4a4a95164fb4e672125a2032350880d645ece56a07f599532d09b59952ad2f592474ac8fa4b51661aa4888eebd69888aa498af4568d35ec85f73f)
(br 78
(br 183
(u 6 8 0x8cc8484a32a08a327e97acac49cc7493a7e25e967da3269af44f66649c45cce322673f465425f84fe665b1fc4ae7ea36985f2da71146a712b5e459269339fa55f6f9)
(u 7 10 0x1057a8ec842b2bd476425adf2370a94664212327e7b7d147aeaa3197ca9490a025893912b095e8258ff3d2461f691cf6fa6523e9c869a567aa1505f33f091cfe128c88bdad550b584cfd7a174b5a7e5124f41465f345))
(br 64
(u 6 9 0x3e445d922671788885192957c84abe69a5d1f22d5627d2821e62215d8bb24a4c44baa6ab49f88914f2f2e88b34cd62b4498a74b934f22d5623ec4b95eb512ec934d2abd)
(u 7 8 0xad22e5d15a3eac427a958b813d2b171473aaa55ac908ca1464a54428c94acf4ba174752c47da828cd34aa8b1becf4faf925e5553f9083ead5621f285e0c4f92661d3c4b92cf23ecd3212b512753b252abd))))))

set_option maxHeartbeats 0 in
private theorem b170 : ClosedState 218 (0x6000001000000000000000000000000, 0x2000000000000000000240241fff440000000000000000000000000) :=
(br 132
(br 147
(br 99
(u 6 9 0xf94442049326f3585c143184d18c9d998cb8092f1270585af48090525616c9102a3893255921ed6a42d2e3ed06b1)
(br 78
(u 6 10 0x16b530fb466cabd13e598a34091990881255622de2d6a64d4fd7b4114224c8b4dc9ed85f6f90bd50cd45be8e12bc093467dae16196315176f2829acde7b05)
(u 7 9 0x2c4193792254e2d563331624ad315be0b0b2165366617a4fdae7a1630b17b3326a4fcb5a7ebf3d21633c9ea7ed64f67e2d2665345ecd67a69398a0a24b111258c2c24295e4e823e475a693f16a6912795afcf50337)))
(br 133
(u 6 8 0xafb1c2f53d99cdcb58a3d4d024e8bd1a76b9b830cbc4d17e9ba5e6363c6409dc09fc40abe662d4c92fd8f17)
(br 153
(br 88
(u 6 11 0x22e7f03fdbce617a123a0d9e1b6d2575f4ba6cc512e05fa0c345f682aca7c4ad2ebd31ede2f6971917a48d3a2bcfa15e5f8cece3ecc97c84b5f6833244ea5ceaa9)
(u 7 13 0x5357a64cdcc725625611dbcfe5789f09ecacfe4fd7e6e27d23a796f12a51d7e2e204c72323e48bb2420593812689b3ecc668c365ea710a5e8bf28ebe4366a0ad64c34bd8cb3c3e53e0a3a0c3532c51193f98a12e5fa666a4bc91a326b2557a28491bedf29d))
(br 128
(u 4 6 0xc725f210a3a59379f98f1709fa6e6f23)
(br 103
(u 6 8 0x12354d0209a31cbe1a4ac95cf448d8a9ad6d4757026af632516474b1359791115f2dcc5a0c3656596473f)
(u 7 10 0x121257192bf3f07d2f49f9ce8a4ac95cfd4b86abc3f9528cb1c8b8d391a0a8884ea1aa34c90d2bcc758869a6463ac68ec509f9ccc7888b52fe2e0d3a395f15f471a72f8685bd5f9bd5e232b29717538b731463c4450e0e16eb595c845150d28e7e63c5d633d))))))
(br 105
(br 144
(br 128
(u 6 8 0x2a46909f30d3b053e41ce6e2ba7d4142a52a5ac75fe1175523ad14fd3a9913f4dc93a3f534e98e13d4b16e175424fce4972a5febd)
(u 7 10 0x44409f9bd7e228693127254cdc97c649c94b4e47a1f2a54b8f954c1c2a63b0d4eccc39a6e22dfe3454186855503454dc9c8bd54bfc828a95ec351228a9bc442a48988c354e2b29a899a0c1d0d2ba93c153b1f))
(br 147
(u 7 11 0xb7099278dea720a29c9229cda5a8b48887ccf61609f85cf4e7372163150ba98c513b82c7c5e8a77cc2e8a8109e9471d8091d47e0e26a7ccbcb59a2958590b02fa2c735392b2b202bd216808a527d4ef982a7449897c2d9229c49916c514e4984f4d66f97c2d4a26680c651125e1cd2a4e4f982c2d3ec7)
(u 7 10 0x1f29d3fc7fc1431d05ada6617f378587ca74c73fe031d26a12f85cd5520bf4be16a56390117e4de5f0b7cc645652f21680a0a9f9a89d958859329d68c7c5a632217398285292f53ccc4f6570b7c93d2831f23e97c2d930d)))
(u 7 10 0x22e7f49c49d6a8c87faf4a57d82a63a3edf29f2324646baaa7ebd2724292e4e48525ce254a953b3320e3ee2e45e8641e4e12788ad50514e9ba76958b565c668e2d4bf13e25d4644506fb99ac49a9523d820c975ec650565849d19aaa7e3cac45a919414b5aaa7ebd065ccd17388bf5488b3fa969701)))

set_option maxHeartbeats 0 in
private theorem b171 : ClosedState 218 (0x6000204000000000000000000000000, 0x2000000000000000000000041fff441000000000000000000000000) :=
(br 84
(br 81
(u 6 10 0x8a89f36c4422652889d44747d21a641c5010ad434e28090e0e47cff0694990e8f36b248e90d8493f4be2af91510d186d7636444718a83ed23193465aa5)
(br 95
(u 6 7 0x21c9b0da216717ca7c419334251ebd21226e0e7ca64439064c84d0773711199a0d1e4b4f9444e2a5)
(br 151
(u 6 8 0x42c8cc6c071b0ccdf3150997c90d6497b091f620f2d68881245318c8c9122bd84915263097c9ac5763234519968618a836b261287)
(u 6 9 0x49abc499234a61226280cccb58a8ab29c5594f4f126af939bc4c8bd378cb499332d4a69b5568f10a4c88f2650629e9f23d4e31c296a29d9f26d3881c62a6f3fc1f26d55a3e9687))))
(br 138
(u 6 10 0x4fabcaba0a2229c97aac1c6c288a9502f905fa7c36a958e818795e89e90e5fd3d471f661cfc156799994663cbdf2a1022cf236cc425e71458792d50341868a743436aadf24bc559e57ac9)
(br 132
(u 7 12 0x97a1b2905f344bb1b26f11206639a2868bf13f271a32f2f886aacad4490544481b24da184509b45fa4450905569e57b310324e35b32e5618f2f93a23071052660625ea72ada228450aac0f68f48abd7a4ccaea735b4a53f2303caac1b54ec9468444be658e2ab448ab4c84467a6d0da42a343caf542f9)
(br 150
(u 6 8 0xa51224cc0448a06c91421b52353939265562349f0f65395621a8d51b256a059acce42730da5ca443a0a52539207295fa454ad1)
(u 7 9 0xd112968923450f644886a02d14e85e9ecb78ce3457ea548ce426c46a8cab1393da7da2b504931e5e116ab518a31473b0a5539055ece52217b0120e80b448c83cc2e8a20b0b9cbe53a14648cb6a03075593ed15ac9c465f227a792fc4f4f25fa468a063c75f22fda29d20a5fa467217f013256b03)))))

set_option maxHeartbeats 0 in
private theorem b172 : ClosedState 218 (0x6000200000000000000000000000000, 0x2000000000000000000000041fff445000000000000000000000000) :=
(br 100
(br 138
(br 99
(u 6 8 0x29c30a945aa1c2b4851851253a8c94939508569b453aa662187472674d80853ad6829507120c954486b28c954992b3e498c354f2f)
(br 134
(u 6 10 0x184569b44bd4eb5038a5451a5ead36855af4ad3c92f29d533105392a5e8538ed5a8117a569c4f2224a70fe4bd4e715a93914697ab4c341)
(u 6 10 0x24c15b2951526146ad2354e252a128a94cc52b2b15a1746d52d0e2621fcb5a0d2c4c4db594ac0c4b46db78518404f28f0f28157a368af906b97931504225573d11249cbcf2282792d52abd)))
(br 128
(u 6 9 0x1052bc7caac2ad2a818956397b0923683a4646d2d26e7e63893c14955e89581ad4ae88d5d5464944309596be428d1a9712a48d4e4988f359b696a9)
(br 133
(br 151
(u 6 7 0xada62c70c7988ab4e4a97cc9c6389598e93988c714e3ac95f3090f9458f941c46e7a1746b46d6d8f2d)
(u 7 9 0x4a4a7c6c7ca632712596a9e8f85ac9c7cc24f33d24e2f4859c868a9d07206895a8f915b3184868a14b505d0cd5e5aa465b050f94c68a29f1b49e7207529e4ef92be1fe9f31849272be7f07593ade4f6be8f10d9ec7e5a95))
(u 7 11 0x1532d11a5052f56c244365a2ac4f50b3927293a06b505ab44ae435572d44c7c8889ccbd2d868989b42cf2f8681d52b5f95a5c4692af98492726e7f2bc86a134f056cc6124c52d86cbe522368889ccb61a9122248c9cc6e1ab512a4b89112b57a3493a55f3099e905097a465b0d0b582c0e3ea7))))
(br 94
(br 138
(br 84
(u 6 10 0x16511f092a2f91f235cbc14438c653a233332d51247d2f13a1c5123fed251464b5358889333ece28911e0ff36bece2933cc84469013a892a3c419c53abf)
(u 6 9 0x389e461a0a2231c7dd164216a952672180a2431df227e4051e9d9084ece44ebe5094a89313f8d9fc1f73f7ca757e243254249f8ff90c44187614e92f55be4f2a1))
(br 128
(br 144
(br 84
(u 5 8 0x20c8f1d499a24478eabf2a623765a38bf3ff02106bf47eaa26f65107af9ff4b479252d67e6b)
(u 7 10 0xd29aa0a28f257ca447f8ffcba7e4953947847a7f250c34e96b395f893061d64d27ca74baa11332d4b2e24e24145dba8aa91e5572a689594d6669d2cab59ca24284aa46505488a13681ee46839fc4fea6895a8bf2dcaf32e22c7bbea7d3a99))
(u 7 11 0xd6bf20b2720a359131b11b5f9278288fa5491afc1228b2660b2702b31e0b1b9ca749c89fd74978daa44e52a48d7e13d4ace4264f612b3944cfc1327bae97727f659cc8e360d644a544c919264d644c164eb52369390b41ca3c6c5060e24663272369bc8d2a5349bc9435a6f231473fc6d7f09))
(br 133
(u 7 11 0x2a49cb442fe6e28b3792be42757e2fd5288844ce5a31b09d2d5a211e9dd14a917f4de624e44cd164a9d7cc9c284a94b9117c91b11b5fd1d373f809a912869a13d9bc96b6971378c828d464a31e4f3112f27b37928ab27b3731e4ef9498950790946d2d64f3d24f051358dcbd1309)
(u 7 10 0x7cc1c25efb8cc6c1331d435076888ebfcb2c346253997986acc1d522a64dc1df32115207988a8427cf2d12a64209b2ad6ad10889e54225537061818792d6735b688444e33354c851210699107ac9c4389431923616b2183a1a2435917f3981b453b1f))))
(br 90
(u 7 11 0x24e13d4cc748c9d09e95a9ca68199392fca51a52d278288d88a2441e022574f47d4e4144a67241529a68a388a3512b7039a6c5597d4e274f69f0bf9c8bf34851d6d371570b4488588107e598ece420d2547824ce4f6106592e8a32fd2138ca53a23b3d4bc6920a43a2442e96436724164e81ca54ea5)
(br 95
(u 7 10 0x4b52104365aa548ca414a42cb450c252616ea1049428c740c8596a94ff0b12a0da8d1d553011465493e2424866a20c87949aca34c894d4459e528696985ce4236730310b9c9f21c42d2b69bd2c38986532d1325663e2647194c854a9d)
(br 91
(u 6 9 0x14b1f0409fd2b0924e202a38d91f11b4cc043691f3fc2e5a28612850f91b53220aa7528296167f0ca55a242695f2e8daa74aa44a594b0db594a8acc7d4640642a9)
(br 97
(u 6 9 0x752128926296a429d10a11b96a15324b52126a97a8f094a90b25c81cc4f94ea9c1471b0898590553cb50a4b52f10d96a8c96835ca4a3214ea9425e022951222497538529c490a653aa9)
(u 6 9 0x4a85b1ad1e939489525a8785a942a5fe2549f0de3a8a944cbe161073a9129580848a954e42c85c9c94c6c52c853aab)))))))

set_option maxHeartbeats 0 in
private theorem b173 : ClosedState 218 (0x6000018000000000000000000000000, 0x2000000000000000000000041fff641000000000000000000000000) :=
(br 138
(br 88
(br 70
(u 7 9 0x970d6a712a428c28f0ba0ec5f42acc2b8719984f2136d3586b53a8c848715381b059928e36d30a4c30f2513c92db4c20b32d19d6a3e50d256127b13faf8c305f339ae9619e7627f2f15f4b4ecf6424af7d88bc9d19152a4d463683)
(u 6 9 0x186850a938c344892a10238a3c0f7273fa16955a91907f93a173d0f95092b2d429744a83da5cc21fd2d0631b0c3a69550aad))
(br 151
(u 7 9 0x5eaa4548712a2a0c9495859d48ca1614683468a8c5d3316b4138a24548a9358af5191942c30a128d5f8849bc8b4aa4c2e85d28e322bb272a8a342c2990727388a35484b906a3091c0891b8a825d08e52e160aa6faf9ad1aa7)
(br 95
(u 5 8 0x51d17859d44ecd68d892d1d17859064fd4342c85a9e9fc6cf67f09da360e2362e45e1693)
(br 74
(u 6 9 0x1666d2d422d1249893468b32d55952cff4311ab288f2973fa0c9c3498613936a851146aa4134a51febe5bc9691784d7d1f0b)
(u 6 9 0x29453899a9ebe8d12da5a670b143388ad3f95216a59a367a15a7f15a468b32b4ff4308f1fe9e7fc64498b33faa6968714a56844a9453ab63223d5222e6124c1132757a9e4cd3b7fa9d1aa3)))))
(br 132
(br 133
(u 6 10 0xab2be14e8d2b4f2489ec445395e95a4a9b43ed5f2be99cdc1ceba54cbe4a4dd314f62e414b106f3d93be44f65e2fc9ccbcf62555ab311e4149524a95a6e939fc3da3ebe127475f9312535b3e65e97)
(u 7 10 0xf6950a91eeb695a34236a229ea34166a46cfb93851a5e9725ef99988dc9c939fc4b87b174a393a367aa70bf5e96a24aa917a96a7b274ac044b87f07b2ec9ca94a83e6bb252321ee4e54d34fa25c611e55a236972ea92a9b272863ee4f291662369740d273dd1c7c86b4bccd1ab1))
(br 141
(u 7 10 0x4492ea311986cbc5496a569392d4a9a690596ca446a6a93cf48c8912165a49ca6c656a25c94acd52b1127428974643d9629fc9d6a1b436d34bd2f6a5a5f2d54c041eed226f2d98859a63271574757859d1d175f88f101bbacc378c35752e3dd6c54cc65f0b)
(u 6 9 0x22e296324ac8ba326b99ac45f8465fe6b1ed4e24496aa4b558ca44de321534b8bc0425566498a58deb312d59d7cfe24d7e49d5f0b))))

set_option maxHeartbeats 0 in
private theorem b174 : ClosedState 218 (0x6000008000000000000000000000000, 0x2000000000000000000000041fff651000000000000000000000000) :=
(br 98
(br 138
(br 88
(u 7 9 0xa0aac46853a15295594d1743e48f53a1507190f93e8f98b9474449384afc99a56554a58c820e7f2715f337c94729295c461224652fb0438e68d27d564345912957a04f629b194243fc81176c2a6ca4a4c4506b5)
(u 6 8 0x8caf57e1415faf61291232294ab4388d519015fa84222ab40846506bf5e8fb2fd4aa913a15220d0250cbe321568121ca37d897a8445e525051797a057ef9))
(br 132
(u 7 10 0x282284919aa3424e630513785a2e1430593be4569399ec442fd052229f17ead4895242c3e60a8b13f3e4ba8350af44697a24ea1112a998888b44a12a60e2172945c51a0b277caac156ad1f24ba390349c3e712714987cdd4ad2e85697b272a622b1)
(u 7 9 0x54be42fd5319082a75f29f0e2549199c85fb465aa50bf5488941d6a16a7b224a596ac44f8ab2c4344a9559b66216a55b4496842d356ab13d9113445496a96ac5120bf6890148ce42c4f234480a2c5f9ed232d08755aa54b1b)))
(br 104
(br 132
(u 7 11 0x4154e9525a7da745f9521ed6a9f03895246ca53a10597a354e8089f0f94eafc468f996a0b2f85aac968939534d3e89720c85a064b9ed6a312710751766f254e85367a9496d4f54db58bfbea0438a9a1cd054b64a930f61e47325ce21f6f92ed1c4a5f62665496b4d9bc451ab1)
(br 144
(u 6 9 0xab54a94529279ea9c528a9498559c45490738a953b2920a25a710d27f2528eaa54b010fa4e89d02ead4f6445f67fa18792764e2fc5a8ff44666fb151accb552b1)
(br 141
(u 6 11 0x9d2a45a9529f10b2a60224eb55384e51b1d11b294eaac94894c9c82d454e49c5faa60227c13a44974559ae5a82cbc558b53dafe16a510a4a53a149859ed6a52d372a2fb4b552b1)
(u 6 10 0x85a85050a892547672bf4e92940457cfe4797f0b96a945457e5496a20d4f1275f11d41e76958b53da168f07949afe5ab1))))
(br 138
(br 140
(u 7 10 0x504ff27615351274d6274bb472668d9fe09392c2c3dc6e8ebf23615f47cb838aa49daa895a4c4956b591272716a2a95e4ae12494714e8838dd1d1eb111e449262d420e8e8f588b12a284a4ca7a12458de9d3b857aa2f9938930937c9acaaac51b2f)
(u 7 9 0x2350b5ad552122560222509588224fe54c0696b51f220d52106a9404929258bbe69611b5150c849f30ba0afc2b3174ec56c755216289162a9888952fc88a8e54a1651e4eb1848910a593c84bf2b24cc41c9e8e88ac5f2fb))
(br 132
(br 133
(u 6 10 0xbea6b41082d7d2e2ad5e0f75f25cfb478589ed7f4713d7d93182c9c18c499e6be3e48193d99d7d6f47850cf50512665622b14f82ea4c7b5fcdc4652623c6540481be9414dca4a6319a393123e6b2f)
(u 7 10 0x3f8bf46a443fa849c8bf92aa4063939748f5082ea843ee42a999a9c5266ea189312f114688124e4e2fcab1127c92f373ed19998ab2325d2367da3c4788f938c625cbf3f9031f727469ee8eb124e2367f2a66e08f97d363301))
(br 144
(u 7 11 0x3ece23fa32f90f98c9f65faa41193cbe41e52e7caa666a7286939594447f49c5f8cb7daa4beab319998414f29f9ec8902be06838ca0a5fbe430c7b3f95297a3ac4224fe0f99ca848938850cdc3e64b050a3d75f3194885556538a256a19c55cdc32df3192363e4a555afd5301)
(u 6 9 0x12785c1445d7e5ac043e53a85a0a42d7e266a3d1425d524ed4563192165485a9ed312b254a5d6242c54ac622415192329ca74124a19c91214b698cad4559625faa6031b))))))

set_option maxHeartbeats 0 in
private theorem b175 : ClosedState 218 (0x206000000040000000000000000000000, 0x2000000000000000000000041fff649000000000000000000000000) :=
(br 100
(br 88
(u 6 10 0x21294a544a92e81212466ba7d28a24a559f95e4a612081a0c94baca6fa46c4a9cc1ee1281a6a342493b16e35282949269a5142de9b0938c34248ae2dce61fd5212e4916e57097929cd2b2d)
(br 81
(u 6 9 0x252cf14b46916c5139277198a85d94ac28121a19e8b3888a8ed5945d034111f5387b25a8d6296f56486cb59ed1094db54b4682eca439d2e5b01)
(u 7 9 0x678a93facc31522af216a71125760225a6154d4e2dd9e27f0107f7fa9c22e32cfa5a1c4494e22c9757d236784b14e2cca780a348aa16cfa590154c405123f92c85b3eb29518a22c33e16972a761409394a442e7294dc46798b614882a76196ca5a305)))
(br 104
(br 88
(u 7 10 0x6788f13c7f5292ebf10b46cfe07f8da94b6b714e7b09996c62a4e6b478b71378d8a996a94fe05723e46c5256b70d695c9d9ea311e278e652446ed296ca54a11f4d092714487f91e4f1fcf60d27b14a7f9c52e9b)
(br 82
(u 6 8 0x153210894790b8dd244b69a17f0bac84593b4b4b63b390539b636415169084ecdc85d2e7216442eda4923a85ce485d365b29)
(u 7 9 0x42cf705085ce50994a044260a0f244ce68225c93a8e528d12108b9ca063a11339113410894d86d224cf51ca51a14f2325284b3c46a260ab7090a26d20f321ac849e0b3d0cf9ea024ec96121e43cc845b9369509d4dafe72bd)))
(br 94
(br 128
(u 7 13 0xa722c49d9e22e0e9f81acb3411192dc86254fe2432735a64a915e9fac6c28f159a5a32a08a5109a0c1ca0cfea6164b127e47a66c29d24a9e844a7e8bb29234fe821375f50c58e4b19accdc90a7a4f4549122326b4cce6ca8e9232dc9dc66b31b)
(u 7 10 0x23ed32711b2bd329b22a53962a9115908a7224478f29d508576423ca8490a8a1c62b3b19e2751b3fe2b2558c644850b10290b3d321fca09130b123a0a2a85a745840f47882dbcbf4eb3d2233ca7454890b7ac83cd86829d5085b47b411425d28a51e7a9907b248a0cdd434d14d4094591c956309))
(u 6 8 0x1225926491aa452e2a8113720aa75083da7cae8838aa0563190912853212d36a860a2a5630925a13a96a663a174a92056301))))

set_option maxHeartbeats 0 in
private theorem b176 : ClosedState 218 (0x206000000000000000000000000000000, 0x2000000000000000000000041fff649040000000000000000000000) :=
(br 84
(br 100
(br 88
(u 7 9 0x4a5451670910a5447cd164a12484a142cc97a2c96fa2fcaf12946d667fa6a343234d8a838d954da2c342e27d2364a2628d2490a244af252ff2fa254851e886acd1a3e9fe960714a90a3d1464d14e7f9f6b32d)
(br 95
(u 6 9 0x4fc8143446ca429f2545d1a61c6ca7a1a45d4f137373fc2c4697a9680fc5751a34d62368d2f49689b5edd42cd1b4b3fc0421546244994185129536c5)
(u 7 11 0x10b57cff22e43440a1a379989336abc4b8a52cd1649881469fc4994e21aa79159f9fcffa5a1c24ebe7f94d2630d0ea94a2b2dac8ff21680846cc62a7fa5a544b50d1f88d8d65992ea77f8c312b46cdb2d1870d22a8092e5293b4ac454971b36dd462a02252a69b50d2b40ca81a894280a628d8ad2cfea3)))
(br 94
(br 95
(u 7 10 0x42cce9708180901496325fd69919012b2919144b9f37d9ba6c4c62e4564a49539456024e545125b2a9b511258ad644cea253e2b4b8c91910bbf92c266fa61067a5a3685a361224a8bc0426c6a30cce4283)
(u 6 9 0x20ea620cc32591b1914e54d3e26e7fccc5964f194b84ea2b231274ea3e12e2b193cc844d91a2245785792c3f8d6b21c499496428311e4ca5e32b1))
(br 98
(u 6 8 0x52a8c4ca9a26453d36b2436eab1146a111e4f93219c689c499528a5265362641f6a2404d196a95461029f292808a59ba6d86bf)
(u 6 10 0x11a15f8fb0d2f2d0de0b12da356f23032a94fe2da8d14b4d2a296c76022529921630e522477d8ea953a25c1952152a0c5bacc10d4b37133a293390c8c12552a0cb332cb562bf))))
(br 100
(br 88
(u 5 6 0x1f44294994848c261a770494c28d8a88a90a25c7ba2a361281)
(br 81
(u 6 10 0x1b41128094b8aa368a81084a055a48c4dd9cbf52d1b291418a89fa361232ac5295230d0ae29f233d80da758098a571178a9fd1f29eb3917a5a9d1b1b)
(u 6 8 0x7f2bea8a345387b4988b32c7b48b144b62e4351ba7c2c4c485969692527f217458485a6171b16fa7c3496ca5230508d41848a0c94a1a938591f12440ccc599fc4997a0af7740a4536bf)))
(br 94
(u 7 9 0x49c2e8914a90958a6c15fa2c25628d01762e8fa4e160b191c244ebe536bf13223c53a4a9d7c8a891b9e95385c9c91a428dd1e130514e17e93c9482a4283488bf808489329d7c82651e9d24a18d06910a73d892c2c7b419e56319)
(u 6 9 0x4090552a9c2fc5fca51a234cf27e0a4a44fc15430917e50c044260a275422751540be49194d8c8429f4246531727e5a129515f3230fa53c662a253230ba3890a7727e12b1))))

set_option maxHeartbeats 0 in
private theorem b177 : ClosedState 218 (0x6000000000000000000000000000000, 0x2000000000000000000000241fff649000000000000000000000000) :=
(br 90
(br 94
(br 147
(br 88
(u 6 7 0x9ec94418fe39d4c88a463987b4bcdc11e8925d365449f94747d24f71b046a3d5e4552339847cad2eab)
(u 7 9 0x9e9fc59915535130b246a09252862a456169d2465361625d4d9ea2aa716517642125a5a47655052a52451e9625f3991d9465492449334135c04416ca08b4b94b39a3ec241406516524828b4e68f29682a06a64f521091a8c166ecf))
(br 141
(u 6 10 0x1191375912e1cc979ea9c39847a255205da3a6ca3c6423e8e40a23514bac4a589bd35125992f0b0b7466b227f4b27323b2c042fe8e12ba3a5f5142e969194d257474be3315)
(br 87
(u 6 9 0xa74da1654e332f115488a39cd632b2c26784d9cd620734dd7e2b3f147979234acfe24501246b14696e45d2585d2c5891e1628f2668e1629b4b846a0d0333)
(u 7 10 0x2cc97a2c8a91967cac9792f8099e1fcb0a6f0133c9587b469520bb2544536b14bcfc4553a5388f4483cc2d9e54d072972b08f2651283a2b171964dc8cfe203210ba9f044a6cc64bd17671419b95f33e8f2b12f4d8fba8a86afcfd2f33))))
(br 100
(br 134
(u 6 8 0x1411339489108b38d062aa716e45632cf0914584e5468d68b1411b89388b70928c96e812545baa69ab1)
(br 104
(u 6 9 0x272a2892a3eca4bc9ca8e52494a5ca6fa8d1629b9014795694cb424e4b51aa36792746c33d1aa325d634d09b9f96612b93a8d9e4fc58cad2f3d)
(u 6 9 0x810ff0133cb694b404fe62962a922a6794e11b7d5b52d5489ea9c1fc20a5e7ab14acac5b51a2567a27b011464a6969ec54fe454a9628b32024ace3155388388d2fa043fa556317)))
(br 104
(br 88
(u 6 10 0x26c26cab39c9c24e5f3987f4494b3dc6c999379f9374341ae7e99e4d0a20440a1448d8a33d6e4fa585ba25524dd0714d46a24cf93a8c234651ec85a38559c4af9529389c2364aa692e468890297)
(u 7 9 0x12742c85a4e9f24ecf11b9c90ba5885d364eb711e5f5479789ba05234f92341d3f5b92725ca5853d2e4ea367a3442c28c72cfa68fb133afa17379ec4424e9f0978da4eab5393f6285192f3f081a5c9d9f05))
(u 5 8 0x83a6424420f4b38d05330d1425c5494c9628ba1a9f13243562a9))))
(br 100
(br 134
(u 6 9 0x610f64d9338ca9c46b1431506bf0e2408a0a34c231522a307cccccf08da0a6315af94108d38cc413ec291629e4244ee5494d3e87714ba2a2a812a51ab1)
(br 94
(u 6 8 0x91102204c231523052164989162afc2a462a450612657ca9c9d473fc2e4a11f53045cbe664c6974514b98c6d4e79)
(br 124
(u 6 9 0x3eac41c4968d1315864a29e4e1f44c5625462a8da2a049983fc9d338591748c36c9d8a20a7529c41b14a5a66b1a9849a34b131485d2c1f5621f6a746cce8a8f054ac4faab)
(u 6 8 0x2034b042a8cdb310f251c542c67a3e86d56828d4e6d46a044d51a328809fca78d87d22a1fe1667ab424d7e51a3502b322e959331273f0ad98cae5e42cc55f92b4fd62a9))))
(br 94
(br 60
(u 7 12 0x53cbc82cac55c8c918a9315f73f25e3f8a3ac4cf12315469524bc53cad2362d2c3147da76c2416a624a9355c9c51d6249d198a98b1b2567d8fb4191611ea9315573314b5f92b4bd277d8bea8f2f8c92546c7cc9e0b0b)
(br 88
(u 6 9 0x46c8d192468ca222364a8f2640ca530ca37929329d04ca767e44523478812325dca8ab0ce2ea0eee912822227b2660a26c9906e9f9edf62d69fd14418c53dc6e4661)
(u 6 11 0xa0a0a80a248d84163625baabaa29052fcda1ed3a9920208f41a757ea921a4e905434c62767e144a90f49747919484952d647a7ebf0832759e85c172a274972424aa0a8304d4fd263dafc47aaeee91)))
(u 6 8 0x43441542415229f2a44f956504ad7d9278295223c1751a5ba744ccdaab50be4918429f48d0ba3882ea8d0b0d3b8911065083755a153e4b442c3552b1))))

set_option maxHeartbeats 0 in
private theorem b178 : ClosedState 218 (0x1002000100400000000000000000000000, 0x2000000000000000000000045fff440000000000000000000000000) :=
(br 105
(br 88
(u 7 9 0x2ac1757e930f69f09199d364fad44f8892367b4d9fc7f9251379597d26126989ec8926e86be43d92b46cb7234fa140eeff24892bfcda126ff1fd5a0eebf27d2f3d9054cc3d8d74517e7f9b446c81259fd0a97)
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
private theorem b179 : ClosedState 218 (0x1002000100040000000000000000000000, 0x2000000000000000000000045fff440400000000000000000000000) :=
(br 129
(br 88
(u 7 10 0xa716e11f5b3588925e3685a0c27f2513f92d2cd64fc8f21a4fe4acf8d80ee7e7f27e4debe8f1231d92525838a3cb635b3e56a317e16d1e2361ff6595cfcda11e4467e596472b08f0d448710c68f4ba6c4d8a725dfe25a29e3aa114e4d95f4bc94fe3151929c976784e92ec70e6a726d1e7b)
(br 100
(u 6 9 0x2b5190a3a9b893d91948529a9880a1ca3252f746c342f8de0f6236fa5f22cb73f89d11b0d67cb42765241d8a48e0254c691ec4a5468d67a1725)
(u 6 9 0x11d0a3468a388a0a183338eb14a742c42e4a2972521a83cb51a4b62208b5b9a44cd3f4f696750a35b94b7f96711b51d2e468d8e89e85bd2d5b9fc9453897458f646d2951cae0acf)))
(br 136
(br 158
(u 7 11 0x58c95d5d330fb1466396c9b9a58b3f09f608892844f9a67e534c153846cf74d31e2dcfd6267dbc968d3928ff26f1b628317124fe6a85cdf0229c60a7ec527eb111b62b3ede8519e44c35cae5a19e46e7efb112429432b62ce49592b4692ba18a733e6a97)
(br 150
(u 6 10 0x4a44f8fe44c2c135294fbdc0fa56a7cab348519cc60a7c49cd2ab46855c1d92c50899ba52cf20e5f4b78985a66f2bbc89bcaeaa54cacad32b3024ac7bb4cfe4ab1)
(u 7 9 0x4e4998c53de7f2522631b352537d82854ca454b145bca96281ed3ef73ae364aad04d09f7ba167515329181a38714084b8e43faa4da605692fb4946ac64b4d16727f594f8d346d6256d9e23693cde164dc9c92e33ec2fb26e91c96671d)))
(br 80
(br 88
(u 6 11 0x5d0759e87d2326da6c140d319a682e84bbfcdb3d276cb252ae2e8292490e65db6bec9bc669a25c27f1b3992f499288112489056399e6731d1590973d90b472596e08f39d1cbb2d)
(u 6 8 0x23ac507360c2c1d6521d43aa9c1825d34b163a1273fbdc9ea4ea7096b04e6c582a7c46cff1d63a075ac93d289028511e40a5e0acf))
(br 150
(br 52
(u 6 8 0xc929ab14a458a524a61a49c975597c18b354f99e315928b156315920bb37435632528e94862b24b186956b7)
(br 66
(u 5 7 0xb7144859376791f0526e404c547b2469946174829ce6e17d2fa4aa347891df61ab1)
(u 7 15 0x27c5d13f8288b9a89196f4b2b612f646fa392f8cf4596f350b795a4b05b89050392f9165bcd4a233c5f66a5f0cf9aa2c45d3f9ea0aa5ade528d27e416561cc9712f653d94d4a494ddc9fa6b65468a5c044ba7446b3e5e85b24388922574f2daafcfc3897c49be959324a2a1b239292333d6eb1)))
(u 6 8 0xc915a1cd1b351014f862a7ccf4692314e4091b5bd35630d14d8c8f742ccfb691307ba6983192be46cdb2b9ec142374d9281a58a8d9a8859ee9f1ee225512b33d8db3c4de9a9eac60b49)))))

set_option maxHeartbeats 0 in
private theorem b180 : ClosedState 218 (0x1002000100000000000000000000000000, 0x2000000000000000000000045fff440440000000000000000000000) :=
(br 98
(br 99
(br 85
(u 6 9 0x722ea8c8ea548e9f236a344d523468b634cb4259351bcff338875693f23b2341cbaa10b13687a1be4e5941c57e6d398b154a4c474ad3991d2b417ce68d30832cfcff3695311)
(u 7 9 0x2346917e539529311a2a4ba47439afc8eaa58222d5aa103dab4c211b39147271422b51a736091d4b5531113e0db1b3ed062471b11f2b0659f93efb51892cb44ac95dbce69cc441e51f033d895a161ccf67917e0e7253d81e45fa364a71958bf859b526b1))
(br 105
(br 85
(u 6 8 0x1073e42d984254de1851e6d0562784f369230d32d11ea1444c2a32467c90547437d5d654991d509e49892d2246d9192d4460ea9)
(br 88
(u 6 9 0x26ca110d5f9fe932662d8daa907b296819b6624a50d7ca0e7f2524463686a8c3fd1a5687fcc4f99e93796848eae96d649795791d961a85)
(u 7 11 0xa90ff888ad82cc45195228d5b0714ef920e1b45197d2314707568afa9e979b497c8c46be54ec911d508a9060a366a8ea84609f285ab8893051d3e505a48449828d96818228a151b314ac495ee2a57e63d5f51cde229f)))
(br 96
(br 79
(u 6 9 0x1f24f622fb146bf07bd5e6e1d4399767a96a3aa1050a2d5a1cd6e1a417cf939a4c39c45468d0469cc1fcc2574e6a1ab87349e221cc7dca65b05)
(u 6 9 0x4687f49ab449aa450a9c5082ea84f6285260e48197439a4d1aa30474f981afc2b89bc1481afce68d4d8671fc4164e8d9cd422fc8d85d39a848192917f1b2b867a6d1b17f2b39a3546b7))
(u 6 9 0x17ec317eb113a1cc9d968a32c61ac914e2fdf2142a7648bf17eb108b96b25522347ca2282b0c5fa7c8693743536234a195ac43d9162850319e5f91f2d95b2546f7))))
(br 130
(br 86
(u 7 10 0x56e6f2546440d9e5c9275891964cac7b855d272942c88bdd3e5bc50a23590739ba532d1f2508414751a1ccb94ba4d9ec11822634d32440e5698ca54e12731306161051106d98b24c37b849cbe24cdb3148c5ca5d62d325a40e7a25b27187038589692bb79cd037b840c25b78fa969e44b9b562c7)
(br 70
(br 96
(u 5 8 0x1673fc4aeca476ae9f063a4d5718f2d4fc2c8c89355d114fbdc0b7574f94224c39cb546cf)
(u 7 11 0x26ebf13695ac442d6e126ab5c88dd3488cc48890b2b03cda4da3f9472558b4c255562ad3d5384acbe9f7ba162467fc0c3dc44888e28e92544471a49e40f70392a226120617d461263507349a0725444f61114b64a192da206f701cd7f7149d1e4a39389b562c7))
(u 7 10 0x588589b53d24f2d98896b127106d49d84859586d23a3e67b4906d58c0c55cb64ad3129938f7036c94f61b4e2b169881c953185b1c27b2b27a5d1d54e1bcd311d49ca49ebdd0b4f827d1d49ca48dc2d6ec1)))
(br 86
(br 146
(u 7 10 0x2472921612946a8d9ec905493ab330d422e44b546b14bbdc91885d7c95a17371ef2388891ac4c98189d0e225cda25cf208d3dbe5112aac65ac709753931858c37b84acab838859197c499b43a8da3c9434b4aa28d0a7b12d6492d63a5d62d3)
(u 6 8 0xc97bcd4469f258a149494564c0c7ca8a428f73249d1ee54933a5ca66b2d23225285a7c234a13ab3d8229d0b0ca23519a288d4aac58e304a742c444eaa28974aac5a71d))
(u 7 10 0x2fc7cb043258e3a90a3de8a192c71928cbde6a15d468714b9251d552c7192324b18cbdeca9326a17f357c9254d58e24ab1325ef2d2a28e8a890a3ad149188d3dc32aa57f25588f70ea929252eaa59303))))

set_option maxHeartbeats 0 in
private theorem b181 : ClosedState 218 (0x402000101000000000000000000000000, 0x2000000000000000000001045fff440000000000000000000000000) :=
(br 129
(br 143
(br 92
(u 5 8 0xab8ae4c927afcf42d63a16a8d56dd486c844f51d5291b5d)
(u 7 13 0x253434fc50d6523a7b94929506f22dd51868a8bfd29988f90aea96c6aca3b293893f13146d04bf5b1418d92d28f5d1377f25aaed6e529524224d320934ca6eb68d95d635572d617372829ea622b33d133418d91d868a0a432b243317f91b1225ac2e6e15a0e56b1916aff25e52a7))
(br 140
(u 6 9 0x26ec53dc26e9b7b98a294b527a9114ac753d3c4de161064dcdd8a09385a95eebf14a2d54e29d8a11b2b257377bbfc5096d3890650d4f2374723727538a52b572cf)
(br 152
(u 6 9 0x1b41b51b515d4a709b2354af718e4365223b295b84521b374cb14a892b5b92b48d8a93b3c9399e4dd7f0b)
(u 6 8 0x12d25b4121667c8442e6e6793b4ddfe34ccf11a9326e26ca3adb167f2912d4f62242cafa3acfa090b1fe5cb3e422ae4367f7519e18b6d9f83698b6d7fda47f90b3159e18b8908d49db50b5fd76532b))))
(br 123
(br 94
(u 7 9 0x2b3011f2b4901a8cf49b95186a37410992691f44889889f3450857f9593c825ef24d2f2acc05321ff6d245450b3328e75944c841364d3884ba6c599367f2a2aba4226e8a939b91b8094b264a29b54f19)
(br 82
(br 143
(u 6 8 0x24c5192c9596c49c97519a66b13d2528cd74c20ec8142832904994b9ec10b0d1d89392e7f24894ced513e5029b)
(u 6 11 0x41c2c5b26c0db1915d42e5291836d2e326149921061bca024dea246e7b1942d5c121bcc35324857227b237c84352e0c2bfae9a4939dc21b5d30a4e4ba4e533b20e25d5d91a4e127a285baec663711))
(br 76
(u 5 7 0x2e6ba2c69b9368b3d0a1aea1ac505731d661a4a1519728d)
(br 79
(u 7 10 0x8115d3a8d2b516a6288fd041a4b95a92b5d9e9741a48fa2242a056b0d0714b91f4444be347aba8b9252695a893a0e810fe69b4675a283a9a4f94650aad1314a911ada02147694491f28b237c87caa22920226e6e798c95128af928a8905461b3724f6dba96dae9a6524444894b2da4d728d)
(u 5 8 0x46d955a93137112528d9fea117236a7a1fe889e4a11366f568b3222a32e51ac3)))))
(br 141
(br 128
(u 7 12 0x2bb1921b2125f3d28e13e8d0ca5ca94d208b2b95941a7c5ca9486a7a9942cec28ea2ca51aa694586c7ca685ca36ba1b457632576528da2c442961aae834a26d22d35311b5d94cb4488aec853226f2124e4dce73dac95129ca8d4cacaab2157632bd)
(br 143
(u 6 9 0xe69f13e459594bb3c90a52a70539cd3e4dd1656529464aca274257222486b20935d94852a9e326d0fe448bd53a642b29f233813993734e4e5642fce7290564768b9bc66bac5)
(u 7 10 0x1111425644c93f6f4297b1925a446568cca42268226e7f2b35713e538fea12f6330b119039d5c765fd75425bd278885e533412272996b1454425e33575095904a15c0eeba6d9ec657a22cc595c6d316221136906534d6489ca65acf)))
(br 105
(br 147
(u 6 8 0x52db4b92325367aa709f6387ddb4a794b142e54f3785f9f92931d3f01126a7a5e09149ca449b1d3f0b14e25673a290129e5250c235272b12145c2d731f)
(u 6 9 0x7517b0129c5e9cc15a52d5cbd1cd274b0ad49a022b480af63e9723e14e993e58e07334de480be61a29497a3f932b6808611ceae24e7f5d15b3ee0e8583dd6e3f6f21a80d2e532d))
(u 4 6 0x49d4a9325b01056cd53e10a8b52893a95270b)))))

set_option maxHeartbeats 0 in
private theorem b182 : ClosedState 218 (0x402000100040000000000000000000000, 0x2000000000000000000001045fff441000000000000000000000000) :=
(br 129
(br 103
(u 7 10 0x2533f10b3d92924f1b42d171f0fe3d92707643add4611250ef3210a73cd04beca44babf4945cac4fe523dd3fa4842e9f4927f29b4a423265b2512bba851cadee49d0b1431f732174c5bacad160bf5667b692824967b5d1493ed163719)
(br 88
(u 6 9 0x8729c64a52252a5928a58ca0c46e3e1ac528ecfe25c892951ea30fe124731214495ce21b494a943ca256e2948947a6c29e3e18aa312ea70e69b3f81e49e4b8fe9b29dfe2942aa9c4ba6d1e7b)
(br 82
(u 6 9 0x5241698dc667a23cff47e52a7129466ee484a1ca41da862bb29bbaa7193d8ae989b4c6429c6136892da5072946bdc9eaba4f49ed752da482e50b792264217f5d0bb75137aec96530b)
(u 6 9 0x12142c4b890a25194dbdc3c9114493d8ca9c14e4dd94ae3dd1f34853c7c6992b8cbdc4d8a69a54ec53d8b385b24136a791853c344588b4dc7d12b7))))
(br 123
(br 66
(u 7 11 0x1625723c2cd3e1c50b67838a5b1110d3090d3ac84d244d64908a580b249099e2172152ae4a28411f4893251e0d29f3258e5c90b2b691d46374929a29c91a7e961e49ea954d0f2524c3238d8b689baec8c58d36422950726e8fd344f5fe9ba3723a88528a53a9634d41c13ead3ac8e8b19)
(br 75
(u 7 10 0x444ad1118c9ec256a32d9511c5160d3695149d8a71c63f513da044499216e22509114957a8f1118697a4365a25a7b22296cd4e23248fca64e2f44352d94ac53613f1f1458dc44bd8c92422e3e0934548622b9)
(br 147
(u 6 10 0x45911a6a9523033ccea5458fe53acc4ad6234d2b52a8c2b91e9b11e4450210279ac88146e3215c8316d9dc1e5214b1f445729f)
(br 165
(u 5 6 0x24a9f08b5388159af431c699697a4f08308f969ed3e61)
(u 7 10 0x1514b44fa0c538cf4fd3e7b07bada7625acf8d85b1a4a195a8c2fc46acd4a10645a954e1165d2525cafe4a9c42c85e954f2444d27b4f8bd2cc588d25e9ec1a652a54d8a727c33d3e831420daa553834a0c8f2053e7b0f611ea527e768d85b1a4a195a8c13e5ec8cf64652952a6cc35d)))))
(br 105
(br 147
(u 6 9 0x14725a88b142ad1e23d1251e461566b83c0483c2c44488d354a91a9c5b9569f96313d5354e5f52837aae0f1f)
(br 150
(u 6 9 0x16415e1a63956690d34b0a564a522ac8695669a58ab23f3f11e23d2b55c1c94a96de6123e9f8c52c4a79188faae0e11f55dbd12730d26481fe3686e4c4ae3686dbd1285)
(u 7 13 0x54480af423f3f22209f3d9125b9f94952da6de4a471324389927b15988c8c4d94e85a96ba6115d88844da44d8f75d8f9cc8095b8f901a591f40485a034b0a74489ec654952dbed25249fc7ca4d2c3d91225f1952dbea21b427d627b10b5391958a96ba8514d8f88897a8f93c91a0e61ae880af69721)))
(u 6 7 0x28eb112d42c044d4c983845a154b0b1563d89f1869648c45a9453ace4e4f496ac5014b8a542c52c044b9193dac50b1b))))

set_option maxHeartbeats 0 in
private theorem b183 : ClosedState 218 (0x402000100000000000000000000000000, 0x2000000000000000000001045fff441040000000000000000000000) :=
(br 105
(br 144
(br 54
(u 7 10 0x932bb1f0898f91f53b0cbf216b71321cd26818649ec714bac45b83fc2c7fbdd8642c81bdd7e10d819fc21b2924a5d62a51278fa5242c24cfeb15b94925258a54a708b81847d56a74be8cfb64ab42aeca44a1654461295ee8084d9fc4ca5d62bd)
(u 7 10 0x13b80c7441e161873ad15ee0f6992869758ab40b94bac44ba263e41d318584bab491a7deebd206ae8fa14ec99682c3291e8bf26cb4a6c354a0934c89b510c334984539272956822d94890b94992d44c2c529274fbdc4fd564fc057a91))
(br 150
(br 72
(u 7 12 0x17b4120e4b90b98a6462862c1d322f512072436a2629a485a6663591562ad4a5e98ac90c78583ded2a2a3cab0f655b1e461256288980d3e36264a7c6cb78bd398c94baae3f4910d7b923808a3c952785be40bb614a98a21707434248ca25d571f52852b1442d4ac32dd5b29)
(u 6 9 0x132c32dc4468a48d8e3e61af721a8d85397ea52b58f0b0b74ca1a113498dc7c0fe9f5ec044ae462663e5a4993241269f498d8a53e61a2645292ac912652be58eb1))
(u 6 8 0x214a74049482e51a930e264a9e3f03046ae4898f93d29b1f53a03272827c9274ae322b48caf64614abf2e4a4af63ef7)))
(br 99
(br 144
(u 6 8 0x42c2070b96881c2e1aa506f7bab4858f707aba90396c2d5a791078583fbdc3793e589930b56896c04648c99aa32f706f2fdee4f86f86c2d4a85)
(u 7 11 0x4050311a24c859a885237038cbdca5a4e49d2e11ab10b147abf0b26258b160615b0b103af8ada8a3458b15ee0d2a714ac50b794e49cde160f6a562c0c1dc931cc3b93e962be8d3145fc2e06f7488b126e4c64f0b14e8092742d631b292236a2605514066a1f32585bdd0b2d))
(u 7 10 0x17ea52b42957e8d0b14683e8d35149d5a1f44360693cc58a294ad17e295668d16f39a4e81b152212e4466ec32cca4afc2b66a93b250b2d1355f97223e67cac588f2711920d2c3b24da2c4f27f26d5a11b4ee0625d3640e32939b4648618c919232498691e5ca154b21)))

set_option maxHeartbeats 0 in
private theorem b184 : ClosedState 218 (0x4202000100000000000000000000000000, 0x2000000000000000000001445fff440000000000000000000000000) :=
(br 90
(br 88
(br 77
(u 6 9 0x4b9ec969c44dc3f91f2d52896d7d2f5b14a57d2e2de7f47cf74d1fe274564f679ae91b09e79a2a5b231929491115f3cd068a15988d7d6d9692d57e733f)
(br 65
(u 7 11 0x94df44bb1c4e9e4a088db24a98891b4ee334513b7b84bcedfe48d5b9b852ced4516756e764666f59a3c8450529b69415e51919ec94a67631a12e4b2950a38cec52add25accb44788fa797e7f94756e7e1e49dcb59f39)
(u 6 9 0xa712311f2b1d87f2b656e7695a3c960facf0cf3ca3cb64b454d7c91b151935a8c5192e07696c654e7b)))
(br 82
(u 7 11 0x11b1ae32a334c30a6c4a5ee4a6424a45c87721a99a441abe698a72eea9bde327b2724e69a3dd018896d2d22fe73914f6528d2965f8d310e5fc64861194ea1c4653aa3bdc74afa3ea783f89f479086f10a389fc8f7b88f33c466d29cd3c3dc7d0e23cb326ca7894dfcaca534b9ba0d7f0b)
(br 100
(u 6 8 0x1012021c48c9eeb28710b3a845a9c9b5b89b3dc844b95a0d2a73dbdc13469a984553682277815b46291280d151aa3)
(u 7 10 0x10b12e7b4744668a90897889d4506328591994a0427719948471ee828d14e518bf3a8a321675302605959d8a7ac9a62226c51a04909a63a4f4a5a1c4dafc3eadaa2a3aa346adc1ee321bc835f9194b90b0f27bc654e40423e8927c8444569565128cbdc44afd36bd))))
(br 105
(br 82
(br 144
(u 5 7 0x13b7bd7c2af2b4edeebf14b2535b9ba76ff14d056be8393d514db1f)
(u 7 10 0x910a72e6729d30453e168708f306a20fe9d1829394a3e47c6389315248a0ed33785afc9683da5c870719c9fd3a2fd1f54ac48c86d9485a4da63ca6ba1b485252c1a8a8a47d072ee1f8dec52528357e7227f112724e4a988cee5af7))
(u 6 10 0x121192f72c48c8ff949023fd1a2422eae447e42ad648b2a1412e7b3a89742d14499361fe7b4bc95629d0bf25d3a3dd5a07ba2a5c92a741fd2e8558af45494e126852a562c5))
(br 84
(br 82
(br 95
(u 6 10 0x25c404ee08d3295f35c942d877373facc258b611a6d2e50135a8c24858df476554c94b64a80a6c58a160fe8d0ce428391965ab142efa83)
(u 7 9 0x3fc859637d24c5456223d461f48f2e4838ca34588f7063d14e2b18c8c730c20ccab196a5c7b925ac8338e2b1a2861bdc7f99e25b7d4ed253fac6725654d1336509b372be32936134ef2529b0120e42c9))
(u 6 10 0xb929d2325c1d52590a8ac918e58824cca3aac52e106990ea1750a28296d664ab15f87b9631914558c8c7fa46bf4687513190c942a8ea569334564a74588b1106995f86d33c33c6db2cb467d1592c5))
(br 96
(u 7 10 0x33d4b4f49692daf936970bd4291f33d4a14b4f14acf4184dcb99e836abaa8ca5eea51469bb151b1904466e9b0b74691d4ca8d8a2344686b85a4c4091a26a029b00e6334d4a51a2676d2fa49d5e3a53d3785a0d4abf)
(br 99
(u 7 10 0x14e58cb40f32d58b14216bf02f963119ca350a216bf0f78ca16c948a94236be2528d918b1186a508558a0c619512768558851e9b3907158d454a8d8c8a3216b30fe24d1ab108d42d26a55f82354b1942d929d)
(u 7 10 0x3244d94d8c8a6c650a46522a5272444c996b1452abe27294abe9b314245339c858d64a590c2d7e1214e54b0b0a329e72c56485892b3ad9464d54536caa514728f932f9594a5172d282137c2a969b3912ba389bd1eb220f6722c4293275a093114f2b0712151b37a6d16329d))))))

set_option maxHeartbeats 0 in
private theorem b185 : ClosedState 218 (0x400a000100000000000000000000000000, 0x2000000000000000000001645fff440000000000000000000000000) :=
(br 90
(br 136
(u 7 11 0x1334ec96a670b46427d060d29f3d8892344f96c9d9a5462953613b96c2c306769fb4c99c66ba611211a4859e6b2295722d68dd1632850c99a8aca8b1b8ca5c4ccaa5286794b3346cd22533f4ceba1a52914a8910b41936b19085891a7d11a6927663a965aa9)
(br 94
(u 5 7 0x325212b264a82304a69824f8cd2c0ae89ac8589c53729e328508b26d12648afa673729e3297)
(u 7 10 0x234b10a8d3632a512bae8b6a175d2ab51949375064248458d050b3b0d6568a5ae8b12c292a9451b24c2294c94b8466b2a5428cf2c458682c923294a94d32d129409511febfd0430cd51a0693da056225e9bc653510a4ed4d106be574a936d644eea24ee0f29528b308b54a8c4ad4659a5d931f)))
(br 105
(br 82
(br 150
(u 6 9 0x184971f2b0a4a24cbd256279573096e729d2960bdacb16724ba4431cd249aa417d2e4f836ae2492b69d8ed862669dc457e46499c458e85)
(u 7 11 0x612c2446f69712e912421ee72184b64ec9727261498388f7395ea74889110ff3952c9e5444ece49788c91a93948a788d74c24acbd444a8c7c554963dced2ec1090cbd63136459363e4849c93fae9343f88835a745c98f5d1b526a908fa5739aa8f91f33946860d442c622aaa6b3926695d163285))
(br 94
(u 6 7 0x1254844bd14429360f6854bac44852ead0411553a5158230c974887ccb499ce41da4a2f8f938d150a9f)
(u 7 10 0x30496a3ec3093a28773a8ff4b51f172939288c9f3454e449cb50ab123e2e526c909bc458225b2910a54c4586588a94b425ceb2164ab45694e5488d3e460953114f8888a30ba9f9ca1444aa562152a329d92c5)))
(br 100
(u 7 11 0x6148a94296424e49731522a32962651a4acbd47e322f58a14b0b908bf276932329a98b1f14ebd9c87c8ad2acd425d324d51908b1589f0b9ca9452d932f8619d916c596a744c555484ea1d53a4c50733d8a465312db29061a64ee1a4778fa2249c848893b3b89dac5273909228c939d89345cb54aa9)
(br 95
(br 82
(br 84
(u 5 7 0x10a3bacc4b4d61ae3695a8c4292d26a6c55e2225aaba16fa83)
(u 7 9 0x91052e5a7b599192352685232488446731927255c7b8887f26eb32d42a8c8c919908991074b11292984972b2859692d4c424d1a859366113b4b44297d06235274b9ca741ecca2e48fbe51a12946a4e961f294a36aa10a5f13542d5d1f2baa2c4632c1))
(u 7 10 0x27c4451a13988a1532a313e58851b3c41b0532a92f40974b4c9460cab116651a645b968615963e1521529fa0a34358858ac6ba0a6446952b14289f11a3facc9b5e85b26a859fc9d93595a168d26d269d))
(br 140
(br 75
(u 6 8 0x2c4a93046792b598b19688dcdca72e63e9d04ecb51f6191116595c7d724451f60a949b9335385993737266a72e53abd)
(br 65
(u 6 11 0x2c51119f2d13e52c2ce9757498b10b342be65a9d05b3049e0566429caceae96a74c1428b34b51124d52a5)
(u 7 11 0x42a23391222b4a8a950b2d10ab78859c96d29c4890b3796a8c47ce23e4311f261131a0875a69f2794285997c8b1729347c3daf6724d59316d9aa2c4dd66f996a745989f28d6d3888dc7c3098b112f44294a939b8935cb045294e11e59a966ea9)))
(u 5 7 0x59ab452aa4528b129452aa6da2a47ca36be10a2da94b32f66a9d))))))

set_option maxHeartbeats 0 in
private theorem b186 : ClosedState 218 (0x4002000100000000000000000000000000, 0x200000000000000000000164dfff440000000000000000000000000) :=
(br 105
(br 144
(br 82
(u 7 9 0x1110da9329c978932cabd4e92d0da54a4c5ac45633325a2d4a7888ae9844e8da9727e4b65ea949ca49c8bbafe6617b3917a13ea949d2cab89f3b97c2c3f9164ecc225241eb2619c84cc9a8922d5207b35a4c3da7425a6d3dac52f1f)
(u 7 9 0x475451632512e12f113c95275165949251d5620ff9d9dc4d89a5144bc94ef1f24a3aa4d929d2164b8a6a76960974e9d6aa0659cc7e8a244648975ca764abd15d58a5a2c413672c98f90b23ea707b4d912b18884653f4b06b44ce57ab5))
(br 150
(br 82
(br 172
(u 6 9 0x4f0da610c615b1918cc24ba4435a3e1852642c4f00d702c59c984b69d0c547c9da6f0b2d8d205a36b1526a914e8f85882ca0d7e3b0bf9ba5e8f0da83b1e1685)
(u 7 9 0x13345d3f49483217371193e66617f372db178582a69e9394d2c21717bf93fad8ad30442c45399b94f2c4a79ad4f3d26a045cd4a2c1b2864dc5359c812ec14e963332d29cc2df252c56f4a85d8c5393756e1656f2f3b0a94e53a4e562349613042a58b3949db6532f))
(br 88
(u 6 9 0x6d0db651f26487d32a748d8d608d3dd74afada6b9f86b8386b57646b51524c6329c84c53ebd7c893247511133d47c2ec2eb285)
(u 6 11 0xac8b55f9a461956f90c15a444ce4a9a0a225b462a46522adf28d036aa58a15a2ecbc55a1c1dd5656a8d3a23434cbc870b634a8d6ac90275566b978628494493a495229f2d57ebd)))
(br 143
(u 6 9 0x8c97d2de734d18b4125e5467a2734dbacec4ed41978471ed7e2334d58d142146494b5d0b13dd453a25ca55497514ac59c84e67e7b16ea89529ca2436a956b59)
(u 7 10 0x27c8d10b8ca9454941a894d5068ab1101ae8a92d6a24fcee23485a9454539a690bacac50b3b0855f8f209799a768a0a5226a36f52d6a60880d3d3f0c59e9e462cbc6289725ea54eafc176b240ac672bd0bf998c123c5193958a7c29a9f8595962afe6e2d533137549379e8a3adb14515595ac067f11))))
(br 99
(br 144
(u 7 11 0x252a514abf3ec52ad40934ca96522ac8524cb50b15195649a966627429562214934eccd01af858a74b50ca5aa96a2a914e0a5b2ccc5296a46cb2ced0b4758c64b78bf99864a74b52ae2b37f24a77968c99da965e1929d049a7447aa59210a7b24d7ea50a588ad68f0b)
(u 7 10 0x141264138bab123299a6a464b5aca943144eac4a55f8a52c63216b51349410c5a0a6453a16a5232a094742eb2b142cec0bf8598aa50c598ac6b249446ad4be93246b16824bd0b1394c94ac59acb44b453b04a952851e32b14050b5a981098ac50b3909f4188955aa58b11))
(br 98
(u 6 9 0x17e830a55fa6c13e831e67a89888adc5ba7d7e7312f4192d445f65aa2c969418f8186d36f2a446ce622a3)
(u 7 12 0x16d282889815b57a8508d6782653347d1b414753a3ed195ed14468975e92f2328d25c4cafd3b3522227c88b3d0213a9f146cf4688ca726b08b539e57ab510633df65a827a7446b3d461358fa744bcd6a727a90b3d2e17e9917ea926aa6c64fea5))))

set_option maxHeartbeats 0 in
private theorem b187 : ClosedState 218 (0x2000100000000000000000000000000, 0x2000000000000000000005445fff440000000000000000000000000) :=
(br 128
(br 90
(br 129
(br 142
(u 6 12 0x8d16746adc12e8f2dd064d879518f6b12964a65aa511a26d6e33c3ccfd62233452eb2d528fc23546222cf2933f2c3235888cd14bacb54a514ada169dca51b5b96cbd)
(br 150
(u 7 10 0xde29739306522533d5ba342fe7244632bd0aa5b47d5169611b451f5ee24b7d1373998f6590b2423eca23e222748d226da4ec67adcfa24ac9092928f74f6771109b4499eb7a2ac4b8858a3cc7b293731c449528f8889ca7458a163d9948885b9ca3e52a5)
(u 6 10 0x14556562165368bab106d8c96246e16a59e83a83dd74bac92b2a54e9412836d2822e6533d16d94a83390cf9496264d745f53d8889194a83454688dda55d242c94e57b25)))
(br 123
(u 6 9 0x1922b28932490c657b350bea744a55958d763e4f44f9635d8893746d7b25091ac494a9425ec2c92d8b118ec94289d2831b5e88d8aeced1e7d16249d934515217d1e63a96232d)
(u 6 10 0x2232d0ae96e225ec7458992428c9129a4a9496a142a5270fe3b118db1c928bd8e8888bd83c942c6225ec764e2f64227aa5a340d6499ca3224512bd07d9e92590b24839219191f4451d9fac65ad3)))
(br 94
(br 105
(u 6 9 0x2e636bf0b99285cc95354e8b4c9523390f79ab0413e60563371631b4288da7c4aaad220915f9ee9f2da8eac53b2d23a0825ca742b34d8ca464a14d8ca440ca9932572224994fa766b21)
(u 6 8 0x4d492a6b2325c9aafc2fcc99ac843e5351199adb4aa4884ca5c53b254b2d1558d8979a85292f48495aac6e5ac1))
(br 98
(br 129
(u 6 8 0x2a409e48afd4a9d052afc2957f455488ca8cbf575831d13258832aa4c752869ac4a2ada1954abfba879132a911a64a8c54ac46098ea5a594d0d354c444eb25ef2d)
(br 123
(u 6 8 0x11b09d5f9a71f444608a93e8c14682fe721f6bb1f4ecd44c8851a51a5384ed46855886d13264b3d520c723d7e64aa49aa754b2d)
(u 7 10 0x2461575352cb42942dea68d94a2214996bec39952bf8eb049fa3e3063a3e4275473514b60c764e264a910ab1054b24995181269a8558dd42a5325889aa64c92c50a0a98ea64b1498912a4c134d2e5ad3)))
(u 6 8 0x23488d552d1295265a12e931532d90b1c11b230cb19077a8a8a3326596afd5217263c641ad064998e55c4f4eafd8303))))
(br 123
(u 7 10 0xb792e9d142c72720a3c2e6e910bf4662634e0f454e844a3c4466e852321232508d34e4b4583892a44a585a765abd18e69889cd4698a32957f2524a83a27454e8a2881a74c752c644c8c72754a2b45766ea2a349d4fcd582c5)
(br 129
(u 6 9 0x42c52cf412546a953b1d3142fe5208e9fd3b3d05fcde5b0b5e89ea72232bf29e8a9d62b4c5645fa96329689514e6152d23f194ea9428d7e2755d8cb163ac1)
(u 6 8 0x2329d1334e94592af49e917217390bd83a2f454e88ea7aa560b144e8838b69d9489526e41c2fe8f174eac424b6f4e95652cb14bcbf9bc2d7b2d))))

set_option maxHeartbeats 0 in
private theorem b188 : ClosedState 218 (0x4012000001000000000000000000000000, 0x2000000000000000000000045fff540000000000000000000000000) :=
(br 123
(br 140
(u 7 9 0x16b9ec7c32ec653e1737137a7cac8f853d8e5e95c5495857d3e5f4b1966057352c2f4934fdae6e4dcb95041976bb7a969929ea795d144d8c76592b32c9ad2e3a2a631c2d2b1069ba7852a5c0e6be85149859975d52e8b33)
(br 105
(u 6 10 0x3793f5f4fc428df4f99c7424d2a24ccb52ca48489b998a59493b8acbca0a6604fd5d2665a54bd8488525ecb24d4f2b)
(u 7 9 0x29f2f25e4ee1729052b0caea643f936a7a8c7ca286724d325154f2b109978b6a7665aa49ca2b358f96d2830b115569154a93b3595b2426f2b504fa22652e17292764fd394dc7c9ba9e516832b4c857cae12bf)))
(br 138
(br 153
(br 140
(u 5 7 0x14b0aacf6771f216659559dcbc4bd060e241ac69221d724bcbccf54f4f)
(u 7 10 0x58c9a93b1466b32c5195f57a6d1b230594e885cf441d3c378fe9b528c09a4a54255a33c6f28c3799e8b2ea53e96515099e9fd2ac9256af97f4f9234ae7e2129dcf427eb69b9789ea5e6f1627f1234da6aafa169fa7b4ca5abe678b1147674f67e4f4b3a7a9509b24cfe57ac69efb))
(br 151
(u 6 10 0xa0a1242696972126790b4984997e6496e8a29c9348abc4ecadcb67e27741426ae22d17a5a8c4652e5f8a51529d64909274c50ce2fc9a9346b1c315965e841af462a958e4b546d3)
(br 159
(u 6 7 0x16353e5b172da5fa8296c7c34d868487127294a54b97dcac698b7a089b5154f8b88d26a1febe97126bf8487f12e51d1c0fe735787f51a4df723)
(u 7 10 0x2be7f126bf17e2127dcaeaea312b84abc898a5abcbf91b1c948d3958488ff4b05b0f87f39d5ca5a8ad307da5b1e474f25a3ee462454528aa3a5852e9f2d48d8e25b4f48ca2cada71731a4ac53a8eaf1f))))
(br 132
(br 98
(u 5 8 0xa5a4c28a824bc95378ca0569cd26af46bec498555753ed32461295251a734995ebf)
(u 7 9 0x1626506999562851299aab44cc67a673f44e8a10b5725f2d9aa7428b231372d57852e2e2bf7995b4c18d5569a9e7a0c29e98c329364d0af25ebe13427e566369ac457eca25e7e9d998a7038cb5a6b117e19c7f13f5769a4e5295))
(u 7 10 0xb103ea1562bd0ee1353f4290548885414d24d4fa9d0406969ed9499a03553e89c8e69d29cb14884bccc85cac61c5e8a950957d98613c59184fa1f46510a595381fcc293061a4924650a7979c6522973745c7da2f2f8594f07dae90a4bcf42142c72a61ae96353cd64bcbe66a5))))

set_option maxHeartbeats 0 in
private theorem b189 : ClosedState 218 (0x12000005000000000000000000000000, 0x2000000000000000000004045fff540000000000000000000000000) :=
(br 138
(br 99
(u 6 9 0x1193ea4c49a344e856a7b052fe261bc85a9c8b8c94f26691cfc4295e50c9df69f09ed3d331175d8c851a3482a2df6a5)
(br 78
(u 6 8 0x89c64fb14645a3e28e06b711a1175728e0a4f481d7632a508b49899dbc4f51a8cd167622c5b4cc45a8e062fc45d863e9f)
(br 92
(u 5 7 0x26d754216ca382c74529f628da67d13e1169f08b4fabcb61169fa2a668d)
(u 7 12 0x2143eac46987d5f9f65d0999f50958857d746b4fa342fcd395849c9cd309b4a97e3cabdf61267d31a8d8ca045f820a91d5e1299a3456865df56d46994679574cd1a81958ad14545a34469067d8c99f0fa28c39902af46d143994b40ccdf729))))
(br 132
(br 158
(u 7 11 0xcb58b4c31d964bcabc9e0a4a57f1309f3289f3992715e81a3426e6d3997233d3aa182839a7da62073726e732757f2b111113a4893ab89fcae22739b81cd2650d94a2b2e5212765227574e837a229f2658efb)
(u 7 8 0x2ab231ee4dd42698732757f2b056cdd42444af5fc4c9384f932c794929252ad2765615e65cd53907349edb2989c1452c9b5f9a626f5b26e93ca5337d9330ab2914935d1434cd65560ab911a50929b0a76571d))
(br 129
(br 142
(u 5 8 0x13b4f22ea320e8cb1d334e4a7a67690995f8bf80a3e4ce335d)
(br 130
(u 5 7 0x29e17361ae851d765253c55ca345d767b1f2d2294b9ae8aeae53231c26f5d529b54f19)
(u 7 12 0x142a31a6053d754b4f0a5aed6632f714a4cafc47c3ea2e8d9192b6989945d7e274c729eb926e31d4a53d335cda4206b25c8c714f36cdc2ca754b5116b938b90abcdd024dd3a5c98ea5a796b0fa792a63230b32e6ea5acd76333d)))
(u 7 10 0x539bc278beb11420c7a79bd26a51194063a42c7dc667a0a39498e9382a7c8f87d14e9f26653a945ca8a998c83ec64998d32854e9f1199994ea50bf3e91a2153a999a82853e52a9cae8b94691f4ea660a2fc0739ba6ed621c9d17e4dcdeba9929e44d05aea9c8c91913ed380cce3af7))))

set_option maxHeartbeats 0 in
private theorem b190 : ClosedState 218 (0x412000001000000000000000000000000, 0x2000000000000000000004045fff544000000000000000000000000) :=
(br 128
(br 138
(u 6 11 0x27cb32422baf893a44ae14cbf8e91fb089325e4f64f3ba2a740c2958e8b74e94f3ed1ab912f1165153d7dc9d3a4bc4593d7dc9d4ac7)
(u 6 9 0x12d25a9d232bd053ca6461729527e9d9082fcfc9ea9e6f18e29d3a9f93b4c1466b32c94a6ed6194b92f4358f69dae89b32c949724eced4e03fa757b2713b93c7d86f7))
(br 140
(br 138
(u 7 11 0x2046514219ccab695b2904d50893a5e715e88b3ed1a14ea0a44af95ea556b1c14aa744c28a4d2954e89856be3ec48a9d132b814f45269c440d4a6541a740575f15caf568b711622c575f0ea570a532a7a834e89f0cf24eba08293a7a2c0829393bed1ab9)
(br 129
(u 6 8 0x14ec712224ccf458b94ca343698e3dcb10daa7328646bb3d5ca946191d29e6d53ab457572246d6c095d1c4a889f2c71fae9954a55c56d4448a3a93d76529d)
(u 6 9 0x13d4a42f61625f0b63c844f93a5e88314acb28442d3ab94c90b2a22f68b3749c65c7d86196652f4ad12bacc840df6b4d94195c9c0e6655ed154ef7)))
(br 92
(br 158
(u 6 9 0xa58a393aba23ac34ae8af710b1328d8f88daec0c169586ae8d8e8276d29128e4e32c2be175789c244265e13f57938afac309958b72363f15)
(br 170
(u 5 7 0x3de528a895b4d2b1d1154d4e2ad1432574531e2a22a5b679ee8d)
(u 7 9 0x1290d44563a951153885b31c7dc8616ad0c7499033a8cf24e2a8d0499c55a0c25b28d3f44d2a2850329a3dd03aec7cca9d02de57158e88ad644debb295288ac9c4acfb8a9c418eea8ac2d5a1ee75212819ef2909aa8b09959297dc551b6d)))
(br 86
(u 7 10 0x11d848f790cdc8ab1c8492123b1f81a2b2911f30dee0c394db51d0a734a3b1f8188ea7415f2789a57298495718650e132b3ec84884d7e9a0ff438ea745fd4b2be26c78ad84a88b4937a8c7e0647457cd28ed84a081fd4f277db1e2a26f2726e948476ae7f4ecac09793d5cc646857e4f573fc4e133d)
(br 80
(u 6 10 0x6511b2931c44e123dce60db092941ce128d9490b11585a94859267ba358e23f03159246be8e8566be69476c244d8f150a79396149c5864e6d2c31d9595789c253b3d)
(u 6 9 0x94a8b2727230c266d72ba2bdca09698fc0c8eac24acbcbee8b1523a4a64e11da290b949cc578b2b0a04b588ed86524767e9d958bd32c253a1bc89d674bdb0d5e2709))))))

set_option maxHeartbeats 0 in
private theorem b191 : ClosedState 218 (0x12000001000000000000000000000000, 0x2000000000000000000004445fff544000000000000000000000000) :=
(br 138
(br 78
(br 140
(br 153
(u 5 7 0xb123ea30ad1f547810b5cf4d64d10653973290d62075d4b4ca11faec8cfa0c3012e67aa5)
(u 7 10 0x49d1f2baa0cbc2958f4f24e7b8a33ded62fca29749a2f6264b4bd40d4a6045f9345fa94939ef130ad7c1f6025397249cf7b58bf1ee97e056b2698b0c75cdd6524ee26570f71fccf2fe8e8f93b1175d5065e3dc7f2832f47ccf11663d5f7da7e4e2535724f4509a94b1e9e83))
(br 128
(u 6 9 0x13b40c4d9166393ba2b24b5a7e2554531d925fd2c40efa63ac32314ba794fc58a723ec324f4f13db8ccedf2d17e2c686898b12fe9e49d335156112d69b1e7afb)
(u 6 13 0x1f74128457d1d95893285f611d4995f69a472b47c50beec2b922e27e95285612e45c856be48e3a998a089596dbd618f9238991327e0a6f21fcd326cb2a2a542fd2a2f6c263a85f73d)))
(br 86
(u 7 10 0x585268d1160e2a54bc6446526bf095a6755466de14693b0beca4909aa96d91a2607315d4361555f615e3df1a910afa3a8c38922399022055f570b91acce332917e1f4a791844d27459fca78c93d13eb129c51d4f8c913aa8a744ccb9e9fdf6c7)
(br 94
(u 6 8 0x4acfb1f6469933d14e48d1329cfb1913d8994f14253efab09dca1a4e69cf6022847d91610b4510aa5539c41febe57a9e13c83979f632c7)
(br 92
(u 6 9 0x852052f192fc8cb4c69895b4c7a135431d12b698d31e96d1a73d328bf508acd248316b3ed4e49d74135022493330cf6327d041a288b999ee034cf6667d9ac952fd268d)
(u 6 10 0x2bb554692f96c648ea7a1f42bcfb458ca040ff3d7d83fcf47d97e50c745f94730c6ba789ec9ede53efb2d808a109eb693432871194ba2fc9b2d09350a3496a7a2275dc39492bc9e524afb69f632c7)))))
(br 142
(br 86
(u 6 8 0x295f6a72c42865627a50e53557dc2447e464ad7e2e565214a513a9ecd6330308d9197e30c81cce32f7)
(u 7 10 0x215551a6b2aaa9527a3de33452021a61fd433d4aa745083ea1602c71423ee021214b62e24e0f2904ec9e33336982fe02c71193591f4994eb903ed4499d742c8615cdd6329d8193328469ae45fc04274c329ed64d537ae95127b755169e13b0313b0199c65eea5))
(u 6 10 0x13d2132b16319103aaa8a4293d40c45e7a85a02d34a94527a56666464a5556430311958a02d332cdc213791667e508a580869a96329d1550f2a2aaa850b2c8616a58c8b2aaa1746b528a5b6c8602c7)))

set_option maxHeartbeats 0 in
private theorem b192 : ClosedState 218 (0x1012000004000000000000000000000000, 0x2000000000000000000000045fff541000000000000000000000000) :=
(br 99
(br 80
(br 85
(u 6 8 0x24c4991130a349283cc94cebd24a494ce38a7483855414c0d764b1d093369115187345436ce4ce4ccf48a8551e4e6ad)
(u 6 9 0x89c144dd055edac9a8bf05d47cf64a26e9f222bd4592f0f236afd270b12f92a0a2b48aaf6464f5310bd4f48256c966ecb11620d6213da3984939553220a09eba61246889542e9b53efb))
(br 88
(u 7 9 0x444930511953f231260e6939ba46bf262126798684cad2510bf499e64ad31230cb114f932fb0bf24a7d918929f41ee4a6d2627949c14a38ab1ee460d5054e5260ab8897c5f8af918fb889ecc22ac9ea9c5794e0e2af1ba4cda8d)
(u 7 11 0x9d13a8917e7daa44e91a2fc2f4d656bed1219688bed529f13a43838cbd264e44e4c3412729e8ad9acc49aa1a71123475f698a271144aac1f65551d05378cb91881c9486d44e2414499967114748d7a659868219649aacd3123c29270509385afe6211b312a49e9562299)))
(br 105
(br 134
(u 6 9 0x224abaa4428850ba9290aa99894430d12548449537d2366258539a0984266ab448cb4c551117b2aaf41549c46581e65f7dac899cbc22d2c5490b374988babd9209e52cfe6b29ea4975abcc646b1)
(br 88
(u 7 9 0x14f91a5f250f2aacac4ae7a49d1d07fb4a8b2539cdc09251a142364a18e7a6d57ae4126af0ded627c95a0e8babeaa17b2f09392abcf2ab15e2349e9768e2364616b63cbb1d234b68a7c96ba9e9b52729)
(br 80
(u 7 11 0x17b2b0ab1b48546cd411e5d4f95623cab2146d46842d1e6d5a41e51f335ec943c8bf26ef72d9463fc742e8630ba8f30847974f24448d0a35c9750a0619749347957254c464a4a103b4a3cbb61444db3d)
(u 7 11 0x3c89942cf4475724760e4551d0999a8de215933d9593545423e4f3da09841332b8ea8220aae9f492a34126794c81e8875554c76c271030cd481c951a49c2e4daa2a67255e823ec294c9e7b310a9928f72fc30db51a5e8990a2516aaa98e830a3455a2442a6428d1e57ae67b11))))
(br 87
(br 100
(u 7 11 0xa9071499368d1062573d1331eabb25b08b9a8f2b49446cc68a8f04190aa19e8fa5eaac2233d3681b5621b5433d42ae44957a368b0d04c20c27727a6d50a743c95230845926a92ae8d3887948c772a4469b5630d)
(br 85
(u 6 9 0x4ac99bec50c8c24757958a0a4e7e1c4a12c438d0453730e209f14c8d6210b7da466d50d7424d35a5838a225b1614ea8e824d499c36473107111258926ae4fc93256f75187128449ac4db05)
(u 7 9 0x10d0f6b908a1b4369ece221b474c4b6b11964d8b94f962a114b5051248d4b0e27329691ca4a5c3562bf2664367e27458c34869723fb984fa842361ab1ae8712855afb0b1073589b6522ae5b28d720a63b9c42636130841a7ce2890da5ba853b05)))
(br 123
(br 81
(u 6 8 0x12b91aac27d5664827e46aba4a148289b1332b5f92b64c0c2b7375f83f26e9f2fd571113a5c88f256bf55888c942e9929acae6ea1)
(u 7 11 0x4caf481cc48685b5ea6261091cc6067124a1b840cdf2527a17a5d1be4b614c4da0debd19e37b0cbf0deab2d81ecdebd324fea113564a4645455cd6ae0bd92cdcc923a3261aab9985e93f37136bf324fea9))
(u 4 7 0x13713ac9038d6c959594f28b3f92851c966ebf)))))

set_option maxHeartbeats 0 in
private theorem b193 : ClosedState 218 (0x40012000004000000000000000000000000, 0x2000000000000000000001045fff541000000000000000000000000) :=
(br 99
(br 125
(u 7 10 0x1428b0af938bfa7851a24812bcbf9faaca5843cce9e1430528cc7a87139388d0ca28aa4a0aa288a24889332ea842ba663f8d6819fa7c80a225845fc45020ba8b105459b542a509f2a8bf22e93a7da628cbf14d18887214aa9f9f842c71469842951a6d081a6a155eb1)
(br 140
(u 7 11 0x929572320250850c954a0af30c9563470af558a0ab2c7a7c47d7ca3abec7abe96414a32c6772726631f4b9387b0b62c4f73b2accb91d3c2870220485a86d2a885cda4a6d4485e050a2826f106a71f55221d0b216b1302ab0ba92a94c21033b2f420702ab2953b2f)
(br 146
(u 6 9 0x811022041855eb1469494eccb2ad43230b1284a61ee43a843890e298eeb1a78104c2b10296e261ae861a3a867ad30a5468da2346d27502223411455209336a9542bf)
(u 6 10 0xa92fc1125cd53412c65ed30b92a6820c28d58c8c2a4a78ca4ccef23558298cb611ee27d634f698a5d852f14f53c8e0a247175fc0448d4e27e2175797aae8313))))
(br 105
(br 162
(u 7 12 0x233734ec192a745e567d845cacfb2e43caa6c243525a09c4469525352564c047d8a992c44428859d8b0cad018185fbee221e55e8121a9589b2364a1464d9fd860ba469e43ca1427adacaaba1e457a5e8d929b54e49c1e4e655c9442c871c6ab2b09e41c64fab1)
(br 81
(u 6 11 0x4bd2b25e93a66172b1958fb20317b9abc57d3f16d476576f5587d2c26d5ca5245e1b49192508579ee44dbd724ce522a291a673f4be1b3b09ec952b5589e9b57311)
(br 153
(u 6 9 0xb94754f2b2979625652f0feb1659191029509355902b157e0449ede4f5599f8af0fe579b42e6de86a144091e559e69f4906992a021125890f6f5ca522832f86cec4fe7a2e56311)
(br 63
(u 5 5 0x50cac5262f0d13a45e1b7b14f9194721a4ed3e5769)
(br 54
(u 7 10 0x2164fe2f2513f92c8c546de5bd3fb69174feb22df815c5515869f2b21a8b9195850da78b12864b2f047abf2591a5648c7dcae8e06b92c8c5868e9d961a4cae9e53c4ee4a5bcf753e568f0ee95abc94a7e4e2568690d53d3c2e56250c965f69)
(u 5 6 0x479e49d257472462defb20a8b95d3c53cde2ad1e3ed5e4a53f27))))))
(br 123
(br 81
(u 5 8 0x50d7c83173052825395f61b24294a192986bf0589f64a53c8c5491648e4a47d86ab)
(br 78
(u 6 10 0x79acc05712064f63f6123e47ec27f125808b95091f23f613f847d568b2768fb0c40943252dda4559162c23fc151948d4e47d860ab8f96e835720227657892984715e8dc5796e8345)
(u 7 11 0x21a9ca2c29ea0dbd162064a61156504c35708b1e6ba2ae9e2855940480d3ca725e918ab5fc96d26d2d2869fc464c92ac6e2fcab3247f123a08b92064a5b3088110222d56372820fab19296cf232445d7429d928cd3c2c6332536d14869561198692555dec298de539876936864c34fea9)))
(u 6 7 0x2c5071905d2f49da2b24405864a49fd164abf23e2e69e253693f89fc95175184ec64c99992524abf2561634f92b24998b1a7c668aaf))))

set_option maxHeartbeats 0 in
private theorem b194 : ClosedState 218 (0x12000004000000000000000000000000, 0x2000000000000000000041045fff541000000000000000000000000) :=
(br 123
(br 84
(br 174
(br 134
(u 5 7 0x655043b95e8fafc3ca4ad3282c90579972fa59414c66719)
(u 7 10 0x91a75370daab141558ab91c1d0b15a5fc4c2658e2034f56667190d32023daa85eafc11f3331e16d33c869c1c63c2d4218f4b10117aa1c0acb338cc9431ca35594211952aacbf2862626f7d1573548c639462ae6f1a76b2333523f239989c9ab3e031d))
(u 7 11 0x2626d2b4998c35f8aaa15a629f3110f338cc7411d446671914699d05562657e08599c7453cada70d0da34c88b269a585014e814b7d3c8ab50a74bd9286520e899e491a6ea18e82fb33379e4ab8da6550461a6ea0afc5a63a92a56d323e4cd4195b261b39))
(br 78
(br 156
(u 7 10 0x64d8486a2461a662fd333120a4cc82b0e62436822f4348ee2fd7b6117f314c9c48f91f92a1a14abd82c0440d7e2151f40d4e20a649ed5e4c4af2671f55a041a66a82834af4408deab92882ab291af489aae3aa1)
(u 6 9 0x1312825e840d055eab11d4ed0a1c57a2347981b4c40d322bd02bf0a5cae1ac90af3090307a6198814e92e04f6af408af24a9ac0e0319))
(u 6 8 0x48cc914229e9ecdc89a032355b1c445415583eaae4664a8c1429f23a995390d58837c1d0b44440c3556d3)))
(br 129
(br 84
(u 6 8 0xa3186bf0952fd3a2fd7b2517e20f5b69c745f94b34c53d328b986bf8ed4430d7e2c4a5b4c95a324ee02bf8e85e9024eb244052a58b4c5865656d0b6995b5eafe4b45)
(u 6 10 0x91b1c4052a51457b1d62d3051d86464960a48d0509949afd8e2c29baae22f53bd9fc2657ec76987f4cc53a8c4f6325f83da651982b1c2067a82b4ea2464bf19224abf8cabc4f4f23252a5fb4e8a9d))
(u 7 10 0x2172547431e2e85cf44667a28c81146998e87118e51a660a14725474858c78bcf416eae5188163c1672217312768e9c42555e8112a51c068a9d2168887da7ca8d64808b088701ae919a8d2d2f8e8b128c998af63933978c7589475d1622c498963815e91942e7688d164aa9)))

set_option maxHeartbeats 0 in
private theorem b195 : ClosedState 218 (0x12000008400000000000000000000000, 0x2000000000000000000000045fff545000000000000000000000000) :=
(br 138
(br 140
(br 151
(u 6 12 0x53c4ed641ee852451220d2644d3a1069314a9d9284e9ae666f133449235888524a89a45267d12d544da4e8b942a9c50835ae4a8a250a1ac5d4e841a3c49912359bd228b)
(br 163
(u 7 9 0x404b4a84a8ac429d7254521448af23d628508f69836a668f6586f4988506f479267141aa4173412894b3ee025894206f5ca3d130dea538a74a08fa6186f4592d11e9d7d8af08b579347b992388354ee164a91)
(u 6 10 0x14348c06b9d9bc4ecdf6f47842a0c56696516777f1599ddbd3e55c416777f2776f578546426b0fe53c14b1afc9c2970593a662ba2a95ab1416474f)))
(br 146
(u 7 10 0x274294c21045393c699ad0a1a64f1a66b1a6bf4eae4429550ea42da4a210a7d969090dab91f51ab125e1dec22c69e56835a3cab07d478e2835faa493a9e1f67a2c47f5693f156a90713dd0d0b5fa449f893a7f131064ecbcba25c5ca746d58885cb52309d9ea9ed37b8972ac85a4d7ea1)
(br 128
(u 6 9 0x2fc8932415544d6458d3ce34325a4be2648c3599655cbe9ea91179193f9993f8e8bac8e9ed320a5f5613b8b144d1211e491742760a64a167b27)
(br 134
(u 5 7 0xaca9eb142c51d63330612457e11b5f11b5134d63231925055f54838d0449ac5a64cc64d06172f)
(u 7 9 0x2c4bf2674f2b42c50a549234cd73551625f8b150d2453830ac54249c6594e3111b4f44cf41fe826491a217550fe8582a9764f3d5092113fa893fa1c8c8487160e832f112b0a7b275c92f49d995bc0e351429535552449cda54d855b13)))))
(br 123
(br 146
(u 7 10 0x509bc55c8c96a131108b5087b5fd0c4e93352e5a90c6429676848934651a0e630a2c9350911558ab20631f3b2734730a4d7f0b16257542284da2b35d515093c9394287b2acc313e55c1450d1c6b488a12e448891485728f4eb4c13e47b4e1611ed3358284de9323d961f449d74c31ad56a9)
(u 6 9 0xab80aa450a02d346450a924467a152b6c44698ab54c76022a432d14a78b1aa8afcce8a8526e97855d3e66a58ccb44ce5a13354b4e3a4cc52cb499d16330d1a690a4626f450cb9bc863305))
(br 144
(br 146
(br 133
(u 6 9 0x1654cc1ed7d326a657cc90d693a5c5cc7afeb78a5326bf273029694352f1e2f38f529932f10556a325f94b2b4a293b192fc9b47)
(u 6 9 0x52ccb17e8c9348bcdc1e6324ee4e44489a4f4758cf42a6128c92734c1e485acc656241c2ec653b331076983e8bb5d8c8d313e9c9c53a2c62beb31942897a4c3e9313292652df43eb2465d1d5301))
(u 7 10 0xa74cc09991d54a5548fb42c0445e3246445e32a79e85fe336514ea5232215635599883cf4a3cc4aaa8a1124e9c54b1985955152a512e559f68ea628580cb429e3246497a8f31858fb15d32a744deba7da160305))
(br 132
(u 7 11 0xfb1fc82a343ca5f330ab2b2fb9281a723929ec92bee8e1a74503eebf11468c89f4368228eb893ca85a7254167ab128a0b949cbc44e7a98c9e0a5253d088d7e7a5fcdc9ba0a196fa64cbc1f4a19e85d0ea589cd5a1fc175627b272935fd1e4b0b)
(br 129
(u 7 10 0x91a329d24685885aa29d8cc142c44dd7f0b4f68a17f0b0d35890b5fc06732501e48250cf54e28b1929e83c9423e9e579458cd1c3f86e214c62151e49c5664b193ccf56227b2745c4de962ff379ec64938bfabf3d2fe6f258585d50a4f64ab12fe032d)
(u 7 10 0x2329eac50116242c3eac68a9cc944e5224ec14358508d72f4144e49748952bf8582464abf12748d2305808418831bdac50cfc2a8ea0fa9f32aa48691205d24c8b253ea4427d06126833889ea6f3f18c26483554489f27a933ea15632d))))))

set_option maxHeartbeats 0 in
private theorem b196 : ClosedState 218 (0x12000200400000000000000000000000, 0x2000000000000000000000045fff54d000000000000000000000000) :=
(br 138
(br 92
(u 7 11 0xa911e9d29e97a144b91e12547a74975f897588bf116f72c6d26d24a153411ee5fd44e21ef258889d0be57a156345222978c0c052a27e5f2bd633317d928972bec21428b22292a5cda24b41284a3892d865f195493d1c48cd356111e81c953b21)
(br 134
(u 5 7 0x124e224c13cd72358d141272b48d627f13d4fc64cbe828083ea4c4bc8d6333)
(br 85
(u 6 8 0xcb292952e661a842c34fa4c645ac6d4864e8b81f6ce4fc9d1799c041f5620d76f0c3509b6d2564acd86424bc618d74f07d58d8497dbe661627d2ba359c68b25)
(u 6 9 0x2c53d4640f27d58c944f8da17e6d0932a9213a9e54224c89548a907d9c63289a2a3c2ba3a494da49423c4d9b64f01b4925406664968a3ed19113010d252c96c29d))))
(br 78
(br 146
(br 144
(u 5 9 0x4dc0849c9d1e324b79fc0426e0f33126528a523eb2f714a49e0626c2c9b895284529c53747)
(u 7 9 0x16949c589ef3310b1423f922f7b48afbde67392661c6161724a94b38c2e061c42e93229ac46047a39a06917bd14b7885d4cfe20269296d2037b59479fac68a28a98ac4a19990103aa3d7ea105d9f90747a5423ca5859ee999c5232d))
(u 7 10 0x4ccf74045294222f3f23d2a255331214492b0b9888f07147d14194e2a58c823d3fbaa56032d0a28fb90c2e62264196430b1455cbde3225458ae67a484ab922576432780c144ce561172ba282a4e38916280dd442d868bce65b0d))
(br 88
(br 134
(u 6 9 0x14518692ce4514ca0ff590ff310a66187f3ed150a0fa4a8751bdac3e98c888732ecfd232d0939588b97418c7942a4e7a27cb5a4c428d64bc8e6709)
(br 92
(u 5 6 0x9913f46a332504cc15232110a15e990c6858281bdac235055798e4b09)
(br 85
(u 5 7 0x2bcad9ee496672308cd1555968af10a3a95f09cf69f92c44426562f83e9c55e93)
(u 7 10 0x10942c4acf442a0a2452b314644f9864b8488f27d2567a25b17a391151c9385c94809ee22275214959689fcb569045ae838914db21045214fa4ad164a2a480c850909f4288bd948cd16d65167e202a922285aacb496a124b43cc266613e852a68a12e6d0faa91267990c94cb37))))
(br 128
(u 7 11 0xf792a444cd561f5314493210518d3f4fc34829059faac2e90a156f79287f1ad2a82a3d232d1259684cea31d26609236d54ea4cc6d2450b2d12d48823d735d99c95eea911daaa0a2864a414558a111f195c9199bc95221263ad54aacb42fc22a3cd6195263ac955321)
(br 123
(br 146
(u 6 8 0x4de5a1c68a90a44a295221b2d1230913f559732130de45081c61b2d488ab0dab94de43651215c8b6a426d1e54251450a8a8f2d2a7aac55ae5233d)
(u 6 8 0x2869223e7aab1218eae4a490b4267a242b9828b92863b2b0a0c860a2a4a294a9113788a165b1912d42a124641bd564cd3e52cad2228288ccc52a45530d))
(br 146
(u 6 8 0x84a426117e425212685cafcc36511184a422acb948cf44843943537b28489428f9e9fc4265e4b57e244a990828e8fa997321b2848cb488c24489425cc867a75)
(u 6 10 0x5c91327145448898c848a4d73212628c8391d48949c488723a87132d13454793d4bcbf9b89512a7520a32a25572d20a979520eb6922e4f977529fd230d)))))))

set_option maxHeartbeats 0 in
private theorem b197 : ClosedState 218 (0x12000000400000000000000000000000, 0x2000000000000000000000045fff74d000000000000000000000000) :=
(br 123
(br 84
(br 146
(u 7 10 0x4dd231374d83e95b3707f32c365a1949d2433722ab98ca5c0d3210d291d853a485235c83f8cb26cdb691961fc734d8352ba6545ccc4ad162ba6527537219ba844892e24438a1a9b9fc39a3d36bf27e2348fb4838da52206bbed0488cfe4242d5f48ca6ab2a7cb4a7c6666ab)
(u 7 9 0xad214a526e9f92399880aac99ae6a2222afcde43551371d5421575529632214459535591d9bd544e8a7ccd56a580cb44b4fe4b41fe5b553a84446e48aad0a4653907f2d52c344846d8c826ac3014e91917d48c05562fc55c8c53e5ea0c657223e959fc4b6a257cafa0a461b15))
(br 78
(br 146
(u 7 10 0x8d0a5828935f9c4254b89c42da288cd163a2f29584ac45f848526bf38858d151ab90909431cedea29c57e0c2939c5561bc9346a44a3926126730914996c8b3889346849cdcfe48c84a4c6797e4251e5d30230337269192073712f6f479bd36a1)
(br 140
(u 6 9 0x2ba4d071b2cb42e6be57844ebf411734f45893d7d862bc6d53c5490899588994892120b6113782d04e345)
(u 7 11 0xe2456176108ac2461136a0a443f937214497222a82ce4859365d50cf404daec860a23ab6a6c8fd0c8fa3b279688b26c26edeb0d0c26ede414abb0c9e2b0119216248d7d3616fa0a5a506732b456170d)))
(br 85
(u 6 8 0x1227d20a892124d91a2aa3c1f4558c85cd461646936850449e65a4cd25908414c25b1b62a4957315492c152271)
(u 7 10 0x4ad3d0bf58c94908f22250b190c9369153c88ba9844cf45fc940f6913e9232fce319a2a3c648c98488cc548c933516172d3c8494649cc150a1ec8b0bf4151b5120a9b192828b8c965b0b0e2a4c65230d12e24f3b02dc164e246332b1924ad7e1cc7182c2d2645442a5c4692737c14828718ab2516b9))))
(br 129
(br 84
(u 7 10 0x8ca4b15061c95424dd1523e9bc952e4b423f3796a5cc935898a332d4544ec94f3211014489791832a5c8a8af23e8a838cac41cc892d84b16d2e2032d454399534e9014551f254d92d09dc86024de172511ea29255cc5506bf)
(u 7 10 0xa3a248292b3112e4a91538c94226425550a29cf319096c643ac9616465621b4416428a9e6c222444cc45fc944488338c668a8f17e2c882c942fd3319388a527b152629ec1512216bf09198a4b054aa745f847a7509193219284196319324bf8a88a919a2a444ae8e8fc860ab9))
(br 130
(u 6 8 0x95a17474bc227514696e173131215ccae175709ba38b96793d8acfc486c22253a225562172113d07a457327)
(u 7 10 0x14d174449721761b4500e67a892b65a2c61a8513386849d633d4cc516630b96a5444d721565ccac23572fba492b09b9fa4efb9e858971505235f13f91d461b1528e1752d152fb67a2a174794b4fb9391115a4b89555cb426ebf231925b91a54bee660ad85cc451e172111a4a9473eac69725))))

set_option maxHeartbeats 0 in
private theorem b198 : ClosedState 218 (0x12000000000000000000000000000000, 0x2000000000000000000000045fff545400000000000000000000000) :=
(br 138
(br 99
(br 86
(u 6 11 0x4f4aac4c4ed13a38a7978815464e2e69f1914e3f8a14ec94aaa7a49d2f898c33ec5450a8b8c827a142aa764b8b0854594e212a909e850aa9d92850c96260af8ca7b271659dc95f76f1630d)
(br 78
(u 7 10 0x14d2764254214d50a36273d10b489630d2ea0434d174853f8a7a5a9ea154d6984d19553010ca21b3b5c8a08d69a4f447a27412274d2e852c051310b5753d30ae50b1913b40cca2d2a0a433b061a0a43655c83ab4c8d4243fa445f85da79554325)
(u 6 9 0x718c8aeadb191628c8af5fc951a1c4aa89b0114f2fce3259682ea845e4ba890f64451a22445a84ba611428c83fc46026d08d135724153950912859e857984a90af308dab12461aa5)))
(br 105
(u 6 9 0x2568088bc0454ac61a9506d5588d13d95a326d5c83fa4caf86a945281a543250aa49d3334c06de4649d92581c068a4b444abe1a4350315e0da8f9dd348c8a380a149088b1de7681c95729d)
(u 7 10 0x1425ca744096f5c88186ab450a328089da29011032513b450a323f8b56ae55f0314a1b50d56886a5461a945ca1aad518a0c35520a12e51a3fcf4489624bd39a0c341174d468a554c043b9862a54e2ac42ae4ad45c653af7)))
(br 134
(u 7 11 0xa74cc1fd2b0b2164052aa912a254ba9ca4a9d07557848ac458ccd2a045928a93aabd3b092160715292b2d14a4ace5220ab2c5a6958480932b465264ac99c655f450af959358fce42830b34e562b6332d4e84c4eaad262266619c65a0fab19ca9432e560fab19c96d16598a03112632b96a5552f7)
(br 130
(br 99
(u 6 9 0x27b392bb212021230b92cb424b0b2164242c6d84ab48c907929011ef190ba92c2caa5442b6632127a80c9c3ee431921684a07253f87d0f790ae42467d96c05a69d)
(u 7 10 0x11f1de4a9d042e4a775097213acf2f6aba430b56c245590956836a4e952421fe12ad51931485191314064e8c954808c30bf4a96156c26628c9fd3af717210190d349ca133d09fcad62478911b5572d4a82568b3148c80c84a2a431910b4064220e9596c953ad3))
(u 6 8 0x752745c8814e8750a799cdc1e6429d54c0c42e5a09d93a32b11533c8b15950a4ec2e4229cb126e8187396c2e12c7))))

set_option maxHeartbeats 0 in
private theorem b199 : ClosedState 218 (0x402000018000000000000000000000000, 0x2000000000000000000000055fff540000000000000000000000000) :=
(br 133
(br 151
(u 7 10 0x850bd4ac8dc3582a72029591b86a92b527a48427587075091b0c17bca45249a5392b2186890a2b6d8cd741312968f631664b565838b0a0e39add2e432508ac65254c68e4c68a2f4ada8981139bdaaf2b13a4ad767b09)
(br 87
(u 6 9 0x29cde1bedf2b15795a77070959eeee2fc6f5992b2131960884cac84c662a4950998d1cb493d8a98f13969a426f838a9e3c95d7e6327)
(br 95
(u 5 7 0x15d4250710346eba40e4a4e613370a5489254252e42566214969bc429dd564945ec252747)
(br 175
(u 6 9 0x3a8d34ea5c3a8a54ea2c9d942a713a14ec152a4c486562132b2132124325a3852bdd039b892c850125690cc64e7f109263212df15a3a6e29495c5490c1c54c629c8bd39cc64e8f)
(u 6 8 0x59ce47d92537c9d370a1529261272b4b96747121a394b49e6249ca4d1e2a26f7726e9392b49e0e6f04b4f777529498ad1ede8f)))))
(br 140
(br 138
(u 6 10 0x2454e9e8fb4f4508e35d36a9429d65348489c4f60e2a797af410aa1aa861d34853049a1734d214c13290109242ae5a6142a7404fe9d14e5f84aeee692ca7b10ac3ac8692560daa79d9ecb14bedead)
(br 123
(u 6 8 0x10958e5e12faedee46ab0b55764607d5a96d295835d97d2c207795a98611eb513d3fa76ba5744e54a60ddc9ba734da7c6c5e56a13145d1539a78bd276122d494962a514e5ca76bb2b)
(u 6 9 0x294fab5212ad24a495a63fa742fc526727d8da1207d5a9831b0bda9c254f3d0162af5aa9c9d8d8b51fe698fe9d81ca4ae95d2bab52bac18d85a9f448d0a60af43fa764301)))
(br 105
(u 7 11 0x4449883d9f44bab64a0fb3946c4a9253ecb5099eac41dd034a94e498304da83a548190d90ae449d5e81ab53b29246958ad9892f2ca5889397cae1af708508241a0ec19889d5c89e959aaa932b2b296cc55b151325a8ab14b2994fad9ee460b57fcf49484196d3e362d4bd246a7a764f01)
(br 147
(u 6 9 0x90cac9fc95310b184cf4968fa53884a55264c483a627f4eca4256a1121acadeadaa8256567f9e8bed94c32572d2129398c5429f23ae93d9f92f30c7dcfc1ecc1a78609fe7b5d8a81febb4b3ee4301)
(u 6 10 0x3ec9422d3aa107b918652fca9cf637011217d8b19292398ab42373d404f7a984795aa7618c324d154044a95aa99862d55d53d0997bdce215af74550103dd1d3d539ee80d4c95b0cff35)))))

set_option maxHeartbeats 0 in
private theorem b200 : ClosedState 218 (0x602000010000000000000000000000000, 0x2000000000000000000000055fff548000000000000000000000000) :=
(br 90
(br 140
(u 7 11 0xb9137ae9c44554d4091514b4d459660e241abc388da40a8c2b652b31164e922a71ddbc6297215cb93890d2f44a1ee679c4775914522b8d5691509a895eaba5aca5a6d0c909115dd662528f9ec3dd94b19188fdaca5a684b9ecb3091a4a2d9e7d)
(br 134
(u 6 9 0xc52a658d1c29f3596bdc6291ba3895a4b4f85ce45355f8f9a628eb15b8acabb4785c8428ade24426e7ed3cb8a3a7f2b2249fa6eda1ec2267ec39aa1729)
(u 6 11 0x12925217c8b399022055b492924eaba484adb6ae4206e212d38c26c22c32d88b145c8aed858a3055a2c2b91025cd26431f0f653ca7a4e2faa4cacad9fd959e2b63e4861613f959375d27484ab65325)))
(br 96
(br 134
(u 5 8 0x14a9d2174f26242d4a99058cb52a2553ac31314a95a4e5575a54a255462552209b4ad7642a7)
(u 7 10 0x30d1f0c384909b0a3ead0831b53a1865554e9d44899096b0d094e9b52a0acaf11f23e85d3d4e6190b2db29849b55b3102c4cb5d3695d2650915d90a9d7a1b461a944debe578b136c255a5fcaba42cb4dc5192215c7b19f0b36a9d3b19))
(br 87
(br 78
(u 6 9 0x7f24a9121292c8432d324649aa4331848a30f6914864a77212485961467b11fa6a635342d4e2c48fd4c90a630b92a044661223249e6309658418eccb21a8ca12a79ed4e6d)
(br 94
(u 6 9 0x8cc6c5c8b946caf651312426915d164dd4c466ba21b2d45491a78b9173314661247e4a7b24a8488aa0422d9e918c92590853a13470fe514da48d3e630b)
(u 6 9 0x29ebb19494cb1b242195230d06d0daa78a86d848bd9f48d9b49cc3522c5042e630d3c853cdaa78aa420d3531211b6eea99ec9594798c2e12ad)))
(br 105
(u 7 12 0x4dac4a711f5381f5fe3fa4412b96a5d86539b5629516ebd086b0cb9458975e8c336a9498a42116c38a92529f2b4c612ad23e86a4a2530d496721870d496424848a93529116a58c861cfc6192192c7c21d8653d3e629d)
(u 7 10 0x9930c4358693a544555d36a1a262ff1230d96b141b54e61858cae12ad23253e624c453e630b14226a524854b192a82172b50d5494a429ac3410b36ab61249d87310be50a524dca752c64fe2330914246523391460db4f53cc58a9d)))))

set_option maxHeartbeats 0 in
private theorem b201 : ClosedState 218 (0x402000010000000000000000000000000, 0x2000000000000000000000255fff548000000000000000000000000) :=
(br 105
(br 94
(br 138
(u 5 8 0x242b92d2a2d3c988da1ec53e630ba29453fe42fb262516570927a8ca02b5)
(u 7 10 0x7b4bca7a24576429d2722465a06da9cc612c51094b88b0f690a32b542556f7236264b5123259c8934b6622a7318482bcfe13527650fa56d4449a748990c2c60844c9d6a2149d0952a8fab59689913afb216a9c943ead64301))
(br 134
(u 7 11 0x2744ece453b0447d3faea96b510157a3e4ac6c5795a4953a27452a445295ac145853e5692cc501202b5097988691de729120214ea524652c14acb497a7ed2ada16b3f80822e5f5d7b9071f62ce4f4ad2a0be9345cbe1651452cec610c14a895c3895ae87713a9592a5e3f21)
(br 144
(u 7 12 0x27e7d25a368faa52322d5855c8aec7e0227f0147e4a9d098c25ee858fb8aa3ead0cbaaa922beb95265609f9dd867d96b49839090934e8ad8abee6227424e8faf96197c2e4a1b4274ef3b24c3febb2d80815b1525f0ec313ad28ab079b4a7e9d93c942e932608ab266922ac9d9289d5cd763e95)
(u 6 7 0x14546d1528a13b1f969458acc41f67a1228f29eab9688ad7d073153b3916227b654993d65898a3e5b09))))
(br 123
(br 134
(u 7 12 0x30d2ac112eb5060ad6a753c3eb02a5ad6a6619fc608975a9c48895e32f2b4e84593948a8c9d9696ac50af489310ea459fd2117ab38cb45ce53a30cb38bea7608908c35d242a2a5ca2d2d6b1924248898c652d117390add1452ceebb214e8c30a23385f49a9d8212eaec856b0b)
(br 94
(u 7 9 0x47c5ca1290cac484da2250a22b4f4252319243011012ab192a93d11250c65013f909157509233962a740c71959865c66122a6959b40f719a9919959fc466bb2153b049e8a89fc97cd4978893dc9e02242a8a24599567d28a24f53a89c632b5)
(br 89
(u 6 8 0x2648dabc36836a2e4e1b4539873d60a54a7865a06124254646465cacc360ab42da7d5c8b9a48409fe7a20f5d0ab44cb43fcf6022da9e9b49e897ae9f494ab632b5)
(u 7 9 0x4d48ac2c4569f3106d5388b18aa74e947392163f98a32d6a32d8249d47092a646d8630c5ad0cfe534aaa74a698c65931959fe4e4ad318590129b191438f89dcab0c4e8ad11e9d8c8ad12d2a8fe9d95c245c8b995a020a52a8fe9d8cd751721))))
(br 96
(br 141
(u 7 10 0x11913b0108fc2e020da56d542dcdb3d95a548089acf52a216b54255ab3090a86aa12a33c7f50c267a54c1fd4ec29441fd4e5444a29c776f09ed4cae1452e882a73dd66324b53f48602bd0e69c945c4a6a514576772113ba7ce616516330d)
(u 7 10 0x4a43ed5a5553a1293fdf6ad262576aa9d45c845685aab65222dfeb31019392f27b0b12a569cc4aa768a4fdfebd15a16285ab56627e27a9d93a8415e9b24d02ad5e8aba8c4c6524c62b3f1374a66226f2b9ec9d2b09))
(u 7 10 0x111115938c59fcb6569524e88a5ab319e33e324aaf45688c9f4b90ae1fccf8d885c9c8545502ad598cf19e33e4a7d0938599e1e4459b54ead0918a81ee4e632dd9e2af2b48616b913a07b92a743dae42164f0f4f68f48b157aaf))))

set_option maxHeartbeats 0 in
private theorem b202 : ClosedState 218 (0x40002000010000000000000000000000000, 0x2000000000000000000000455fff540000000000000000000000000) :=
(br 99
(br 78
(u 7 9 0x155aec6cfb13552d2c20e367d91625f71505353dc9c1ad261437312b2d5594d4948f3048541aa48bab2a69272632d40e8240d862bc57cfd6229ac0934a79fe57d548f0b157cfcf6d313f0d28fa082ba0c93589862547da24f67f)
(br 94
(u 6 9 0x53442cd44a8ba4c4e242d1c578a741853d3556156fb29c8bb29a48d895938a516a95b288cc6d23bb9ec539ee4fe262a57e2d52b412324c434d6427a94e22ad532f)
(u 6 9 0x7115d424da2c582d317ea90b142945888af9e8af8684ac265ab50c354829368a7d24618ba3698c618ba2c469369fe7a53c45cfca6d2430c9b35968309c4c10fb3ba9e5faa61aa5)))
(br 134
(br 96
(br 70
(u 7 11 0x29a9528a3ed3b2bf2f0955fcce9a0a90ee459054a650492a8e2959ade496889c7d2d48d4b9a88994b3515f5f9788ba545783b529dc4ba2e67710d25a8a9528e24489ad14a54ad2451df64d696515574cebf31)
(u 7 10 0x39b0298a24b50ba2da5d3b97a05b9a516549969a4be6a9d1160ca8baf8a48c3bcd3422ccb65548691c4459966aa50c39d9162c4c3263895b88b11681adc3133d99a069baf884a62b1276c36992f30e6a95))
(u 7 10 0x4941525b8d53a4be4a2d4e2af0e24fd4f9289b2431f1413089b45cfca68989b6eb4f5489fe245069f255ac0c548ba22444e24e2315350ee4257ea7aa69af7096cccb78a3b3cedfe52d338b85892499d345893b3dc969e624a7c94b9a9f4d8f89d1e4929845189d57bec256ca21e828b2d67ed3))
(br 94
(u 7 11 0x32c90a6c3dc95c49ec1ef4d84a343deb2536134112e7b88b45d3f84cbc989ee8486916aa534c42a2e2d67f09b7aac3dd5e254b2c85a6b908b27e9760897cfd217b890aca691ee8d69bfcac9a63128d16b65608f78184a97e8d17f414be2e12ad30fec109b84ad67f1b)
(br 78
(u 7 11 0x2ce4cd176f12f60d144b66655d337fa362e2a6b068b3f13fa29ee47da61317fa8ad33dd521426589b4663ec34bd172111f32d821fcaf116cb2431f69c5cbe9474ec619952591a22d474d1894691f61cd48497341b7931565412637d4b4469474d8d93533b5d2832514a504f29fd368b03)
(u 7 9 0x1634d3686d46b4c22e362e5a61626d17229a6d8da355f031032e95d534daa929a5c8a7152c37b90319590a2eff60a9405a854468a215720ba4092b172221fc9b268bab39e87fc24a59683fd1b9fa6ab304452b4560a13172365cc0d1ab5)))))

set_option maxHeartbeats 0 in
private theorem b203 : ClosedState 218 (0x2000010000000000000000000000000, 0x2000000000000000000040455fff540000000000000000000000000) :=
(br 134
(br 132
(br 90
(u 6 9 0x52d4f1a73d09797a6cabb0234e965484aa6d2ebd13625e7acb25ac084fa593526d2eaf23691865b0923a794f4fd3703)
(u 7 11 0x1740ea9754c940f4ca3a9132acd426ca9328a6db4a68ea32d7e8a022a6d2e3dabe4a4fc106e33115f234941532f57d34c19aa744bce6548699cca9ab81ecff2d8b73bb0491b4e5a274a6aca9ab057a2fc91d3c52e6b3f81a547b9252961ee9f2369896894a34936106d46952710f667c955ec5))
(br 129
(br 90
(u 6 8 0x1335951448e8e485598f890af4cb6115e51945328af0f6a729d3c6985ea2d6e254b1486162967bcb66a8928a588b351492da6b247e429b)
(u 7 9 0xa562abcc71a6528db210c734e967b90b2c21e69b1f07969c968a26cb734e429d18a4a8bf53dee29e772fe9632a952944a85fd354b334964225cc50bf598bf4b8bf67a54ab8721874d444caa5a2aa49a82dcee4d9f453eca9acc52a1546d2672114fa5cb54ac1))
(br 123
(u 7 10 0xc12d45acb49d94b25e665741877328a894aa5e3ed325a47c185132d5a94560cd447c249332d4e96ac513a4a8a52d6d25b49fc7cbdc6eba32ac313b4ad7457ec25fcce4233c22d4a29d3c46cab3aa76bf09232c36aacea2951625ccf266a59d9de5aa9)
(br 105
(u 6 9 0x2bc4baa4919459fad4aea8ac12668da461fea958860a2491d3e9625448cc13ead67b2d075182aca9b4509b4bc953a27625e66ff09b4bc7c7dcfd2a2faa5b056b21)
(u 6 9 0x1232473f14b92cbc1ae961d525559f75f02955e5ed2c52a8a98cb68f0b0976243a4b6aa2bcbf14596cbe162543981f516a52229554deca2965a58b5116a596c2d831b)))))
(br 98
(br 150
(u 6 9 0x34c6794af71a60daab7bcfc5f855916a9116a9a7e9d7b81b434ccd56f769af45aa362a4af3997e136a71ed460955a8499b4cf549cc3c97e0daaf51a76962234515e51c6c48e6a2a479a6a75ef03)
(u 6 11 0x51a8a1fcaf8483e97acf2955212a8d12a9d5ac0c518368a55e809a9faacdb1faeaa5ee544a2aa41466daead6062628b10a3e8bf3dd1a4ec0c33c6d3e93aa91a62acb957af61335))
(br 94
(br 150
(br 99
(u 6 10 0x9929452d449e9d5250ba209c4a11212787f232a72e8a9215ee1525aa5cd67d075608a5428a55aa241c66a938ab2d5a64bcbf23e1695)
(br 90
(u 6 9 0x7bada55047956890e32f29e7b7ba94656a61532169845a3c45aadee819f49788f7b84bd4e263fc4fd2eab28e0ff3f54d2e8f3e8106cb3d41c9fa6d2b09)
(u 6 9 0x4d4bf1f45f8bf54c0c255fe4ea060fb550fa1f6aa85136554fa9529636c1085274ab2567a2649accc4ac245493b2590b4c26685558ab10b1b578d312a7f2353a0da3514238db555121559f552f7)))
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
private theorem b204 : ClosedState 218 (0x202000000000000000000000000000000, 0x2000000000000000000000055fff550000000000000000000000000) :=
(br 95
(br 77
(u 6 8 0x9f2f6132316315083b0e5226aa95e85d589b428c67096379fd52a50a5265062650a3c839a7c9a9b51ac1)
(br 133
(u 5 6 0x13e6d3046991ec30af3694a24582930da6794a2751d26f0d4b58283)
(br 141
(u 6 9 0xad85ad6cb69f11f2995b8b891ac61208d60a7c60ac56a294c14ca0c444c25a89d4dd32a30534f91e1522dd6c548ed46c3)
(u 7 10 0x1bc41a7c8496b3f4dd171521a67f28d3220d6a1a72508141ad451b0cb73b1171ef2d998a2d549acb67e25b1145e6e29e8f22f2926b37918a514627cc352a4434cc749ac451858c951e20d3ea925213b334666a1c49fa469d8ea66960995496a8324c5a9864ca8e766b))))
(br 90
(br 88
(u 6 9 0x5f51a19e7d2b26daec9448eb226e530d11b0e4b7a391b918b752e520cf1b68b7588cb469a4627ccf8596153c40c1ce258421b3f4f92347d3d1926cb71d)
(u 6 10 0x4649511a21a4d4ca8c48e1a3de5b112b21d48d26e4ea65461029f038a6e4d9692d8693a997bcd413323256b213279132a3a58cf0713a91a4fd029f0e24ea65ef1d))
(br 105
(u 7 10 0x2521828d4747741e9626483936bdaca544f93223c9b2324da7d7af70b1a9a33a6c27a9e3e29c3d90936a6cfe0a31541c9294d8a89352e5a6d091c9509298fa7b5782d8a31513f429227b21a96b048a8a129b199291129693969b53eb1)
(br 80
(u 6 9 0x84d3d072226393f8dc54519ef3518e4ed3f8dc748e860c7463cd5ee454c75885b2754d51c64232f79acdc22252b2d8e264b15187918eb123a9aa8e964748ea12a398735146638bd54c45ef2d)
(u 7 10 0xa312d4550958abc434ee256ce2bc51a7e967bb04535621e4a6a16b1a581ae96a32c5825349ba8c489329d305ee2942a53e4c88eaa4a6a754af70a527ccf2d8a59b93aa3212548c18e892d362a14af72774b96ac50719)))))

set_option maxHeartbeats 0 in
private theorem b205 : ClosedState 218 (0x2000008000000000000000000000000, 0x2000000000000000000000255fff550000000000000000000000000) :=
(br 138
(br 88
(u 7 10 0xa94151112224cdb5907da48b51f67e8b85fa547d96a9f16a8f2128ba4f1e5b03d8ea1a3685f494fa8721a2a57a292a15f65a71232549112e41b542538b850d3ca7994aec654e1a65597d253e8918a199d3c9cc5c4b469a49729ccfdf74d)
(br 94
(u 6 8 0x10520cd320a2bd0613e529ed7e9102fc5243a095117f259692f087418caa44594e16c4bd16337b89f2134111945cbcba5cd4f117074a97ea1)
(u 6 9 0xfb284aba928ea04368a91531d2ec442c8c134834a7573052220da69829098e8a4a228154aac5269e14627d1d45995f64755607b48964a95f8979b41e8db2d47542a5)))
(br 132
(br 94
(u 5 6 0x4b45f9ec2fe4b3124a2329d9a93f4d65b070e63091d133359392d2bb359c95323)
(u 7 10 0x41d52ab02fd42c1349571d21a1545fd1e5a4c454c8c2bb7d2c67591cb68217f2d51d319a82acf72341cc120e9195450c6e3a9906997e50a326dae931305238688da643ab063a152ff24ca49529383bdcd4f1f6bfaec8e5ab1))
(br 141
(br 150
(u 6 8 0x52c8891152ce452aa4989112c454a658208ba7ce4a952d4c2a5fe24f4f0fa53d32772fe461dc4cafd4b4918213331132c17f8a3e3cff17a588990eab160894ac4993dd3e475d)
(u 7 10 0x6d14a04b36ac4a5b2abc59672bd23248d6a575821226d1234d274528a548af673050bda88aec8d6a54827ca63bd3c4f8834cafd831d0b15791113f8895f733284c9392a6c2b9cfd2f3b84e5626d16a446727b13ec11397d956a5a78a5304122532d672b12a4305064e4853da657f0d))
(br 123
(u 7 10 0x25f1948c2ae46196a5ce44ce0e91d76333543441e7241d119f9338688cc8c4fc1ebb250a5548495359fc1d6a27c9960c745e94a0bf4f942bd295221f4a72d5621626d2955215d8394aab20e919ed332d)
(u 7 10 0x4c50720e51cd41b6ba5e8cb07b9caf53b0520e2329f60c745e8b53ed6210a7b4c89917a2167b4cafc499fe91892cfe22b1ba860a7c752f491926b104ec750b3d83485298c75821475d2bb3583a6696304948b19ca44858c141e4e2ba7b91a660b2d)))))

set_option maxHeartbeats 0 in
private theorem b206 : ClosedState 218 (0x2000000000000000000000000000000, 0x2000000000000000000000255fff558000000000000000000000000) :=
(br 105
(br 94
(u 7 11 0x24f0521a1ef071ee7b4e9071ee416367b48ce41f499588bf2653a41c4593f6b18c5f95e4fa3c1ee724ccfd232d1255882dcd60e12242dac4d5228f91c244d52d1a8f74d49fa9623d7e23def2d36aa4172f72fc54ac5693683fcda42ac4fe41cb906d54afc24d521f45342ac66715)
(br 134
(u 6 10 0x1150ee2226d54aac1295a9ee7e29e624264610a690d24256a8d608889b5529f0c18f95d283450b53d983398d93907348ca460aa65a3fc45dfec11365f94b2a55da7c8e121e49c9734d0773cd662ab1)
(br 139
(u 6 8 0x4453146cae94620e8d84cd460858b064e1fe9f14b9ac1e131d0518a92ed362247511408a4d2d1a2b35d0fa4693336d3450c756315)
(u 7 10 0x9ca12852d4146ab2d4f69903dc7e7e426624e52791a444a49d5388b5183f1335d4156ac10da29ab18a8558eb1120e9922a608bac44dab1968b541c4cb063a2044c91123f534fd561332d1454ca746b071331fea34cb041a567186f7888f7409b66aa9))))
(br 123
(br 134
(u 7 9 0x14f26c28cf7411321b5532d0af489394e89960c145893a30c2153e3ba654613e3ba658217d3291d544f3370a59bcb4132a367d0552bf16219642a64f60995fa14a96783dafc9b13742a7d82109a0ac62ab5)
(br 94
(u 6 10 0x4d4968a12fc84aae7e4e49cc248c88d284bf9ca12912666a9d06d4d8cf45867a6a9fa6d7e24a8f5a4219353693552ccd56a9)
(u 7 10 0x2d425aab4e8855aa645f9465781ad332d2349d5aa44468e61ec46a6dfe4eb048895d27455d364a1feb12948a88b11968cf136bf2d452aae3a45523186a1051cecd62f66319f3f27d36bf22a368992059eb51460a69f666438392d09496a8d4a1a44be6661a948136aae6aa9)))
(br 132
(br 87
(u 6 8 0x2a496a1a2563a752ba9891d12a4fcd62e26a3ed4b94b061a8d11b9191d8b923077c7914a39259196cb98ab236fba79c61ab112a11ebf54823cf6bf4893949485a1562bd)
(u 6 9 0x284968cf8e91d2666aa911d50997171624d491c748d88d5f937494b50a65c348e85fc762e04c87346cb54729196a292fa4c761a1fc2656a8b0ea285321269f46a8e6ac1))
(u 7 9 0x3fc22d1ab90b551834c15169d4fcd43ed465c93b171f63ed629ac348e94d29b110fb3b95e575431d8b8fb1f63ed4b4d1f65449fd76471d1395a851d9d137d8991dc9f2a57f110bca665a14f52cb45454da7c44b397b2d69f3b9cc161b1b))))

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
(br 93
b8
b9)
(br 107
b10
(br 99
b11
b12))))
(br 107
(br 87
b13
(br 129
b14
(br 150
b15
(br 94
b16
b17))))
(br 95
(br 87
b18
(br 129
b19
(br 94
b20
(br 73
(br 99
b21
b22)
(br 66
b23
(br 59
b24
b25))))))
(br 131
(br 105
b26
(br 93
(br 125
b27
b28)
b29))
(br 125
(br 99
b30
b31)
(br 104
(br 99
b32
b33)
(br 128
b34
(br 98
b35
b36)))))))))
(br 124
(br 99
(br 107
b37
(br 122
b38
(br 137
b39
b40)))
(br 123
(br 107
b41
(br 95
b42
(br 101
b43
b44)))
(br 107
b45
(br 103
(br 102
b46
b47)
(br 95
(br 102
b48
(br 93
b49
b50))
(br 87
b51
(br 83
b52
b53)))))))
(br 128
(br 126
(br 95
(br 100
b54
(br 76
b55
b56))
(br 99
b57
(br 103
b58
b59)))
(br 138
(br 105
b60
(br 140
b61
(br 99
b62
(br 93
b63
b64))))
(br 144
(br 105
b65
(br 140
b66
(br 99
b67
b68)))
(br 129
(br 90
b69
b70)
(br 123
(br 156
b71
b72)
(br 141
(br 99
b73
b74)
b75))))))
(br 126
(br 104
(br 103
b76
(br 107
b77
(br 99
b78
(br 93
b79
b80))))
(br 140
(br 139
b81
(br 99
b82
(br 107
b83
b84)))
(br 144
b85
(br 148
b86
b87))))
(br 134
(br 144
(br 84
b88
(br 105
b89
(br 140
b90
b91)))
(br 96
(br 156
(br 135
b92
b93)
(br 148
b94
(br 140
b95
b96)))
(br 104
b97
(br 140
b98
(br 100
(br 156
b99
b100)
b101)))))
(br 122
(br 144
b102
(br 129
b103
b104))
(br 104
b105
(br 144
b106
b107))))))))
(br 102
(br 128
(br 100
(br 69
b108
(br 125
b109
b110))
(br 130
b111
(br 124
b112
(br 94
(br 90
b113
(br 105
b114
b115))
(br 88
b116
(br 82
b117
(br 136
b118
b119)))))))
(br 132
(br 88
(br 90
b120
(br 130
b121
(br 122
b122
b123)))
(br 103
b124
(br 123
b125
(br 133
b126
(br 98
b127
(br 138
b128
b129))))))
(br 124
(br 125
b130
(br 104
b131
(br 160
b132
b133)))
(br 126
(br 100
b134
b135)
(br 130
(br 104
b136
b137)
(br 122
b138
b139))))))
(br 126
(br 96
(br 78
(br 129
b140
(br 75
b141
b142))
(br 98
b143
(br 138
b144
(br 128
b145
(br 148
b146
(br 103
b147
(br 123
b148
(br 133
b149
b150))))))))
(br 100
(br 124
b151
(br 103
b152
(br 138
(br 160
b153
b154)
(br 89
b155
(br 159
b156
(br 82
b157
b158))))))
(br 104
(br 103
b159
(br 124
b160
(br 94
b161
b162)))
(br 98
(br 124
b163
b164)
b165))))
(br 122
(br 96
(br 141
(br 88
b166
b167)
(br 129
b168
(br 138
b169
b170)))
(br 105
(br 98
b171
b172)
(br 99
(br 100
b173
b174)
(br 129
(br 90
b175
b176)
b177))))
(br 104
(br 132
(br 94
b178
(br 90
b179
b180))
(br 130
(br 96
b181
(br 90
b182
b183))
(br 134
(br 129
b184
(br 123
b185
b186))
b187)))
(br 124
(br 96
(br 134
b188
(br 98
b189
(br 130
b190
b191)))
(br 98
(br 132
b192
(br 138
b193
b194))
(br 94
(br 99
b195
(br 105
b196
b197))
b198)))
(br 100
(br 130
(br 99
b199
(br 129
b200
b201))
(br 138
b202
b203))
(br 129
b204
(br 99
b205
b206)))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.W315FirstRed.target121_of_closed OMA.W315FirstRed.complete121
