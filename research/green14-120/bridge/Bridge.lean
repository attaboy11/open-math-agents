import Target
import Std.Sat.CNF

namespace OMA.Endpoint120

open Std.Sat

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

/-- Append a blue endpoint. Avoiding the claimed endpoint witness then rules out
both kinds of monochromatic progression on the augmented 218-position board.
The endpoint argument is adapted from the merged W315 endpoint slice. -/
theorem withExtendedBoard
    (impossible : ∀ (p : Nat), 120 ≤ p → p ≤ 122 → ∀ c : Nat → Bool,
      ¬Goal 218 c → c p = true → (∀ x, 108 ≤ x → x < p → c x = false) →
      c 217 = false → False) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1.H4 := by
  intro r p hpmin hpmax h108 hp hmid h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      have hne217 : a + 2 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hbd' : a + 2 * d < 217 := by omega
      apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hbd'
      intro t
      have ht : t.val ≤ 2 := by omega
      have hct := hap ⟨t.val, by omega⟩ ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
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
  apply impossible p hpmin hpmax c hn
  · simpa [c, show p < 217 by omega, Fin.ofNat, Nat.mod_eq_of_lt (show p < 217 by omega)] using hp
  · intro x hlo hhi
    have hx : x < 217 := by omega
    by_cases he : x = 108
    · subst x
      exact h108
    · simpa [c, hx] using hmid ⟨x, hx⟩ (show 108 < x by omega) hhi
  · simp [c]

end OMA.Endpoint120
