import OMAReductions.R_oeis_a358692_R1_H3_R1
import PrimeData

namespace GilbreathRows
open OMA.S_oeis_a358692 GilbreathPrimes

def seeds (base width : ℕ) : List ℤ :=
  (List.range width).map fun i => (pAt (2*(base+i+1)-1) : ℤ)

def differences (xs : List ℤ) : ℕ → List ℤ
  | 0 => xs
  | n+1 => let ys := differences xs n; List.zipWith (fun a b => |b-a|) ys ys.tail

def blockGood (base size r : ℕ) : Bool :=
  (differences (seeds base (size+97)) r).all fun x => decide (x ≤ 2)

theorem point_value (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i)
    {base size : ℕ} (hsize : base+size ≤ 8095) (r i : ℕ) (hi : r+i < size+97) :
    (differences (seeds base (size+97)) r)[i]? = some (g r (base+i+1)) := by
  induction r generalizing i with
  | zero =>
    rw [differences, seeds, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
        g, s, if_neg (by omega), nth _ (by omega)]
  | succ r ih =>
    rw [differences, List.getElem?_zipWith, List.getElem?_tail, ih i (by omega), ih (i+1) (by omega)]
    simp [g, Nat.add_assoc]

private theorem later_le {r : ℕ} (hr : 0 < r) {base w : ℕ}
    (h : ∀ i < w, g r (base+i+1) ≤ 2) (d i : ℕ) (hi : d+i < w) :
    g (r+d) (base+i+1) ≤ 2 := by
  induction d generalizing i with
  | zero => exact h i (by omega)
  | succ d ih =>
    have ha := ih i (by omega)
    have hb := ih (i+1) (by omega)
    have hn (j : ℕ) : 0 ≤ g (r+d) j := by
      obtain ⟨k, hk⟩ : ∃ k, r+d = k+1 := ⟨r+d-1, by omega⟩
      rw [hk, g]
      exact abs_nonneg _
    have hn₁ := hn (base+i+1)
    have hn₂ := hn (base+(i+1)+1)
    rw [Nat.add_succ, g, show base+i+1+1 = base+(i+1)+1 by omega]
    exact abs_le.mpr ⟨by omega, by omega⟩

theorem blockGood_sound (nth : ∀ i < 16384, pAt i = Nat.nth Nat.Prime i)
    {base size r : ℕ} (hsize : base+size ≤ 8095) (hpos : 0<r) (hr : r ≤ 97)
    (hb : blockGood base size r = true) : ∀ i < size, g 97 (base+i+1) ≤ 2 := by
  intro i hi
  have hcon (j : ℕ) (hj : j < size+97-r) : g r (base+j+1) ≤ 2 := by
    apply of_decide_eq_true
    apply List.all_eq_true.mp hb
    exact List.mem_of_getElem? (point_value nth hsize r j (by omega))
  have hs := later_le hpos hcon (97-r) i (by omega)
  rwa [Nat.add_sub_of_le hr] at hs

end GilbreathRows
