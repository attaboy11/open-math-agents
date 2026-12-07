import OMAStatements.S_oeis_a085807
namespace OMA.R_oeis_a085807_R1_H2_R1
open Finset OMA.S_oeis_a085807
/-- Compare the degree-one minor sums on consecutive band positions, using both directions. -/
def H1 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2 * d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d + 1) else f x)
    let M (e : ℕ) (i : Fin n) := ∑ σ : Equiv.Perm (Fin n),
      if Int.natAbs ((i.val : ℤ) - (σ i).val) = e then ∏ j ∈ univ.erase i, A j (σ j) else 0
    let I (e l h : ℕ) := (univ : Finset (Fin n)).filter
      (fun i => (l ≤ i.val ∧ i.val ≤ h) ∨ (e + l ≤ i.val ∧ i.val ≤ e + h))
    ∀ l h, l ≤ h → h < n - (d + 1) →
      (∑ i ∈ I (d + 1) l h, M (d + 1) i) ≤ ∑ i ∈ I d l (h + 1), M d i

end OMA.R_oeis_a085807_R1_H2_R1
