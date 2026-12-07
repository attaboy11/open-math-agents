import BandFlow
import OMAReductions.R_oeis_a085807_R1_H2_R1

open Finset OMA.S_oeis_a085807

namespace ToeplitzPath

def rowMass {n : ℕ} (d : ℕ) (f : ℕ → ℕ) (e : ℕ) (i : Fin n) : ℤ :=
  let A := toeplitzMatrix n (fun x => if x=d then f (d+1) else f x)
  ∑ σ : Equiv.Perm (Fin n),
    if Int.natAbs ((i.val : ℤ) - (σ i).val) = e then ∏ j ∈ univ.erase i, A j (σ j) else 0

theorem rowMass_nonnegative {n : ℕ} (d : ℕ) (f : ℕ → ℕ) (e : ℕ) (i : Fin n) :
    0 ≤ rowMass d f e i := by
  unfold rowMass
  apply sum_nonneg
  intro σ _
  split
  · exact prod_nonneg fun j _ => Int.natCast_nonneg _
  · rfl

/-- The still-open registered H1 holds exactly when the greedy flow fits every
vertex for every admissible Toeplitz profile. Split flow at an edge can be necessary.
This equivalence does not prove that the vertex capacities always suffice. -/
theorem registered_iff_greedy_spill :
    OMA.R_oeis_a085807_R1_H2_R1.H1 ↔
    ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
      f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
      (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
      ∀ i ≤ n-(d+1), spill (paired (d+1) (rowMass (n:=n) d f (d+1)))
        (paired d (rowMass (n:=n) d f d)) i ≤ paired d (rowMass (n:=n) d f d) i := by
  constructor <;> intro h n r d f h6 h1 hd hr he h0 hbij hfix hfd hnext
  all_goals
    have hi := h n r d f h6 h1 hd hr he h0 hbij hfix hfd hnext
    have h' := original_bands_iff_transport he (show d+1<n by omega)
      (rowMass (n:=n) d f (d+1)) (rowMass (n:=n) d f d)
      (rowMass_nonnegative _ _ _) (rowMass_nonnegative _ _ _)
    rw [← intervals_iff_transport _ _ _ (by
      intro i _
      unfold paired value
      apply add_nonneg <;> split <;> first | exact rowMass_nonnegative _ _ _ _ | rfl)] at h'
    rw [intervals_iff_spill] at h'
  · exact h'.mp hi
  · exact h'.mpr hi

#print axioms registered_iff_greedy_spill
end ToeplitzPath
