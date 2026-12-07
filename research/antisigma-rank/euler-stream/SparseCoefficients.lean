import EulerPent
import PackedCompute

namespace PackedAntisigma
open Finset

theorem pm_pent (k : ℕ) : pm k = pentagonal (k : ℤ) := by
  cases k with
  | zero => rfl
  | succ k =>
    apply Int.natCast_inj.mp
    rw [natCast_pentagonal, pm, Int.natCast_div, Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤3*(k+1))]
    push_cast
    rfl

theorem pp_pent (k : ℕ) : pp k = pentagonal (-(k : ℤ)) := by
  apply Int.natCast_inj.mp
  rw [natCast_pentagonal,pp,Int.natCast_div]
  push_cast
  congr 1
  ring

theorem pm_mono : Monotone pm := by
  intro k j h
  rw [pm_pent,pm_pent]
  exact pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) (by exact_mod_cast h)

theorem pm_le_pp (k : ℕ) : pm k ≤ pp k := by
  unfold pm pp
  gcongr
  omega

private theorem pm_inj : Function.Injective pm := by
  intro k j h
  simp only [pm_pent,pentagonal_inj,Int.natCast_inj] at h
  exact h

private theorem pp_inj : Function.Injective pp := by
  intro k j h
  simp only [pp_pent,pentagonal_inj,neg_inj,Int.natCast_inj] at h
  exact h

def truncWeight (N : ℕ) (w : ℕ → ℤ) (i : ℕ) : ℤ := if i≤N then w i else 0

/-- Sparse signs for all pentagonal coefficients through N, tested against
Mathlib's Euler pentagonal series, for an arbitrary weight on the degree. -/
theorem sparse_coefficients (N K : ℕ) (hk : N<pm (K+1)) (w : ℕ → ℤ) :
    (∑ i∈range (N+1), (PowerSeries.pentagonalSeries ℤ).coeff i * w i) =
    w 0 + ∑ k∈Icc 1 K, (-1:ℤ)^k*
      (truncWeight N w (pm k)+truncWeight N w (pp k)) := by
  let A := (Icc 1 K).image pm
  let B' := (Icc 1 K).image pp
  let T := insert 0 (A ∪ B')
  let f := fun i => (PowerSeries.pentagonalSeries ℤ).coeff i * truncWeight N w i
  have pm_zero : pm 0=0 := rfl
  have pp_zero : pp 0=0 := rfl
  have zero_out : 0∉A ∪ B' := by
    simp only [A,B',mem_union,mem_image,mem_Icc,not_or,not_exists]
    constructor
    · intro k hh
      have : k=0 := pm_inj (hh.2.trans pm_zero.symm)
      omega
    · intro k hh
      have : k=0 := pp_inj (hh.2.trans pp_zero.symm)
      omega
  have disj : Disjoint A B' := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,e⟩ := mem_image.mp hj
    have h := pentagonal_injective ((pp_pent b).symm.trans (e.trans (pm_pent a)))
    have := (mem_Icc.mp ha).1
    omega
  have cover {i : ℕ} (h : i ∈ range (N+1)) (hc : ∃ z : ℤ, pentagonal z = i) : i∈T := by
    have hN := mem_range.mp h
    obtain ⟨z,rfl⟩ := hc
    cases z with
    | ofNat k =>
      change pentagonal (k:ℤ) ∈ T
      change pentagonal (k:ℤ) < N+1 at hN
      rw [← pm_pent k]
      by_cases he : k=0
      · subst k
        simp [T,pm_zero]
      · have upper : k≤K := by
          by_contra! hu
          have := pm_mono (show K+1≤k by omega)
          rw [pm_pent k] at this
          omega
        exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨k,mem_Icc.mpr ⟨by omega,upper⟩,rfl⟩))
    | negSucc k =>
      have idz : Int.negSucc k = -((k+1:ℕ):ℤ) := rfl
      rw [idz,← pp_pent]
      have upper : k+1≤K := by
        by_contra! hu
        have := (pm_mono (show K+1≤k+1 by omega)).trans (pm_le_pp (k+1))
        rw [pp_pent,← idz] at this
        omega
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨k+1,mem_Icc.mpr ⟨by omega,upper⟩,rfl⟩))
  have hs : (∑ i∈range (N+1), f i) = ∑ i∈T, f i := by
    calc
      _ = ∑ i∈range (N+1) ∪ T, f i := by
        apply sum_subset (subset_union_left ..)
        intro i _ h
        simp only [mem_range,not_lt] at h
        simp [f,truncWeight,show ¬ i≤N by omega]
      _ = _ := by
        symm
        apply sum_subset (subset_union_right ..)
        intro i hi ht
        have hi' := (mem_union.mp hi).resolve_right ht
        have ne : i∉Set.range pentagonal := fun h => ht (cover hi' h)
        simp [f,PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ne]
  have s0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
    have z : pentagonal 0 = 0 := rfl
    simpa [z] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ (0 : ℤ)
  calc
    _ = ∑ i∈T, f i := by
      rw [← hs]
      apply sum_congr rfl
      intro i hi
      simp [f,truncWeight,show i≤N by have := mem_range.mp hi; omega]
    _ = _ := by
      rw [show T=insert 0 (A∪B') from rfl,sum_insert zero_out,sum_union disj]
      simp only [A,B',sum_image pm_inj.injOn,sum_image pp_inj.injOn]
      simp only [f,s0,truncWeight,zero_le,if_true,one_mul,mul_add,sum_add_distrib,pm_pent,pp_pent,
        PowerSeries.coeff_pentagonalSeries_pentagonal,Int.negOnePow_neg,Int.coe_negOnePow_natCast]
      push_cast
      ring
#print axioms sparse_coefficients
end PackedAntisigma
