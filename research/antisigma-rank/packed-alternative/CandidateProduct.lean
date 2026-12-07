import LowProduct
import EulerFinal
import WindowSlices

/-! Verify an arbitrary candidate packed divisor-sum vector by a single
truncated modular product and a width test; its generation algorithm is free. -/
namespace PackedAntisigma
open AntisigmaPacked

private theorem product_of_low {b d v j : ℕ} (h : LowProduct.mulLow d v b=j) :
    ProductOK b d v j := by
  rw [LowProduct.mulLow_eq] at h
  change (d:ZMod (2^b)) * v = j
  rw [← Nat.cast_mul,← h,ZMod.natCast_mod]

private theorem unique_product {b d u v j : ℕ} (hd : d%2=1)
    (h₁ : ProductOK b d u j) (h₂ : ProductOK b d v j)
    (hu : u<2^b) (hv : v<2^b) : u=v := by
  have inv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (LowBitInverse.inverse_modEq d b hd)
  push_cast at inv
  have comparison : (d:ZMod (2^b)) * u = (d:ZMod (2^b)) * v := h₁.trans h₂.symm
  have e := congrArg (fun z : ZMod (2^b) => (LowBitInverse.inverse d b:ZMod (2^b)) * z) comparison
  rw [← mul_assoc, mul_comm (LowBitInverse.inverse d b : ZMod (2^b)) d,
      inv,one_mul,← mul_assoc, mul_comm (LowBitInverse.inverse d b : ZMod (2^b)) d,inv,one_mul] at e
  have natEq := congrArg ZMod.val e
  simpa only [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] using natEq

theorem packed_of_product {m h s d j : ℕ} (hm : m≤29886160)
    (hk : m+4 < pm (2^h+1))
    (hd : d = dNat (tree (m+4) 1 h) (32*(m+5)))
    (hj : j = jNat (tree (m+4) 1 h) (32*(m+5)))
    (bound : s >>> (32*(m+5)) = 0)
    (check : LowProduct.mulLow d s (32*(m+5))=j) :
    s = pack (m+5) (ArithmeticFunction.sigma 1) := by
  subst d; subst j
  rw [Nat.shiftRight_eq_div_pow] at bound
  have small : s<2^(32*(m+5)) := (Nat.div_eq_zero_iff_lt (by positivity)).mp bound
  have hs : s = packedSigma m h :=
    unique_product (denom_odd _ (b:=32*(m+5)) (by omega))
      (product_of_low check) (candidate_product m h) small (candidate_bound m h)
  exact hs.trans (packedSigma_correct m h hm hk)

theorem ranks_from_product_windows {s d j : ℕ}
    (hd : d=dNat (tree 29886164 1 13) 956357280)
    (hj : j=jNat (tree 29886164 1 13) 956357280)
    (bound : s >>> 956357280 = 0)
    (check : LowProduct.mulLow d s 956357280=j)
    (cert : ∀ k : Fin 29, WindowSlices.Good s (1048576*k.val+1)
      (min 1048576 (29886160-1048576*k.val))) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 :=
  WindowSlices.closes_29
    (packed_of_product (m:=29886160) (h:=13) (by decide) (by decide) hd hj bound check) cert

#print axioms packed_of_product
#print axioms ranks_from_product_windows
end PackedAntisigma
