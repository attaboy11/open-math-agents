import ArithmeticCert
import TreeCast

namespace PackedAntisigma
open Finset AntisigmaPacked

private theorem radix_bits (k : ℕ) : radix^k = 2^(32*k) := (pow_mul ..).symm

private theorem bits_certificate {n h b v : ℕ} (hk : n < pm (2^h+1))
    (hp : ProductOK b (dNat (tree n 1 h) b) v (jNat (tree n 1 h) b)) :
    (∑ i ∈ range (n+1), ((PowerSeries.pentagonalSeries ℤ).coeff i : ZMod (2^b)) *
      (B:ZMod (2^b))^i) * (v:ZMod (2^b)) =
      -∑ i ∈ range (n+1), (i:ZMod (2^b)) * ((PowerSeries.pentagonalSeries ℤ).coeff i:ZMod (2^b)) *
        (B:ZMod (2^b))^i := by
  let t := tree n 1 h
  have tr := tree_coefficients_cast (ZMod (2^b)) n h hk
  rw [←tr.1,←tr.2,←denom_cast,←numerator_cast]
  exact hp

private def certMod (n M v : ℕ) : Prop :=
    (∑ i ∈ range (n+1), ((PowerSeries.pentagonalSeries ℤ).coeff i : ZMod M) *
      (radix:ZMod M)^i) * (v:ZMod M) =
      -∑ i ∈ range (n+1), (i:ZMod M) * ((PowerSeries.pentagonalSeries ℤ).coeff i:ZMod M) *
        (radix:ZMod M)^i

private theorem certified_generic {n h b v M : ℕ} (eqn : M=2^b)
    (hk : n < pm (2^h+1))
    (hp : ProductOK b (dNat (tree n 1 h) b) v (jNat (tree n 1 h) b)) : certMod n M v := by
  subst M
  exact bits_certificate hk hp

theorem packedSigma_correct (m h : ℕ) (hm : m≤29886160) (hk : m+4 < pm (2^h+1)) :
    packedSigma m h = pack (m+4+1) (ArithmeticFunction.sigma 1) := by
  apply sigma_pack_nat_certified (by omega)
  · rw [radix_bits]
    exact candidate_bound m h
  · exact certified_generic (n:=m+4) (h:=h) (b:=32*(m+4+1)) (v:=packedSigma m h)
      (radix_bits _) hk (candidate_product m h)
#print axioms packedSigma_correct
end PackedAntisigma
