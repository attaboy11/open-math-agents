import ParitySection

namespace AntisigmaSections.Quartic
open AntisigmaSections
variable {R : Type*} [CommRing R]

/-- The four alias classes, without computing the zeros avoided by multisection. -/
def sectionVal (f : ℕ → R) (L r : ℕ) (y : R) : R :=
  evalSeq (fun n => f (4*n+r)) L y

private theorem decompose (f : ℕ → R) (L : ℕ) (y : R) :
    evalSeq f (4*L) y = sectionVal f L 0 (y^4) + y*sectionVal f L 1 (y^4) +
      y^2*sectionVal f L 2 (y^4) + y^3*sectionVal f L 3 (y^4) := by
  induction L with
  | zero => simp [sectionVal,evalSeq]
  | succ L ih =>
    have h : 4*(L+1) = 4*L+1+1+1+1 := by omega
    have inc (r : ℕ) : sectionVal f (L+1) r (y^4) =
        sectionVal f L r (y^4) + f (4*L+r)*y^(4*L) := by
      simp only [sectionVal,evalSeq,Finset.sum_range_succ,pow_mul]
    rw [h]
    have split (t : ℕ) : evalSeq f (t+1) y = evalSeq f t y + f t*y^t := by
      simp only [evalSeq,Finset.sum_range_succ]
    rw [split,split (4*L+1+1),split (4*L+1),split (4*L)]
    rw [ih,inc,inc,inc,inc]
    simp only [Nat.add_zero,pow_succ,Nat.add_assoc]
    ring

/-- In any commutative ring with a fourth root satisfying ω² = −1, the four
root evaluations recover each base-x⁴ pack after scaling by 4*x^r. -/
theorem filters (f : ℕ → R) (L : ℕ) (x w : R) (hw : w^2 = -1) :
  let u := evalSeq f (4*L) x
  let v := evalSeq f (4*L) (-x)
  let s := evalSeq f (4*L) (w*x)
  let t := evalSeq f (4*L) (-(w*x))
  u+v+s+t = 4*sectionVal f L 0 (x^4) ∧
  u-v-w*(s-t) = 4*x*sectionVal f L 1 (x^4) ∧
  u+v-s-t = 4*x^2*sectionVal f L 2 (x^4) ∧
  u-v+w*(s-t) = 4*x^3*sectionVal f L 3 (x^4) := by
  dsimp only
  rw [decompose,decompose,decompose,decompose]
  have w4 : w^4=1 := by calc
    w^4=(w^2)^2 := by ring
    _=1 := by rw [hw]; ring
  have w3 : w^3 = -w := by rw [pow_succ,hw]; ring
  simp only [neg_sq,Even.neg_pow (show Even 4 by decide),Odd.neg_pow (show Odd 3 by decide),
    mul_pow,hw,w4,w3,one_mul,neg_one_mul]
  constructor
  · ring
  constructor
  · linear_combination -(2*x*sectionVal f L 1 (x^4) - 2*x^3*sectionVal f L 3 (x^4))*hw
  constructor
  · ring
  · linear_combination (2*x*sectionVal f L 1 (x^4) - 2*x^3*sectionVal f L 3 (x^4))*hw

#print axioms filters
end AntisigmaSections.Quartic
