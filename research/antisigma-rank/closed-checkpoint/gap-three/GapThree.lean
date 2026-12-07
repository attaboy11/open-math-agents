import Filter
import BatchPrime
import SegmentKernel
import BandMask

namespace AntisigmaSearch.SparseGap
open OMA.S_oeis_a231364 AntisigmaSearch.Pruning
def start (t tag : ℕ) : ℕ :=
  match tag with
  | 0 => t*t
  | 1 => 2*(t*t)
  | 2 => t*t-3
  | _ => 2*(t*t)-3

def usable (n : ℕ) : Bool := decide (0<n ∧ n≤29886160 ∧ 6 ∣ n+3)

theorem coverage {n : ℕ} (hp : 0<n) (hn : n≤29886160)
    (hit : antisigma (n+3)=antisigma n) :
    ∃ t<5467, ∃ tag<4, n=start t tag ∧ usable n = true := by
  have six := (upper_support hp hn hit).2.1 (by omega)
  have active : usable n = true := by simp [usable,hp,hn,six]
  have shape := gap_three_square_endpoint hp hn hit
  rcases shape with ⟨t, h|h⟩ | ⟨t, h|h⟩
  all_goals
    have tbound : t<5467 := by
      by_contra! big
      have z := Nat.pow_le_pow_left big 2
      norm_num at z
      omega
  · exact ⟨t,tbound,0,by decide,by simpa [start,pow_two] using h,active⟩
  · exact ⟨t,tbound,1,by decide,by simpa [start,pow_two] using h,active⟩
  · refine ⟨t,tbound,2,by decide,?_,active⟩
    simp only [start]
    rw [←pow_two,←h]
    omega
  · refine ⟨t,tbound,3,by decide,?_,active⟩
    simp only [start]
    rw [←pow_two,←h]
    omega

def rowOK (b : FactorBuckets) (n : ℕ) (x y : List ℕ) : Bool :=
  decide (x.prod = n ∧ y.prod=n+3 ∧ (∀ p ∈ x, b.recognizes p = true) ∧
    (∀ p ∈ y, b.recognizes p = true) ∧ factorSigma y ≠ factorSigma x+n*3+6)

theorem row_sound {b n x y} (hp : 0<n)
    (h9 : Nat.Coprime (Nat.factorial 9) b.small)
    (h75 : Nat.Coprime (Nat.factorial 75) b.mid)
    (h5500 : Nat.Coprime (Nat.factorial 5500) b.big)
    (ok : rowOK b n x y = true) : antisigma (n+3) ≠ antisigma n := by
  simp only [rowOK,decide_eq_true_eq] at ok
  rcases ok with ⟨hx,hy,px,py,diff⟩
  have sx := sigmaOfFactors hp hx (fun _ hm => b.sound h9 h75 h5500 (px _ hm))
  have sy := sigmaOfFactors (by omega : 0<n+3) hy (fun _ hm => b.sound h9 h75 h5500 (py _ hm))
  intro hit
  have same := (AntisigmaPacked.same_iff (d:=3) hp).mp hit
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, sx, sy] at same
  exact diff same

def NoGap (a l : ℕ) : Prop :=
  ∀ (t : Fin l) (tag : Fin 4), let n := start (a+t.val) tag.val
    usable n = true → antisigma (n+3) ≠ antisigma n

theorem finish (checked : NoGap 0 5467) {n : ℕ} (hp : 0<n) (hn : n≤29886160) :
    antisigma (n+3) ≠ antisigma n := by
  intro hit
  have ⟨t,ht,j,hj,eqn,active⟩ := coverage hp hn hit
  subst n
  exact checked ⟨t,ht⟩ ⟨j,hj⟩ (by simpa using active) (by simpa using hit)

end AntisigmaSearch.SparseGap
#print axioms AntisigmaSearch.SparseGap.finish
