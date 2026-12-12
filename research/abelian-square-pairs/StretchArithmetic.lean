import Mathlib
namespace PairCount
/-! Arithmetic for the proof for three ordinary stretches in ThreeStretches.md.
Here c ≤ e by reversal, a and g are the outer doubled-pair runs. -/
lemma long_tail (a c e g : ℕ) (h : c ≤ e) :
    a+c+e+g ≤ 2*max (max a g) e +
      2*(min c (max a g) + min (min a g) (e-c)) := by
  omega

set_option maxHeartbeats 1000000 in
lemma short_tail (a c e g : ℕ) (h : c ≤ e) :
    let M := max (max a g) e
    let W := max (min c (max a g)) (min e g)
    a+c+e+g < 2*M+2*W ∨
      (a+c+e+g = 2*M+2*W ∧ ((a=g ∧ c=e) ∨ (a=e ∧ g=c))) := by
  dsimp
  omega

lemma gain (a b c d e f g M B L S j : ℕ)
    (h : a+c+e+g ≤ 2*M+2*j) (h' : b+d+f = B+L+S)
    (h'' : S ≤ L)
    (sl : S < L ∨ a+c+e+g < 2*M+2*j) :
    a+b+c+d+e+f+g ≤ 2*(M+B/2+L+j) := by omega
end PairCount
#print axioms PairCount.long_tail
#print axioms PairCount.short_tail
#print axioms PairCount.gain
