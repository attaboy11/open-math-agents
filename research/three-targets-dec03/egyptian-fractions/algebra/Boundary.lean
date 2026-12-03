import FirstSquare
import SecondSquare
import SquareGuards
import Normalization

namespace EgyptianCertificates

/-- The whole disjunction in registered H2. Its two witnesses share cost c²d. -/
def HasCertificate (p : ℕ) : Prop :=
  (∃ a c d : ℕ, 0<a ∧ 0<c ∧ 0<d ∧ 4*a*c*d-1 ∣ c*p+a) ∨
  ∃ c d k s : ℕ, 0<c ∧ 0<d ∧ k*s=4*c*c*d+1 ∧ 4*c*d ∣ p+s

theorem cost_iff (p : ℕ) : HasCertificate p ↔ ∃ m, AtCost p m := by
  constructor
  · rintro (⟨a,c,d,ha,hc,hd,h⟩ | ⟨c,d,k,s,hc,hd,hks,h⟩)
    · exact ⟨_,c,d,hc,hd,rfl,Or.inl ⟨a,ha,h⟩⟩
    · exact ⟨_,c,d,hc,hd,rfl,Or.inr ⟨k,s,by simpa [pow_two,Nat.mul_assoc] using hks,h⟩⟩
  · rintro ⟨_,c,d,hc,hd,_,hw⟩
    rcases hw with ⟨a,ha,h⟩ | ⟨k,s,hks,h⟩
    · exact Or.inl ⟨a,c,d,ha,hc,hd,h⟩
    · exact Or.inr ⟨c,d,k,s,hc,hd,by simpa [pow_two,Nat.mul_assoc] using hks,h⟩

/-- On the two nonresidues modulo five a fixed right-side certificate works. -/
theorem modulus_five (p : ℕ) (h24 : p%24=1) (h5 : p%5=2 ∨ p%5=3) :
    HasCertificate p := by
  right
  rcases h5 with h | h
  · exact ⟨1,5,7,3,by decide,by decide,by decide,by omega⟩
  · exact ⟨1,5,3,7,by decide,by decide,by decide,by omega⟩

theorem square_counterexample_without_prime (k : ℕ) :
    let p := (120*k+7)^2
    p%24=1 ∧ p%5=4 ∧ (∀ q : ℕ, q%4=3 → ¬q∣p+1 ∧ ¬q∣p+4) ∧ ¬HasCertificate p := by
  obtain ⟨h24,h5,hguards⟩ := Erdos242SquareGuards.square_guards k
  refine ⟨h24,h5,hguards,?_⟩
  rintro (⟨a,c,d,ha,hc,hd,h⟩ | ⟨c,d,l,s,_,hd,hls,h⟩)
  · exact Erdos242Obstruction.square_not_first _ _ _ _ ha hc hd h
  · exact Erdos242Obstruction.second_square_impossible hd hls h

end EgyptianCertificates

#print axioms EgyptianCertificates.cost_iff
#print axioms EgyptianCertificates.modulus_five
#print axioms EgyptianCertificates.square_counterexample_without_prime
