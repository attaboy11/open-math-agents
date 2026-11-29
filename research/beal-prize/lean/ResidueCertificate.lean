import Mathlib.Data.Nat.ModEq

/-! Finite certificates for excluding exponential sums modulo a fixed modulus. -/
namespace BealModular

/-- A set of residues contains the first power tested and is closed under one
further multiplication by the base. It may overestimate the true orbit. -/
def orbitOK (m base first : ℕ) (xs : List ℕ) : Bool :=
  xs.contains (base^first % m) &&
    xs.all (fun r => xs.contains ((r * base) % m))

/-- The following closed residue lists preclude a sum of the first two powers
being equal to the third power. Each base can have a different starting exponent. -/
def check (m a b c x₀ y₀ z₀ : ℕ) (A B C : List ℕ) : Bool :=
  orbitOK m a x₀ A && orbitOK m b y₀ B && orbitOK m c z₀ C &&
    A.all (fun r => B.all (fun s => !C.contains ((r+s) % m)))

theorem orbit_sound {m base first n : ℕ} {xs : List ℕ}
    (ok : orbitOK m base first xs = true) (hn : first ≤ n) : base^n % m ∈ xs := by
  obtain ⟨hfirst,closed⟩ := Bool.and_eq_true_iff.mp ok
  induction n, hn using Nat.le_induction with
  | base => simpa using hfirst
  | succ n _ ih =>
    have next := List.all_eq_true.mp closed _ ih
    simpa [pow_succ, Nat.mod_mul_mod] using next

theorem exclude {m a b c x₀ y₀ z₀ : ℕ} {A B C : List ℕ}
    (ok : check m a b c x₀ y₀ z₀ A B C = true)
    {u v w x y z : ℕ} (hu : u ≡ a [MOD m]) (hv : v ≡ b [MOD m]) (hw : w ≡ c [MOD m])
    (hx : x₀ ≤ x) (hy : y₀ ≤ y) (hz : z₀ ≤ z) : u^x + v^y ≠ w^z := by
  obtain ⟨habc,avoid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hab,hc⟩ := Bool.and_eq_true_iff.mp habc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  have ua : u^x % m ∈ A := (hu.pow x : u^x % m = a^x % m) ▸ orbit_sound ha hx
  have vb : v^y % m ∈ B := (hv.pow y : v^y % m = b^y % m) ▸ orbit_sound hb hy
  have wc : w^z % m ∈ C := (hw.pow z : w^z % m = c^z % m) ▸ orbit_sound hc hz
  have absent := List.all_eq_true.mp (List.all_eq_true.mp avoid _ ua) _ vb
  intro eq
  have sum : (u^x % m + v^y % m) % m ∈ C := by
    rw [← Nat.add_mod, eq]
    exact wc
  have forbidden : (u^x % m + v^y % m) % m ∉ C := by simpa using absent
  exact forbidden sum

/-- One infinite family. The exponents on the second and third bases may even
be positive; only the exponent on the first base needs to be at least three. -/
theorem class_2_3_7 {u v w x y z : ℕ}
    (hu : u ≡ 2 [MOD 56]) (hv : v ≡ 3 [MOD 56]) (hw : w ≡ 7 [MOD 56])
    (hx : 3 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : u^x + v^y ≠ w^z := by
  apply exclude (A := [8,16,32]) (B := [3,9,27,25,19,1]) (C := [7,49]) _ hu hv hw hx hy hz
  decide

theorem two_three_seven {x y z : ℕ} (hx : 3 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    2^x + 3^y ≠ (7:ℕ)^z := class_2_3_7 (by decide) (by decide) (by decide) hx hy hz

#print axioms class_2_3_7
#print axioms two_three_seven
end BealModular
