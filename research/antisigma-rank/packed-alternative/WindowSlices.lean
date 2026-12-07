import WindowMask

/-! Small independently checkable windows of a shared packed divisor sum.
Each window keeps four extra lanes because offsets range from one to four. -/
namespace AntisigmaPacked.WindowSlices
open ArithmeticFunction OMA.S_oeis_a231364 AntisigmaCensus

def slice (s base words : ℕ) : ℕ :=
  (s >>> (32*base)) &&& ((1 <<< (32*words))-1)

theorem slice_pack (s base words total : ℕ) (a : ℕ → ℕ) (hs : s=pack total a)
    (hle : base+words ≤ total) (ha : ∀ j<total, a j<radix) :
    slice s base words = pack words (fun j => a (base+j)) := by
  subst s
  rw [slice,Nat.shiftRight_eq_div_pow,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2:ℕ)^(32*base)=radix^base by rw [← pow_mul],
      show (2:ℕ)^(32*words)=radix^words by rw [← pow_mul]]
  conv_lhs => rw [show total = base + (words + (total-base-words)) by omega]
  rw [pack_high,pack_low]
  · apply pack_ext
    intro j _; rw [Nat.add_comm j base]
  · intro j hj
    apply ha; omega
  · intro j hj
    apply ha; omega

def sliceMask (s base width d : ℕ) : ℕ :=
  LocalCompute.offsetMask base width (slice s base (width+4)) d

theorem slice_bit {s base l i d : ℕ} (hs : s = pack (29886161+4) (sigma 1))
    (hp : 0<base) (he : base+l≤29886161) (hi : i<l) (hd : d≤4) :
    (sliceMask s base l d).testBit (32*i+31) =
      decide (antisigma (base+i+d) = antisigma (base+i)) := by
  unfold sliceMask
  rw [slice_pack s base (l+4) (29886161+4) (sigma 1) hs (by omega)
    (fun j hj => (sigma_lane (by omega : j≤29886164)).trans (by decide : half<radix))]
  exact window_antisigma_bit hp he hi hd

def starts : List ℕ := [1,5,8585,16119,29886159]

def makeFlags (base len : ℕ) (allowed : List ℕ) : ℕ :=
  ((allowed.filter fun x => decide (base≤x ∧ x<base+len)).map
    fun x => laneFlag (x-base)).foldr (· ||| ·) 0

def expected (base len d : ℕ) : ℕ :=
  if d=1 then makeFlags base len starts else 0

private theorem fold_bit {b : ℕ} (xs : List ℕ)
    (h : (xs.foldr (· ||| ·) 0).testBit b=true) : ∃ x∈xs, x.testBit b=true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨x,hx,e⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

theorem flag_mem {base l i : ℕ} (xs : List ℕ)
    (h : (makeFlags base l xs).testBit (32*i+31)=true) : base+i∈xs := by
  obtain ⟨b,hb,hit⟩ := fold_bit _ h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨xmem,hcoord⟩ := List.mem_filter.mp hx
  have hbnd := of_decide_eq_true hcoord
  rw [laneFlag,Nat.one_shiftLeft,Nat.testBit_two_pow] at hit
  have eqv := of_decide_eq_true hit
  rwa [show base+i = x by omega]

theorem expected_hit {base l i d : ℕ} (h : (expected base l d).testBit (32*i+31)=true) :
    base+i ∈ hits ∧ base+i+d ∈ hits := by
  by_cases hd : d=1
  · subst d
    rw [expected,if_pos rfl] at h
    have hm := flag_mem starts h
    simp only [starts,List.mem_cons,List.not_mem_nil, or_false] at hm
    simp only [hits,Finset.mem_insert,Finset.mem_singleton]
    omega
  · simp [expected,hd] at h

/-- Four independently proved small masks may be assembled after they pass the kernel. -/
def Good (s base l : ℕ) : Prop :=
  ∀ d, 0<d → d≤4 → sliceMask s base l d = expected base l d

theorem good_four (s base l : ℕ)
    (h1 : sliceMask s base l 1=expected base l 1)
    (h2 : sliceMask s base l 2=expected base l 2)
    (h3 : sliceMask s base l 3=expected base l 3)
    (h4 : sliceMask s base l 4=expected base l 4) : Good s base l := by
  intro d hlow hhigh
  have : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem closes {s : ℕ} (hs : s = pack (29886161+4) (sigma 1))
    (cover : ∀ x, 0<x → x≤29886160 → ∃ b l, 0<b ∧ b≤x ∧ x<b+l ∧ b+l≤29886161 ∧ Good s b l) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  apply both_from_census
  intro n hn hp
  obtain ⟨pos,k,hk,kpos,other,eqv⟩ := (P_iff_four_neighborhood hn).mp hp
  obtain ⟨kl,ku⟩ := Finset.mem_Icc.mp hk
  have pair {a d : ℕ} (ha : 0<a) (hle : a≤29886160) (hd : 0<d ∧ d≤4)
      (hit : antisigma (a+d)=antisigma a) : a∈hits ∧ a+d∈hits := by
    obtain ⟨b,l,hb,hba,hab,hend,checked⟩ := cover a ha hle
    have bit := slice_bit (s:=s) (i:=a-b) hs hb hend (by omega) hd.2
    rw [checked d hd.1 hd.2,show b+(a-b)=a by omega,hit] at bit
    simp only [decide_true] at bit
    have h := expected_hit bit
    rwa [show b+(a-b)=a by omega] at h
  by_cases cmp : n<k
  · exact (pair (a:=n) (d:=k-n) pos hn (by omega) (by simpa [Nat.add_sub_of_le cmp.le] using eqv)).1
  · have h : k≤n := by omega
    have e : k+(n-k)=n := by omega
    have ans := (pair (a:=k) (d:=n-k) kpos (by omega) (by omega) (by rw [e]; exact eqv.symm)).2
    simpa only [e] using ans

/-- Exact aggregate interface for 28 full 2^20-lane windows and the shorter tail. -/
theorem closes_29 {s : ℕ} (hs : s = pack (29886161+4) (sigma 1))
    (cert : ∀ k : Fin 29, Good s (1048576*k.val+1)
      (min 1048576 (29886160 - 1048576*k.val))) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  apply closes hs
  intro x hx hb
  let k := (x-1)/1048576
  have hk : k<29 := by dsimp [k]; omega
  refine ⟨1048576*k+1, min 1048576 (29886160-1048576*k),
    by omega, ?_, ?_, ?_, cert ⟨k,hk⟩⟩
  · dsimp [k]; omega
  · dsimp [k]; omega
  · dsimp [k]; omega

#print axioms slice_pack
#print axioms slice_bit
#print axioms closes
#print axioms closes_29
end AntisigmaPacked.WindowSlices
