import IntegratedChecker

/-! Pack active, noncontradictory 512-bit lanes contiguously before each split. -/
namespace OMA.W315FirstRed

private def noLanes : Block := ⟨0,0,0,0⟩

private def appendLanes (l r : Block) : Block :=
  let off := 512*l.size
  ⟨l.size+r.size,joinBits off l.red r.red,joinBits off l.blue r.blue,0⟩

/-- A balanced stable filter. An empty half is discarded without inspecting
its children. Only the lowest 2^g lane positions belong to this input. -/
def packLive : Nat → Nat → Nat → Nat → Block
  | 0, live, red, blue =>
    if live=0 then noLanes else ⟨1,Nat.land red (low 512),Nat.land blue (low 512),0⟩
  | g+1, live, red, blue =>
    if live=0 then noLanes else
    let off := 512*2^g
    let l := packLive g (Nat.land live (low off)) red blue
    let r := packLive g (Nat.shiftRight live off) (Nat.shiftRight red off) (Nat.shiftRight blue off)
    appendLanes l r

private theorem append_left {N j : Nat} (hN : N≤218) {c : Nat → Bool} {l r : Block} (hj : j<l.size)
    (fr : Fact N c true j l.red) (fb : Fact N c false j l.blue) :
    ∃ k<(appendLanes l r).size, Fact N c true k (appendLanes l r).red ∧ Fact N c false k (appendLanes l r).blue := by
  refine ⟨j, by change j<l.size+r.size; omega, ?_, ?_⟩
  · intro x hx hh
    exact fr x hx ((join_lo (by omega : 512*j+x<512*l.size)).mp hh)
  · intro x hx hh
    exact fb x hx ((join_lo (by omega : 512*j+x<512*l.size)).mp hh)

private theorem append_right {N j : Nat} {c : Nat → Bool} {l r : Block} (hj : j<r.size)
    (fr : Fact N c true j r.red) (fb : Fact N c false j r.blue) :
    ∃ k<(appendLanes l r).size, Fact N c true k (appendLanes l r).red ∧ Fact N c false k (appendLanes l r).blue := by
  refine ⟨l.size+j, by change l.size+j<l.size+r.size; omega, ?_, ?_⟩
  · intro x hx hh
    have h := (join_hi (by omega : 512*l.size≤512*(l.size+j)+x)).mp hh
    rw [show 512*(l.size+j)+x-512*l.size=512*j+x by omega] at h
    exact fr x hx h
  · intro x hx hh
    have h := (join_hi (by omega : 512*l.size≤512*(l.size+j)+x)).mp hh
    rw [show 512*(l.size+j)+x-512*l.size=512*j+x by omega] at h
    exact fb x hx h

/-- Every selected input lane has a packed representative with sound facts. -/
theorem packLive_cover {N : Nat} (hN : N≤218) {c : Nat → Bool} (g : Nat) {j live red blue : Nat}
    (hj : j<2^g) (ha : Bit live (512*j)) (fr : Fact N c true j red) (fb : Fact N c false j blue) :
    let p := packLive g live red blue
    ∃ k<p.size, Fact N c true k p.red ∧ Fact N c false k p.blue := by
  dsimp only
  induction g generalizing j live red blue with
  | zero =>
    have h0 : j=0 := by simpa using hj
    have hn : live≠0 := by rintro rfl; simp [Bit] at ha
    subst j
    rw [packLive,if_neg hn]
    exact ⟨0,by change 0<1; decide,fact_and_left fr,fact_and_left fb⟩
  | succ g ih =>
    have hn : live≠0 := by rintro rfl; simp [Bit] at ha
    rw [packLive,if_neg hn]
    by_cases lh : j<2^g
    · have hl : Bit (Nat.land live (low (512*2^g))) (512*j) := bit_and.mpr ⟨ha,bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hr,hb⟩ := ih lh hl fr fb
      exact append_left hN hk hr hb
    · let k := j-2^g
      have heq : j=2^g+k := by dsimp [k]; omega
      have hk : k<2^g := by rw [Nat.pow_succ] at hj; omega
      have ha' : Bit (Nat.shiftRight live (512*2^g)) (512*k) := by
        apply bit_down.mpr
        rwa [show 512*k + 512*2^g = 512*j by omega]
      have shiftFact (v : Bool) (m : Nat) (s : Fact N c v j m) :
          Fact N c v k (Nat.shiftRight m (512*2^g)) := by
        intro x hx hb
        apply s x hx
        have h := bit_down.mp hb
        change Bit m (512*k+x+512*2^g) at h
        change Bit m (512*j+x)
        rwa [show 512*j+x = 512*k+x+512*2^g by omega]
      obtain ⟨i,hi,hr,hb⟩ := ih hk ha' (shiftFact _ _ fr) (shiftFact _ _ fb)
      exact append_right hi hr hb

private def liveLanes (N g active : Nat) (s : Nat × Nat) : Nat :=
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.xor active (Nat.land active (diffuse 9 clashes))

private theorem liveLanes_bit {N g a j : Nat} (hN : N≤218) (hj : j<2^g) {c : Nat → Bool}
    {s : Nat × Nat} (hs : StateOk N g j c s) (ha : Bit a (512*j)) :
    Bit (liveLanes N g a s) (512*j) := by
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have clear : ¬ Bit (diffuse 9 clashes) (512*j) := by
    intro bad
    obtain ⟨x,hx,h⟩ := (diffuse_bit 9 clashes (512*j)).mp bad
    obtain ⟨both,board⟩ := bit_and.mp h
    obtain ⟨hr,hb⟩ := bit_and.mp both
    have hx' : x < 512 := by simpa using hx
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx').mp board)
    exact Bool.noConfusion ((hs.1 x hxN hr).symm.trans (hs.2.1 x hxN hb))
  change (Nat.xor a (Nat.land a (diffuse 9 clashes))).testBit (512*j) = true
  rw [testBit_xor', testBit_land', show a.testBit (512*j)=true from ha,
    show (diffuse 9 clashes).testBit (512*j)=false from Bool.eq_false_iff.mpr clear]
  rfl

private def logCeil (n : Nat) : Nat := if n≤1 then 0 else (n-1).log2+1

def compactSuffix (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => clashedLanes N g active s
  | r::rs, g, active, s =>
    let p := packLive g (liveLanes N g active s) s.1 s.2
    if p.size=0 then true else
    let k := logCeil p.size
    if Nat.ble p.size (Nat.shiftLeft 1 k) then
      let M := tiles k (low N)
      let a := Nat.land (tiles k 1) (low (512*p.size))
      let nextA := Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 512 k))
      let split := splitMin3 k M (Nat.land p.red M,Nat.land p.blue M)
      compactSuffix N rs (k+1) nextA (adaptRound N (k+1) nextA r split)
    else false

private theorem compactAdvance_sound {N g j active : Nat} (hN : N ≤ 218) (hj : j < 2^g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s) :
    StateOk N g j c (adaptRound N g active k s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    rw [adaptRound]
    split
    · exact hs
    · dsimp only
      split
      · exact hs
      · exact ih _ (step_sound hN hj hn hs)

private theorem compactSuffix_false {N : Nat} (hN : N≤218) {c : Nat → Bool} (hn : ¬ Goal N c)
    (rs : List Nat) {g j active : Nat} {s : Nat × Nat} (hj : j<2^g)
    (ha : Bit active (512*j)) (hs : StateOk N g j c s)
    (hc : compactSuffix N rs g active s=true) : False := by
  induction rs generalizing g j active s with
  | nil => exact clashedLanes_false hN hj hs ha hc
  | cons r rs ih =>
    let p := packLive g (liveLanes N g active s) s.1 s.2
    obtain ⟨j', hj', fr,fb⟩ := packLive_cover hN g hj (liveLanes_bit hN hj hs ha) hs.1 hs.2.1
    have hjs : j'<p.size := hj'
    have hnz : p.size≠0 := by omega
    let k := logCeil p.size
    rw [compactSuffix] at hc
    change (if p.size=0 then true else if Nat.ble p.size (Nat.shiftLeft 1 k) then _ else false) = true at hc
    rw [if_neg hnz] at hc
    by_cases bound : Nat.ble p.size (Nat.shiftLeft 1 k)=true
    · rw [if_pos bound] at hc
      have hp : p.size≤2^k := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp bound
      have hjk : j'<2^k := lt_of_lt_of_le hjs hp
      let M := tiles k (low N)
      have hM : M<2^(512*2^k) := tiles_bound k (low_lt_512 hN)
      have hs' : StateOk N k j' c (Nat.land p.red M,Nat.land p.blue M) :=
        ⟨fact_and_left fr,fact_and_left fb,masked_and_M hN,masked_and_M hN,
         land_lt_of_lt hM,land_lt_of_lt hM⟩
      let a := Nat.land (tiles k 1) (low (512*p.size))
      have ha' : Bit a (512*j') := by
        apply bit_and.mpr
        refine ⟨(tile_bit k (m:=1) (j:=j') (x:=0) (Nat.one_lt_two_pow (n:=512) (by decide)) hjk (by decide : 0 < 512)).mpr
          (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
        omega
      obtain ⟨j'', hrel,hj'',hnew⟩ :=
        splitMin3_sound hN hjk hs' hs'.2.2.1 hs'.2.2.2.1 hs'.2.2.2.2.1 hs'.2.2.2.2.2
      apply ih hj'' _ (compactAdvance_sound hN hj'' hn r _ hnew) hc
      rw [tiles_shift_eq]
      exact active_step hrel ha'
    · simp only [bound,if_false,Bool.false_eq_true] at hc

def rejectCompact (N g first : Nat) (rounds : List Nat) (height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height+1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let active := Nat.land (tiles g 1) (low (512*z.size))
    compactSuffix N rounds g active (adaptRound N g active first (Nat.land z.red M, Nat.land z.blue M))
  else false

theorem rejectCompact_sound {N : Nat} (hN : N ≤ 218) {g first h code : Nat} {rounds : List Nat}
    {s : Nat × Nat} (hc : rejectCompact N g first rounds h code s = true) : ClosedState N s := by
  intro c hn fr fb
  unfold rejectCompact at hc
  dsimp only at hc
  let z := collect (h+1) code s
  by_cases bound : Nat.ble z.size (Nat.shiftLeft 1 g) = true
  · change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
    rw [if_pos bound] at hc
    have hz : z.size ≤ 2^g := by
      simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp bound
    obtain ⟨_,j,hj,hfr,hfb⟩ := collect_cover hN (h+1) code s fr fb
    have hjz : j<z.size := hj
    have hjg : j<2^g := lt_of_lt_of_le hjz hz
    let M := tiles g (low N)
    have hM : M<2^(512*2^g) := tiles_bound g (low_lt_512 hN)
    have hs : StateOk N g j c (Nat.land z.red M, Nat.land z.blue M) :=
      ⟨fact_and_left hfr, fact_and_left hfb, masked_and_M hN, masked_and_M hN,
       land_lt_of_lt hM, land_lt_of_lt hM⟩
    apply compactSuffix_false hN hn rounds hjg _ (compactAdvance_sound hN hjg hn first _ hs) hc
    change Bit (Nat.land (tiles g 1) (low (512*z.size))) (512*j)
    apply bit_and.mpr
    refine ⟨(tile_bit g (m:=1) (j:=j) (x:=0) (Nat.one_lt_two_pow (n:=512) (by decide)) hjg (by decide : 0 < 512)).mpr
      (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  · change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hc
    simp only [bound, if_false, Bool.false_eq_true] at hc

theorem kcompact (g first : Nat) (rounds : List Nat) (h code : Nat) {s : Nat × Nat}
    (hc : rejectCompact 218 g first rounds h code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectCompact_sound (by decide) hc

end OMA.W315FirstRed
