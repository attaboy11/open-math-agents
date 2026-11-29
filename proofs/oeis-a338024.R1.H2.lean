import OMAReductions.R_oeis_a338024_R1

/-! An explicit recursive policy for adjacent transfers in the cyclic four-peg
Tower of Hanoi. The finite routes and the arithmetic identity establish
attainment of the lengths predicted by Paul Zimmermann's A338024 recurrence.
The registered statement credits Sudharsan Rajendiran. Source: https://oeis.org/A338024 -/

/- A packed clockwise path certificate. Disk zero occupies the least significant
base-four digit of a position. Each radix-2¹⁹ certificate digit records a disk
and the next position. The starting and ending states are checked directly. -/
namespace HanoiBase
open OMA.S_oeis_a338024

def decode {n : ℕ} (s : ℕ) (i : Fin n) : Fin 4 := Fin.ofNat 4 (s / 4 ^ i.val)

theorem decode_zero (n : ℕ) : decode (n := n) 0 = fun _ => 0 := by
  funext i
  simp [decode, Fin.ofNat]

def link (n s d t : ℕ) : Bool :=
  if hd : d < n then
    let k : Fin n := ⟨d, hd⟩
    decide ((∀ e : Fin n, e < k → decode s e ≠ decode s k ∧ decode s e ≠ decode s k + 1) ∧
      decode t = Function.update (decode s) k (decode s k + 1))
  else false

private theorem link_sound {n s d t} (h : link n s d t = true) :
    Step (decode (n := n) s) (decode t) := by
  unfold link at h
  split at h
  next hk =>
    refine ⟨⟨d, hk⟩, ?_⟩
    unfold Legal
    exact of_decide_eq_true h
  next => contradiction

def Timed {n : ℕ} (k : ℕ) (s t : Fin n → Fin 4) : Prop :=
  ∃ h : Fin (k + 1) → (Fin n → Fin 4), h 0 = s ∧ h (Fin.last k) = t ∧
    ∀ i : Fin k, Step (h i.castSucc) (h i.succ)

private theorem prepend {n k} {s u t : Fin n → Fin 4}
    (hs : Step s u) (hu : Timed k u t) : Timed (k+1) s t := by
  obtain ⟨f, f0, fl, fs⟩ := hu
  refine ⟨Fin.cons s f, rfl, ?_, ?_⟩
  · simpa [← Fin.succ_last] using fl
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [f0] using hs
    · simpa [← Fin.succ_castSucc] using fs j

def check (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, t, _ => s == t
  | k + 1, s, t, word =>
      let d := word % 8
      let next := (word / 8) % 65536
      link n s d next && check n k next t (word / 524288)

theorem checked_timed (n k s t word : ℕ) (h : check n k s t word = true) :
    Timed k (decode (n := n) s) (decode t) := by
  induction k generalizing s word with
  | zero =>
    have e : s = t := of_decide_eq_true h
    subst t
    exact ⟨fun _ => decode s, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp h
    exact prepend (link_sound edge) (ih _ _ rest)
end HanoiBase

/- Move certificates for the 34 base routes. Each radix-2¹⁹ digit
records the moved disk in its low three bits and the resulting position in its other bits.
The kernel checks each move against the registered clockwise Hanoi rules. -/

namespace HanoiBase

private def base00Data : Nat :=
  0x55550aaa81555caaa9855522aabc955382aa6955494aaf2155e02abdb553b2aa6e154d82a9aa55256abca157902af3955e30abc4557ba2a77054ed0a9d895370aa6c154d46a9281525c2a4b457962af2455e792bc70578d0af18d5d30aba4157448ac881591c2b23256762ace4159c52b309566d2acd2159a02b35b562b0ac54d5baaa975052e90a5d054b902973952e34a5a614b482968b52912a53a54a66af4c85e980bd3697a2caf4385e864bd6c57ac8af5f64ebe09d7a13af1a73e14e7809cf6d38eca71b94e3389a66134c82698a4d2129a5a134b1268e14d1829a2952450248b84916693ac5274824e8b49912933a526673ccc879980f3369e62cbcc3879864f36c5e6c8bcdf478be0f17a1e2f1bc3e178780f0f6de0ecbc1b97833ae8661d0c83a18a74212e85a1d0b13a0e174182e82999050320b864166c9ac593483268b64912c93a5926633cc867980cf3699e2c33c5267baac77418ee431dc163b40c76e58ecdb1b9863720c6e298d8431b0263508c4a01894c31291625e0c4ba58966b72c86e580dcb69b92c372526e7a6dc741b8e4371c16e344dc481b89c371336ee62ddc45bbbb977702eed05dd88bb70176fa2ecf85b9e0b73816e692dc905b904b71196c202d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842470b40e1621c1c23830470528c0a018170302cc63588c69018d163122462748c4cc1b990373006e6d0dc591b870370c86ed88dd911bbec177c02ef405de30b7c216f002ded859d90b372166741ccc03990073140e4201c8103884061000c2601848830f0061d20c32c1b64036c006db40d9601b29037d502fa005f200be0817a002f7205e7007cc00f9001f1403c20078100e830190003260064880cf2018e0031a4062500dc801b800377002ec805b900b3600e6001c80038a0061200da001b00037b002f4003e8003c00070000d2001200020800200007200060000800008

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base00 : Timed 304 (decode (n := 8) 0) (decode 21845) :=
  checked_timed 8 304 0 21845 base00Data (by decide +kernel)

private def base01Data : Nat :=
  0x1775c2eeb45dd62bb9c1773eaee3ddda78bb4e1769a6ed255dbc8bb78176f6eececdd9b9bb33b6e662dcc85b98ab72136e5a6dca5dbf48b7e816fd76cfacd9f39b3e3567a62cf48d9ef2b3ce1679a2cf33b9e6173c82e788dce1039c3973836e6861cd0839a0c72412e49a5c925393c872780e4f6dc8ecb91b972338e2661c4c83898a71212e25a1c4b1388e171182e22998450308b861166c3ac5874830e8b61912c33a58666b6cc86d980db369b62c36c526dba8d9741b2e4365c16cb44d9481b29c365346fa62df445bebb97d702fad05f588be7017cfa2f8f65e9e0bd3817a692f4945ef20bde017bdb2f3b25e6e4bccf0f9981f3203e6287c840f9021f1083c200784c0f0911e1e43c1c078340f0641d0c23a10474128c82019070320c864d88c990193143242464b48c94b19e9033d0067ae0c75918e7231c68634c0c69018d163122462748c4cc1b990373006e6d0dc591b870370c86ed88dd911bbec177c02ef405de30b7c216f002ded859d90b372166741ccc03990073140e4201c8103884061000c2601848830f0061d20c32c1b64036c006db40d9601b29037d502fa005f200be0817a002f7205e7007cc00f9001f1403c20078100e830190003260064880cf2018e0031a4062500dc801b800377002ec805b900b3600e6001c80038a0061200da001b00037b002f4003e8003c00070000d2001200020800200007200060000800008

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base01 : Timed 219 (decode (n := 8) 0) (decode 48046) :=
  checked_timed 8 219 0 48046 base01Data (by decide +kernel)

private def base02Data : Nat :=
  0x15ddc2bbb457762aedc15dbeabb3e56e78adce15b9a6b72556fc8adf815bf72b3ecd67b9acf3d39e6273c84e78a9ce1139c0a7341ce4809c9313924672784e4e99c9993f3227e604fcda9f8b33f0e27e194fdb19fb233f7da3ef847de88fbc71ef863de047bdb8f3b31e6e63ccfa79984f3209e6293c84279024f1089c201384c270914e1e49c1c13834270644d0c29a1053412a482049070920c924d8249aa4925693ca1279024f3949e3093c4527ba2477048ed091d892370a46c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base02 : Timed 91 (decode (n := 8) 17476) (decode 44782) :=
  checked_timed 8 91 17476 44782 base02Data (by decide +kernel)

private def base03Data : Nat :=
  0x1e6663ccc87998af3211e640bcc4279080f2131e4247c87979070f20d1e4193c430f8841f104dc2083841c70832e1361c26ab8495f0f28e1e41c3ce7878c70f11e1ee9c1dc383b470762e0dc3c1b03836d70659e0c73c187b430c68610d0c17a1027423468463d04c3a09074113c822090471208ca41d8483aa9065926ca24d9049b399363526a624d4849a8c9251324ba64966cf2c89e5813cb6a792c4f2529e7a73c74278e44f1c19e3453c482789c4f1339ee633dc467bbb477708eed11dd8a3b70476fa8ecf91b9e2373846e698dc911b9063711c6c208d8711b0ca36d8c6d918dbe9197c232f4465e38c7c318f0231edc61d98c3731867d30cc261904c3149842130812608548100902612048a40f0481d29032d2364246c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base03 : Timed 131 (decode (n := 8) 17476) (decode 62259) :=
  checked_timed 8 131 17476 62259 base03Data (by decide +kernel)

private def base04Data : Nat :=
  0xc3331866430cc561908c320586213084061098c2123843cb083861068c20c9821870420e082781041020e20419409b081355024ae079440f2081e7303c6a074c40e9081d17032260674c0ccd8d9911b302366d46c598d8711b0ca36d8c6d918dbe9197c232f4465e38c7c318f0231edc61d98c3731867d30cc261904c3149842130812608548100902612048a40f0481d29032d2364246c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base04 : Timed 76 (decode (n := 8) 17476) (decode 49971) :=
  checked_timed 8 76 17476 49971 base04Data (by decide +kernel)

private def base05Data : Nat :=
  0xcb321966032cda658b0cb14996ea325d064b90c970592d13252064a70c94d19e98b3d1167aeac75c18eb431d62639c0c73e98e3db1a78634e0c69a58d2431a4163448c4881891c3123262762c4e4189c531309626d2c4d35b9a4373406e6b6dc565b89c371336ee62ddc45bbbb977702eed05dd88bb70176fa2ecf85b9e0b73816e692dc905b904b71196c202d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842070810e085181003026060488c0f0181d23032c63640c6c018db431964631c8c61d14c302984053058a409148d02918c51308a241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base05 : Timed 99 (decode (n := 8) 5188) (decode 26009) :=
  checked_timed 8 99 5188 26009 base05Data (by decide +kernel)

private def base06Data : Nat :=
  0x3333066640ccc5199083320466210c8401909832122643c8c83819068320c862184c4209882621040420e08419109b021354424ac879410f2021e7243c68874c10e9021d1643224867490ccd2d9905b300b66d16c592d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842070810e085181003026060488c0f0181d23032c63640c6c018db431964631c8c61d14c302984053058a409148d02918c51308a241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base06 : Timed 76 (decode (n := 8) 5188) (decode 13107) :=
  checked_timed 8 76 5188 13107 base06Data (by decide +kernel)

private def base07Data : Nat :=
  0x199983332066628cc84199023310864200c84c19091321e4641c0c83419064310c262104c4131082021070420c884d8109aa2125643ca0879010f3921e3043c4487ba1077020ed041d888370906c020db441964831c9061e10c3021840430588409108d02118c413088241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base07 : Timed 45 (decode (n := 8) 4164) (decode 13107) :=
  checked_timed 8 45 4164 13107 base07Data (by decide +kernel)

private def base08Data : Nat :=
  0x30cc061900c3141842030810608508100102602048840f0081d21032c2364046c008db411964231c8461d04c3009840130582409048d00918c113082241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base08 : Timed 26 (decode (n := 8) 1092) (decode 3123) :=
  checked_timed 8 26 1092 3123 base08Data (by decide +kernel)

private def base09Data : Nat :=
  0x1966432cc0659b4cb161962932dd464ba0c972192e0b25a264a40c94e1929a33d3167a22cf5d58eb831d6863ac4c73818e7d31c7b634f0c69c18d34b1a4a63790c6f018dedb19d963372c66794ccc2999053314a64214c812988452100a42614848a90f0521d2a432d4b64296c052db4a59654b1ca961c51c30a38414705a8c09518d0a318d4530a8a41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base09 : Timed 58 (decode (n := 8) 20804) (decode 26009) :=
  checked_timed 8 58 20804 26009 base09Data (by decide +kernel)

private def base10Data : Nat :=
  0x79980f3201e6283c84079020f1081c200384c070910e1e41c1c03834070640d0c21a10434128482009070120c824d8049aa0925613ca0279004f3909e3013c4427ba0477008ed011d882370846c008db411964231c8461d04c3009840130582409048d00918c113082241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base10 : Timed 45 (decode (n := 8) 1092) (decode 3891) :=
  checked_timed 8 45 1092 3891 base10Data (by decide +kernel)

private def base11Data : Nat :=
  0x19e6633cc86798acf2119e40b3c4267080ce1319c247387967070ce0d19c1933430e6841cd04b92083241c64832c9361926ab2495e4f28c9e4193ce7278c64f11c9ee991dc323b464762c8dc391b03236d64659c8c7391877130c62610c4c1789027123462463c44c3889071113c222084471088ca11d8423aa846590eca21d9043b39876350ea621d4843a8c865130cba619675b2c8b65816cb6ad92c5b252b67a76c742d8e45b1c1b63456c482d89c5b133b6e636dc46dbbad9770b2ed165d8acb70596fab2cf9639e2c73858e69b1c9163906c711d8c20b1871630cac6d8d8d91b1be9617c2c2f4585e3b07c360f02c1edd81d9b03736067dc0cc3819070314e0421c0813808660100c02618048b00f0601d2c032d8364306c060db4c1965831cb061e50c30a18414305a8409508d0a118d4130a8241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base11 : Timed 131 (decode (n := 8) 20548) (decode 53043) :=
  checked_timed 8 131 20548 53043 base11Data (by decide +kernel)

private def base12Data : Nat :=
  0x2b2c856580acb69592c2b252567a6ac74158e42b1c156344ac481589c2b13356e62adc455bbaa977052ed0a5d894b70a96c052db4a59654b1ca961c51c30a38414705a8c09518d0a318d4530a8a41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base12 : Timed 33 (decode (n := 8) 20804) (decode 22105) :=
  checked_timed 8 33 20804 22105 base12Data (by decide +kernel)

private def base13Data : Nat :=
  0x66600cc80198a03210064080c42010800213004244087901070020d004190043080841

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base13 : Timed 15 (decode (n := 8) 260) (decode 819) :=
  checked_timed 8 15 260 819 base13Data (by decide +kernel)

private def base14Data : Nat :=
  0x2ebb85d768baec575b82eb7d5d67cb9cf1739c2e734dce4ab9f9173f02e7ee5c7d9b8f7371e76d3cc5a790b4f1569c22d3815a683b490169262d248da4f0b49d369332de645bcc0b79b56f166de1c5bc32b7b636f646defad9df0b3bd16778ecdf0d9bc0b37b766766ccdcd999f73330e6641ccc53990873204e6211c8403909872122e43c9c83839068720c8e2185c420b882661040c20e18419309b061354c24ad879430f2061e72c3c69874c30e9061d16c32258674b0ccd6d990db301b66d36c596d870db0c9b6d8b6d916dbe8d97c1b2f4365e36c7c2d8f01b1edb61d96c372d867970cc2e1905c314b842170812e08558100b02616048ac0f0581d2b032d63642c6c058db4b1965631cac61d54c30a98415305aa409548d0a918d5130aa241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base14 : Timed 122 (decode (n := 8) 21572) (decode 47854) :=
  checked_timed 8 122 21572 47854 base14Data (by decide +kernel)

private def base15Data : Nat :=
  0x34cc869980d3369a62c34c5269ba8d1741a2e4345c168b40d16e5a2cdb439868720d0e29a184b436968698d6d21ada035b5b6b2b2d64e1ac99b5f316be22d7ddcafb815f682bec457b80af7d15e7d27cf04f9c09f3493e4827c824f88c9e1013c38278644f6c49ec893df523be0477a08ef191be12378046f6c8cec919b92333c266604cc80998a13210264084c42090801213024244487909070120d024190443088841

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base15 : Timed 69 (decode (n := 8) 4356) (decode 27033) :=
  checked_timed 8 69 4356 27033 base15Data (by decide +kernel)

private def base16Data : Nat :=
  0xbeee17dda2fbb15f6e0bedf57d9f2f73c5ee70bdcd37b922f720dee23bd8417b0e2f6195edb1bdb237b7d2f2f85e5e8bcbc778f86f1e05e3dbbc3b3786e6f0cfbe1987c320f8629f0843e1027c10af0201e04c3c091781e4f01c1e0343c065740c2e8105d0133202064070c80c990d8321aa64256c9ca193903273964e34c9a6193483268b64912c93a5926633cc867980cf3699e2c33c5267baac77418ee431dc163b40c76e58ecdb1b9863720c6e298d8431b0263508c4a01894c31291625e0c4ba58966b72c86e580dcb69b92c372526e7a6dc741b8e4371c16e344dc481b89c371336ee62ddc45bbbb977702eed05dd88bb70176fa2ecf85b9e0b73816e692dc905b904b71196c202d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842470b40e1621c1c23830470528c0a018170302cc63588c69018d163122462748c4cc1b990373006e6d0dc591b870370c86ed88dd911bbec177c02ef405de30b7c216f002ded859d90b372166741ccc03990073140e4201c8103884061000c2601848830f0061d20c32c1b64036c006db40d9601b29037d502fa005f200be0817a002f7205e7007cc00f9001f1403c20078100e830190003260064880cf2018e0031a4062500dc801b800377002ec805b900b3600e6001c80038a0061200da001b00037b002f4003e8003c00070000d2001200020800200007200060000800008

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base16 : Timed 224 (decode (n := 8) 0) (decode 48878) :=
  checked_timed 8 224 0 48878 base16Data (by decide +kernel)

private def base17Data : Nat :=
  0x1d5dc3abb475762eadc1d5bebab3e74e78e9ce1d39a7a72574fc8e9f81d3f73a3ecf47b9e8f3bc9e6393c87278ae4e11c9c0b9341f2480e4931c92479278724e9e4999cf3239e6073cdae78b3cf0e39e1973db1e7b23cf7d78ef871de8e3bc7c6f878de071bdbe33b3c66e78ccf69998d3321a662b4c8469902d3109a4203484c69091d21e5a41c3483469064d10c3a21074413c882091071220ca44d8489aa9125723ca2479048f3991e3523a62474848e8b91913233a64666cecc89d9813b36a762c4ec529dba93974272e44e5c19cb4539482729c4e5349fa633f4467ebb47d708fad11f58a3e7047cfa8f8f71e9e23d3847a698f4951ef223de047bdb8f3b31e6e63ccfa79984f3209e6293c84279024f1089c201384c270914e1e49c1c13834270644d0c29a1053412a482049070920c924d8249aa4925693ca1279024f3949e3093c4527ba2477048ed091d892370a46c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base17 : Timed 155 (decode (n := 8) 17476) (decode 60142) :=
  checked_timed 8 155 17476 60142 base17Data (by decide +kernel)

private def base18Data : Nat :=
  0x175dc2ebb45d762badc175beaeb3e5ce78b9ce1739a6e7255cfc8b9f8173f72e3ecdc7b9b8f3b69e62d3c85a78ab4e1169c0ad341da480b493169246d2785a4e9b49996f322de605bcdab78b36f0e2de195bdb1b7b236f7d6cef859de8b3bc766f86cde059bdbb33b3666e6cccfb999873320e6629cc843990273108e4201c84c39091721e4e41c1c83439064710c2e2105c4133082061070c20c984d8309aa61256c3ca1879030f3961e30c3c4587ba3077060ed0c1d898370b06c060db4c1965831cb061e50c30a18414305a8409508d0a118d4130a8241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base18 : Timed 91 (decode (n := 8) 20548) (decode 47854) :=
  checked_timed 8 91 20548 47854 base18Data (by decide +kernel)

private def base19Data : Nat :=
  0x61998c33218662b0c8461902c310984203084c61091c21e5841c3083461064c10c3821070413c082081071020ca04d8409aa8125703ca2079040f3981e3103c4607ba4077080ed101d8a0370c06c080db501966031cc061f40c30818410305a0409408d08118d0130a0241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base19 : Timed 45 (decode (n := 8) 16452) (decode 49971) :=
  checked_timed 8 45 16452 49971 base19Data (by decide +kernel)

private def base20Data : Nat :=
  0x66990cd3019a6d33458668a4cd7558ae8315c862b82c56818adcb159b62730c4e4189c531309626d2c4d35b9a4373406e6b6dc565b89c371336ee62ddc45bbbb977702eed05dd88bb70176fa2ecf85b9e0b73816e692dc905b904b71196c202d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842070810e085181003026060488c0f0181d23032c63640c6c018db431964631c8c61d14c302984053058a409148d02918c51308a241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base20 : Timed 80 (decode (n := 8) 5188) (decode 26265) :=
  checked_timed 8 80 5188 26265 base20Data (by decide +kernel)

private def base21Data : Nat :=
  0x69990d3301a66d34c58698a4d3751a2e8345c868b82d1681a2dcb459b68730d0e41a1c534309686d2d0d31ada435b406b6b6d6565ac9c359336be62d7c45afbb95f702bed057d88af7015efa2bcfa4f9e09f3813e6927c904f9049f1193c20278704f0c89ed893d9127bea477c08ef411de3237c246f008ded919d923372466784ccc0999013314264204c810988412100242604848890f0121d22432c4b64096c012db4259644b1c8961c11c3023840470588c09118d02318c453088a41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base21 : Timed 80 (decode (n := 8) 4420) (decode 27033) :=
  checked_timed 8 80 4420 27033 base21Data (by decide +kernel)

private def base22Data : Nat :=
  0xebbb3d76e7aecdf5b98eb723d6fcfacf8759e8eb3cbce7879ce0f39a2e7241ce4e79c8d73898e7121ce2339844f30e9e6197cdb239b60736dae6cb3cd8e39b19737b1e6f23cdfd78bf8717e8e2fc9c3f8787e070fdce0fb3c1ee783cf68798d0f21a1e2b438468702d0d07a1203424c68491d09e5a11c3423468463d04c3a09074113c822090471208ca41d8483aa9065926ca24d9049b399363526a624d4849a8c9251324ba64966cf2c89e5813cb6a792c4f2529e7a73c74278e44f1c19e3453c482789c4f1339ee633dc467bbb477708eed11dd8a3b70476fa8ecf91b9e2373846e698dc911b9063711c6c208d8711b0ca36d8c6d918dbe9197c232f4465e38c7c318f0231edc61d98c3731867d30cc261904c3149842130812608548100902612048a40f0481d29032d2364246c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base22 : Timed 140 (decode (n := 8) 17476) (decode 60347) :=
  checked_timed 8 140 17476 60347 base22Data (by decide +kernel)

private def base23Data : Nat :=
  0xcccc3999073311e6420cc8739906f310c66210cc41b908272134e424ac879190f0321ede41d9c83739067710cc62190c43158842710b462162c41c3883071053c20a084171082ce1358426ab849590f2a21e5043cb9879310f2461e7943c70878d10f18e1d30c3a41874490c882191c43232867630ce4219c543309866d30cd3ad9a45b340b66b76c566d89c5b133b6e636dc46dbbad9770b2ed165d8acb70596fab2cf9639e2c73858e69b1c9163906c711d8c20b1871630cac6d8d8d91b1be9617c2c2f4585e3b07c360f02c1edd81d9b03736067dc0cc3819070314e0421c0813808660100c02618048b00f0601d2c032d8364306c060db4c1965831cb061e50c30a18414305a8409508d0a118d4130a8241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base23 : Timed 116 (decode (n := 8) 20548) (decode 52428) :=
  checked_timed 8 116 20548 52428 base23Data (by decide +kernel)

private def base24Data : Nat :=
  0x177dc2efb45df62bbdc177beaef3edbe78b7ce16f9a6df245be41b7c476f082de1c5bc32b7b636f646defad9df0b3bd16778ecdf0d9bc0b37b766766ccdcd999f73330e6641ccc53990873204e6211c8403909872122e43c9c83839068720c8e2185c420b882661040c20e18419309b061354c24ad879430f2061e72c3c69874c30e9061d16c32258674b0ccd6d990db301b66d36c596d870db0c9b6d8b6d916dbe8d97c1b2f4365e36c7c2d8f01b1edb61d96c372d867970cc2e1905c314b842170812e08558100b02616048ac0f0581d2b032d63642c6c058db4b1965631cac61d54c30a98415305aa409548d0a918d5130aa241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base24 : Timed 103 (decode (n := 8) 21572) (decode 48110) :=
  checked_timed 8 103 21572 48110 base24Data (by decide +kernel)

private def base25Data : Nat :=
  0x3c33078640f0c51e1083c20478214e0401c09838122703c8e0381c068380ca68184d0209a02624040480e09019121b024354484ac93941272024e7249c68934c1269024d16492249274924cc279904f3009e6d13c59278704f0c89ed893d9127bea477c08ef411de3237c246f008ded919d923372466784ccc0999013314264204c810988412100242604848890f0121d22432c4b64096c012db4259644b1c8961c11c3023840470588c09118d02318c453088a41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base25 : Timed 76 (decode (n := 8) 4420) (decode 15411) :=
  checked_timed 8 76 4420 15411 base25Data (by decide +kernel)

private def base26Data : Nat :=
  0x12b32256604acda958b12b14a56ea4a5d094b912970652d14a52094a71294d25e98cbd1197aeb275c24eb449d62939c1273ea4e3dc9a78934e1269a64d2449a419344924882491c492329276324e4249c549309926d324d3679a44f3409e6b73c566789c4f1339ee633dc467bbb477708eed11dd8a3b70476fa8ecf91b9e2373846e698dc911b9063711c6c208d8711b0ca36d8c6d918dbe9197c232f4465e38c7c318f0231edc61d98c3731867d30cc261904c3149842130812608548100902612048a40f0481d29032d2364246c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base26 : Timed 99 (decode (n := 8) 17476) (decode 38297) :=
  checked_timed 8 99 17476 38297 base26Data (by decide +kernel)

private def base27Data : Nat :=
  0xc3cc3879070f11e1c20c38738706f0d0c61a10c3419848270934e124ac279184f0309ede11d9c23738467304cc60990c13158242704b460962c11c3823070453c08a081171022ce0758c0e9081d17032260674c0ccd8d9911b302366d46c598d8711b0ca36d8c6d918dbe9197c232f4465e38c7c318f0231edc61d98c3731867d30cc261904c3149842130812608548100902612048a40f0481d29032d2364246c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base27 : Timed 80 (decode (n := 8) 17476) (decode 50124) :=
  checked_timed 8 80 17476 50124 base27Data (by decide +kernel)

private def base28Data : Nat :=
  0x33cc267904cf1199c20338726706ccd0c19a103341864824c9349924a3279064f00c9ed991d93237264670c4cc189903131462424c4b418962311c262304c453108a021170422cc875890e9021d1643224867490ccd2d9905b300b66d16c592d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842070810e085181003026060488c0f0181d23032c63640c6c018db431964631c8c61d14c302984053058a409148d02918c51308a241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base28 : Timed 80 (decode (n := 8) 5188) (decode 13260) :=
  checked_timed 8 80 5188 13260 base28Data (by decide +kernel)

private def base29Data : Nat :=
  0x777d9eef73dde73b7cc76f90edf15dbc27b7b476f60edef9d9debb37d7667edccf1b99c37334ee648dcc83b988f72106e439dc837b886371086e20dd8413b09a761256c3c8d8783b0e8b61906c338d8669b6cc76d88edb73db2e1b65a76ca5edf48dbe81b7d7b2face5f39cbe3597a632f48e5ef2cbce1979a32f32e3e61c7c838f88f1e1063c39c78378e8631d0863a0cc64138c9a71925633c8c67818cf6f18ece31b9c63398a66314c86298ac52138a5a314b1628e1c51838a29e1450428b8851670bac6174842e8b859130b3a616675acc8b59816b36ad62c5ac52b5ba969742d2e45a5c1b4b4569482d29c5a534b7a636f446debad9d70b3ad16758ace7059cfab38f7669e2cd3859a69b349566f22cde059bdbb33b3666e6cccfb999873320e6629cc843990273108e4201c84c39091721e4e41c1c83439064710c2e2105c4133082061070c20c984d8309aa61256c3ca1879030f3961e34c3a61874830e8b61912c33a58666b6cc86d980db369b62c36c526dba8d9741b2e4365c16cb44d9481b29c365346fa62df445bebb97d702fad05f588be7017cfa2f8f65e9e0bd3817a692f4945ef20bde017bdb2f3b25e6e4bccf0f9981f3203e6287c840f9021f1083c200784c0f0911e1e43c1c078340f0641d0c23a10474128c82019070320c864d88c990193143242464b48c94b19e9033d0067ae0c75918e7231c68634c0c69018d163122462748c4cc1b990373006e6d0dc591b870370c86ed88dd911bbec177c02ef405de30b7c216f002ded859d90b372166741ccc03990073140e4201c8103884061000c2601848830f0061d20c32c1b64036c006db40d9601b29037d502fa005f200be0817a002f7205e7007cc00f9001f1403c20078100e830190003260064880cf2018e0031a4062500dc801b800377002ec805b900b3600e6001c80038a0061200da001b00037b002f4003e8003c00070000d2001200020800200007200060000800008

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base29 : Timed 301 (decode (n := 8) 0) (decode 61179) :=
  checked_timed 8 301 0 61179 base29Data (by decide +kernel)

private def base30Data : Nat :=
  0x59990b3301666d2cc58598a4b375162e82c5c858b82b168962902c53858a68b74c56e88add764bae0975a12eb125ce04b9f4971ed2d3c25a704b4d2969212d20a5a244a440948e12919253b14a72094e292984a53694a69cf4d21e9a03d35b7a2b2f44e1e899bd7317ae22f5ddcebb81d7683aec475b80eb7d1d67c39cf0739c0e7349ce4839c827388ce6101cc3839864736c4e6c89cdf438be0717a0e2f19c3e13878070f6ce0ec9c1b93833a68660d0c81a18a34212685a0d0b11a0e134182682989050120b82416649ac493481268b24912493a4926613cc8279804f3689e2c93c38278644f6c49ec893df523be0477a08ef191be12378046f6c8cec919b92333c266604cc80998a13210264084c42090801213024244487909070120d024190443088841

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base30 : Timed 124 (decode (n := 8) 4356) (decode 22937) :=
  checked_timed 8 124 4356 22937 base30Data (by decide +kernel)

private def base31Data : Nat :=
  0x969912d3025a6d4b458968a52d7564ae8495c892b83256824adcc959b9273124e4249c549309926d324d3679a44f3409e6b73c566789c4f1339ee633dc467bbb477708eed11dd8a3b70476fa8ecf91b9e2373846e698dc911b9063711c6c208d8711b0ca36d8c6d918dbe9197c232f4465e38c7c318f0231edc61d98c3731867d30cc261904c3149842130812608548100902612048a40f0481d29032d2364246c048db491965231ca461d44c30898411305a2409448d08918d1130a2241

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base31 : Timed 80 (decode (n := 8) 17476) (decode 38553) :=
  checked_timed 8 80 17476 38553 base31Data (by decide +kernel)

private def base32Data : Nat :=
  0x15ddc2bbb457762aedc15dbeabb3e56e78adce15b9a6b72556fc8adf815bf72b3ecd67b9acf3d39e6273c84e78a9ce1139c0a7341ce4809c9313924672794e4709c8d13918e7130ce2419c44b30882611c4c2329876330e4261c54c309986d330d326da44db409b6b7365666c9c4d9339be6337c466fbb45f708bed117d8a2f7045efa8bcfb0f9e21f3843e6987c910f9061f11c3c20878710f0ca1ed8c3d9187beb077c20ef441de3837c306f020dedc19d9833730667d0ccc2199043314864210c812188442100842610848a10f0421d28432d0b64216c042db4859650b1ca161c41c30838410705a0c09418d08318d0530a0a41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base32 : Timed 103 (decode (n := 8) 16708) (decode 44782) :=
  checked_timed 8 103 16708 44782 base32Data (by decide +kernel)

private def base33Data : Nat :=
  0x15d766badcd759bae7315ce46b9f9d71f0ae3d15c792b4f0d69c1ad3455a482b49c56933ade635bc46b7ba56770aced159d8ab370d66c0acdb559966b31cd661e9cc31398427305ce4099c8d13918e7130ce2419c44b30882611c4c2329876330e4261c54c309986d330d326da44db409b6b7365666c9c4d9339be6337c466fbb45f708bed117d8a2f7045efa8bcfb0f9e21f3843e6987c910f9061f11c3c20878710f0ca1ed8c3d9187beb077c20ef441de3837c306f020dedc19d9833730667d0ccc2199043314864210c812188442100842610848a10f0421d28432d0b64216c042db4859650b1ca161c41c30838410705a0c09418d08318d0530a0a41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem base33 : Timed 107 (decode (n := 8) 16708) (decode 44731) :=
  checked_timed 8 107 16708 44731 base33Data (by decide +kernel)

def startCode (i : Fin 34) : Nat := [0, 0, 17476, 17476, 17476, 5188, 5188, 4164, 1092, 20804, 1092, 20548, 20804, 260, 21572, 4356, 0, 17476, 20548, 16452, 5188, 4420, 17476, 20548, 21572, 4420, 17476, 17476, 5188, 0, 4356, 17476, 16708, 16708].getD i.val 0

def finishCode (i : Fin 34) : Nat := [21845, 48046, 44782, 62259, 49971, 26009, 13107, 13107, 3123, 26009, 3891, 53043, 22105, 819, 47854, 27033, 48878, 60142, 47854, 49971, 26265, 27033, 60347, 52428, 48110, 15411, 38297, 50124, 13260, 61179, 22937, 38553, 44782, 44731].getD i.val 0

def baseLength (i : Fin 34) : Nat := [304, 219, 91, 131, 76, 99, 76, 45, 26, 58, 45, 131, 33, 15, 122, 69, 224, 155, 91, 45, 80, 80, 140, 116, 103, 76, 99, 80, 80, 301, 124, 80, 103, 107].getD i.val 0

theorem allBase (i : Fin 34) : Timed (baseLength i)
    (decode (n := 8) (startCode i)) (decode (finishCode i)) := by
  fin_cases i
  · exact base00
  · exact base01
  · exact base02
  · exact base03
  · exact base04
  · exact base05
  · exact base06
  · exact base07
  · exact base08
  · exact base09
  · exact base10
  · exact base11
  · exact base12
  · exact base13
  · exact base14
  · exact base15
  · exact base16
  · exact base17
  · exact base18
  · exact base19
  · exact base20
  · exact base21
  · exact base22
  · exact base23
  · exact base24
  · exact base25
  · exact base26
  · exact base27
  · exact base28
  · exact base29
  · exact base30
  · exact base31
  · exact base32
  · exact base33

private def gateLeftData : Nat :=
  0x177702eed05dd88bb70176fa2ecf85b9e0b73816e692dc905b904b71196c202d8705b0c8b6d896d912dbe8597c0b2f4165e32c7c258f00b1ed961d92c3725867870cc0e1901c3143842470b40e1621c1c23830470528c0a018170302cc63588c69018d163122462748c4cc1b990373006e6d0dc591b870370c86ed88dd911bbec177c02ef405de30b7c216f002ded859d90b372166741ccc03990073140e4201c8103884061000c2601848830f0061d20c32c1b64036c006db40d9601b29037d502fa005f200be0817a002f7205e7007cc00f9001f1403c20078100e830190003260064880cf2018e0031a4062500dc801b800377002ec805b900b3600e6001c80038a0061200da001b00037b002f4003e8003c00070000d2001200020800200007200060000800008

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem gateLeft : Timed 125 (decode (n := 7) 0) (decode 12014) :=
  checked_timed 7 125 0 12014 gateLeftData (by decide +kernel)

private def gateRightData : Nat :=
  0xeeec9ddb93bb3676e60edc81db8a3b61276da0edb01db7b3b2f4763e0ec791d8703b0d076194dc309b840370b26e0e0dc181b82c360546c6a0d8d11b120362706c4ccdb989b71036e126dda0dbb01b77d32ef465be0cb791967032cd065990c73098e4131c4663080c61c98c1b3143062840c50710a09214d24292885e410bc12174442c80859c10b352d6625ac44b5b9969702d2d25a52cb7a416f402deb859d64b39c9671a2cd3059a44b379166702ccd05999873308e6411cc4639080721c8e41b1c4303884071068c209184d23092861e40c3c11874430c80619c0c3341b66236c446db98d9701b2d23652c6fa40df401bebc17d642f9c85f1a0bd3017a442f7905e700bcd0179941f3083e4107c460f0801e1c03c3207b620f6401ec483de807bc00f7f40efd81bf8037e6067c00cf4019e103382066880c900193903234062600c480188c02112043a40865816c802d8005b680b2c8163902c3803860070800e0b01812031a4062500dc801b800377002ec805b800b620164002c4005830070400c00018c00311006e6005c000b400162001c200300006d0005900070000c4000800008

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem gateRight : Timed 178 (decode (n := 7) 0) (decode 15291) :=
  checked_timed 7 178 0 15291 gateRightData (by decide +kernel)

theorem sevenGate : ∃ (u : Fin 7 → Fin 4) (l r : ℕ),
    (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧ Timed l (fun _ => 0) u ∧
    Timed r (fun _ => 0) (fun i => 1 - u i) ∧ l + 1 + r = 304 := by
  refine ⟨decode 12014, 125, 178, ?_, ?_, ?_, rfl⟩
  · decide +kernel
  · simpa [decode_zero] using gateLeft
  · have hr : decode (n := 7) 15291 = (fun i => 1 - decode 12014 i) := by decide +kernel
    simpa only [decode_zero, hr] using gateRight

end HanoiBase

/- Replace the smallest disk of a cyclic four-peg Hanoi path by a tower. -/
namespace HanoiSubstitution

open OMA.S_oeis_a338024

abbrev Config (n : ℕ) := Fin n → Fin 4

/-- Paths use exactly the legal moves in the registered one-peg-away problem. -/
def Walk {n : ℕ} : ℕ → Config n → Config n → Prop
  | 0, s, t => s = t
  | k+1, s, t => ∃ u, Step s u ∧ Walk k u t

theorem walk_iff_trace {n k : ℕ} {s t : Config n} : Walk k s t ↔
    ∃ f : Fin (k+1) → Config n, f 0 = s ∧ f (Fin.last k) = t ∧
      ∀ i : Fin k, Step (f i.castSucc) (f i.succ) := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro eq; exact ⟨fun _ => s,rfl,eq,Fin.elim0⟩
    · rintro ⟨f,h0,hl,_⟩; exact h0.symm.trans hl
  | succ k ih =>
    constructor
    · rintro ⟨u,hu,ht⟩
      obtain ⟨f,f0,fl,fs⟩ := ih.mp ht
      refine ⟨Fin.cons s f,by simp,by simpa [← Fin.succ_last] using fl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f0] using hu
      · simpa [← Fin.succ_castSucc] using fs j
    · rintro ⟨f,f0,fl,fs⟩
      refine ⟨f 1,?_,ih.mpr ⟨fun i => f i.succ,rfl,?_,?_⟩⟩
      · simpa [f0] using fs 0
      · simpa [Fin.succ_last] using fl
      · intro j; exact fs j.succ

end HanoiSubstitution

/- Exact composition of four-peg cyclic Hanoi paths at largest-disk crossings.
The list is in temporal order; each entry records the small disks' configuration
at a crossing and the length of their path from the preceding crossing. -/
namespace HanoiPolicy

open OMA.S_oeis_a338024
open HanoiSubstitution (Config Walk)

def Timed {n : ℕ} (length : ℕ) (s t : Config n) : Prop :=
  ∃ f : Fin (length+1) → Config n, f 0 = s ∧ f (Fin.last length) = t ∧
    ∀ i : Fin length, Step (f i.castSucc) (f i.succ)

def attach {n : ℕ} (s : Config n) (p : Fin 4) : Config (n+1) :=
  Fin.lastCases (motive := fun _ => Fin 4) p s

def clear {n : ℕ} (s : Config n) (p : Fin 4) : Prop :=
  ∀ i, s i ≠ p ∧ s i ≠ p+1

private theorem lift_step {n : ℕ} {s t : Config n} (p : Fin 4) (h : Step s t) :
    Step (attach s p) (attach t p) := by
  obtain ⟨d,legal,rfl⟩ := h
  refine ⟨d.castSucc,?_,?_⟩
  · intro e
    induction e using Fin.lastCases with
    | last => intro he; exact (not_lt_of_ge (Fin.castSucc_lt_last d).le he).elim
    | cast e => intro he; simpa [attach] using legal e he
  · funext i
    induction i using Fin.lastCases with
    | last => simp [attach, Function.update_of_ne (ne_of_gt (Fin.castSucc_lt_last d))]
    | cast i =>
      by_cases e : i = d
      · subst i; simp [attach]
      · have ne : i.castSucc ≠ d.castSucc := fun h => e (Fin.castSucc_injective _ h)
        simp [attach, Function.update_of_ne e, Function.update_of_ne ne]

private theorem cross_step {n : ℕ} {s : Config n} {p : Fin 4} (h : clear s p) :
    Step (attach s p) (attach s (p+1)) := by
  refine ⟨Fin.last n,?_,?_⟩
  · intro e
    induction e using Fin.lastCases with
    | last => intro he; exact (lt_irrefl _ he).elim
    | cast e => intro _; simpa [attach] using h e
  · funext i
    induction i using Fin.lastCases with
    | last => simp [attach]
    | cast i => simp [attach]

private theorem keep_largest {n l : ℕ} {s t : Config n} (p : Fin 4) (h : Walk l s t) :
    Walk l (attach s p) (attach t p) := by
  induction l generalizing s with
  | zero => exact congrArg (fun x => attach x p) h
  | succ l ih =>
    obtain ⟨v,hv,vt⟩ := h
    exact ⟨attach v p,lift_step p hv,ih vt⟩

private theorem join {n a b : ℕ} {s v t : Config n} (h : Walk a s v) (k : Walk b v t) :
    Walk (a+b) s t := by
  induction a generalizing s with
  | zero => change s = v at h; simpa [h] using k
  | succ a ih =>
    obtain ⟨u,hu,uv⟩ := h
    rw [Nat.succ_add]
    exact ⟨u,hu,ih uv⟩

/-- A schedule supplies a small-board path up to each legal crossing, then a
small-board path of length r to the requested final configuration. -/
def Follows {n : ℕ} (p : Fin 4) (s : Config n) :
    List (Config n × ℕ) → Config n → ℕ → Prop
  | [], t, r => Timed r s t
  | (u,l) :: rest, t, r =>
    Timed l s u ∧ clear u p ∧ Follows (p+1) u rest t r

/-- The cost includes one move of the largest disk per listed gate. -/
theorem compose {n r : ℕ} {s t : Config n} {p : Fin 4} {gates : List (Config n × ℕ)}
    (h : Follows p s gates t r) :
    Timed ((gates.map Prod.snd).sum + gates.length + r)
      (attach s p) (attach t (p + gates.length • (1 : Fin 4))) := by
  induction gates generalizing p s with
  | nil =>
    have tail := keep_largest p (HanoiSubstitution.walk_iff_trace.mpr h)
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add, zero_nsmul, add_zero]
    exact HanoiSubstitution.walk_iff_trace.mp tail
  | cons g rest ih =>
    obtain ⟨u,l⟩ := g
    obtain ⟨leg,free,tail⟩ := h
    have before := keep_largest p (HanoiSubstitution.walk_iff_trace.mpr leg)
    have after := HanoiSubstitution.walk_iff_trace.mpr (ih tail)
    have crossing : Walk (((rest.map Prod.snd).sum + rest.length + r)+1)
        (attach u p) (attach t ((p+1) + rest.length • (1 : Fin 4))) :=
      ⟨attach u (p+1),cross_step free,after⟩
    have route : Timed (l+((rest.map Prod.snd).sum + rest.length + r + 1))
        (attach s p) (attach t ((p+1) + rest.length • (1 : Fin 4))) :=
      HanoiSubstitution.walk_iff_trace.mp (join before crossing)
    have peg : (p+1) + rest.length • (1 : Fin 4) = p + (rest.length+1) • (1 : Fin 4) := by
      rw [succ_nsmul]; abel
    rw [peg] at route
    have cost : l + ((rest.map Prod.snd).sum + rest.length + r + 1) =
        (l + (rest.map Prod.snd).sum) + (rest.length+1) + r := by omega
    simpa [cost] using route

/-- Rotating every peg preserves each native move and its direction. -/
theorem rotate_timed {n l : ℕ} {s t : Config n} (p : Fin 4) (h : Timed l s t) :
    Timed l (fun i => p+s i) (fun i => p+t i) := by
  obtain ⟨f,first,last,legal⟩ := h
  refine ⟨fun j i => p + f j i, by simp [first], by simp [last], ?_⟩
  intro j
  obtain ⟨d,leg,eq⟩ := legal j
  refine ⟨d,fun e he => ?_,?_⟩
  · simpa [add_assoc] using leg e he
  · dsimp only; rw [eq]; funext i
    by_cases hi : i = d
    · subst i; simp [add_assoc]
    · simp [Function.update_of_ne hi]

private theorem reflected_step {n : ℕ} {s t : Config n} (p : Fin 4) (h : Step s t) :
    Step (fun i => p - t i) (fun i => p - s i) := by
  obtain ⟨d,leg,rfl⟩ := h
  refine ⟨d,?_,?_⟩
  · intro e he
    have hne := ne_of_lt he
    have valid := leg e he
    simp only [Function.update_of_ne hne, Function.update_self]
    constructor
    · intro eq
      exact valid.2 (by apply_fun fun z : Fin 4 => p-z at eq; simpa using eq)
    · intro eq
      exact valid.1 (by apply_fun fun z : Fin 4 => p-z at eq; convert eq using 1 <;> abel)
  · funext i
    by_cases hi : i = d
    · subst i; simp; abel
    · simp [hi]

/-- Reflecting the peg labels reverses moves. Reversing the entire time trace
turns the result back into a legal clockwise path. -/
theorem reflect_timed {n l : ℕ} {s t : Config n} (p : Fin 4) (h : Timed l s t) :
    Timed l (fun i => p-t i) (fun i => p-s i) := by
  have forward := HanoiSubstitution.walk_iff_trace.mpr h
  apply HanoiSubstitution.walk_iff_trace.mp
  clear h
  induction l generalizing s with
  | zero => change s = t at forward; subst t; rfl
  | succ l ih =>
    obtain ⟨u,leg,ut⟩ := forward
    have one : Walk 1 (fun i => p-u i) (fun i => p-s i) := ⟨_,reflected_step p leg,rfl⟩
    exact join (ih ut) one




end HanoiPolicy

/- A boundary configuration has a two-periodic prefix and five literal largest disks. -/
namespace HanoiShapes
open HanoiPolicy
open HanoiSubstitution (Config)
abbrev Shape := Fin 7 → Fin 4

def lit (code : ℕ) : Shape := fun j => Fin.ofNat 4 (code / 4 ^ j.val)

def place (d : ℕ) (i : Fin (8+d)) : Fin 7 :=
  if i.val < d+3 then ⟨i.val%2, by omega⟩ else ⟨2+(i.val-(d+3)),by omega⟩

def paint (d : ℕ) (s : Shape) : Config (8+d) := fun i => s (place d i)

def cut (parity : ℕ) (s : Shape) : Shape := fun j =>
  if j.val < 2 then s j else if j.val = 2 then s ⟨(parity+1)%2, by omega⟩
  else s ⟨j.val-1,by omega⟩

theorem restrict_paint (d : ℕ) (s : Shape) (i : Fin (8+d)) :
    paint (d+1) s i.castSucc = paint d (cut (d%2) s) i := by
  by_cases h : i.val < d+3
  · have h1 : i.val < (d+1)+3 := by omega
    simp [paint,place,cut,h,h1,Nat.mod_lt _ (by decide : 0 < 2)]
  · by_cases eq : i.val = d+3
    · have h1 : i.val < d+1+3 := by omega
      simp only [paint, place, Fin.val_castSucc, if_pos h1, if_neg h, cut]
      simp [eq]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · have h1 : ¬i.val < (d+1)+3 := by omega
      have h2 : ¬ 2+(i.val-(d+3)) < 2 := by omega
      have h3 : ¬ 2+(i.val-(d+3)) = 2 := by omega
      simp only [paint, place, Fin.val_castSucc, if_neg h, if_neg h1, cut, if_neg h2, if_neg h3]
      congr 1
      apply Fin.ext
      dsimp
      omega

theorem paint_attach (d : ℕ) (s : Shape) :
    paint (d+1) s = attach (paint d (cut (d%2) s)) (s 6) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    have key : place (d+1) (Fin.last (8+d)) = 6 := by
      apply Fin.ext
      unfold place
      split <;> simp_all <;> omega
    simp [paint,key,attach]
  | cast i => simpa [attach] using restrict_paint d s i

theorem rotated {d l : ℕ} {s t a b : Shape} (p : Fin 4)
    (hs : a = fun i => p+s i) (ht : b = fun i => p+t i)
    (h : Timed l (paint d s) (paint d t)) : Timed l (paint d a) (paint d b) := by
  subst a
  subst b
  exact rotate_timed p h

theorem reversed {d l : ℕ} {s t a b : Shape} (p : Fin 4)
    (hs : a = fun i => p-t i) (ht : b = fun i => p-s i)
    (h : Timed l (paint d s) (paint d t)) : Timed l (paint d a) (paint d b) := by
  subst a
  subst b
  exact reflect_timed p h

theorem stationary {d : ℕ} (s : Shape) : Timed 0 (paint d s) (paint d s) :=
  ⟨fun _ => paint d s,rfl,rfl,Fin.elim0⟩

theorem clear_shape {d : ℕ} {s : Shape} {p : Fin 4} (h : ∀ i, s i ≠ p ∧ s i ≠ p+1) :
    clear (paint d s) p := fun i => h (place d i)

end HanoiShapes

/- Fixed cyclic Hanoi policy, indexed by parity and the state number. -/
namespace HanoiPolicy

def rows0 : Array (Nat × List Nat) := #[
  (1,[0,15]),
  (2,[0,1,10]),
  (1,[2,7]),
  (2,[3,8,7]),
  (2,[3,4,9]),
  (1,[5,2]),
  (0,[6]),
  (0,[7]),
  (0,[3]),
  (0,[8]),
  (0,[2]),
  (2,[11,12,2]),
  (0,[4]),
  (0,[9]),
  (1,[6,2]),
  (1,[13,14]),
  (2,[0,16,14]),
  (2,[2,17,18]),
  (1,[7,2]),
  (2,[19,20,9]),
  (1,[5,3]),
  (1,[21,14]),
  (2,[3,8,22]),
  (2,[11,23,26]),
  (1,[6,3]),
  (0,[24]),
  (1,[3,25]),
  (2,[3,27,28]),
  (0,[29]),
  (3,[31,33,34,35]),
  (1,[32,7]),
  (1,[3,21]),
  (1,[14,6]),
  (1,[14,29])
]

def rows1 : Array (Nat × List Nat) := #[
  (2,[1,15,6]),
  (1,[2,10]),
  (0,[3]),
  (0,[4]),
  (0,[5]),
  (1,[4,6]),
  (2,[4,5,7]),
  (2,[8,9,7]),
  (1,[6,2]),
  (0,[7]),
  (0,[11]),
  (2,[8,12,13]),
  (1,[14,7]),
  (1,[7,4]),
  (0,[6]),
  (3,[16,20,21,22]),
  (1,[17,19]),
  (1,[10,18]),
  (1,[7,3]),
  (0,[8]),
  (0,[9]),
  (1,[6,4]),
  (1,[10,23]),
  (1,[24,25]),
  (2,[6,26,19]),
  (1,[6,3]),
  (0,[27]),
  (0,[20]),
  (0,[28]),
  (2,[4,20,28]),
  (1,[1,29]),
  (2,[1,30,10]),
  (2,[7,31,32]),
  (1,[18,7]),
  (1,[2,8]),
  (2,[7,31,33])
]

def baseRow : Array Nat := #[304,219,91,131,76,99,76,45,26,58,45,131,33,15,122,69,224,155,91,45,80,80,140,116,103,76,99,80,80,301,124,80,103,107]
def base (i : Nat) := baseRow.getD (i%36) 0
def rule (p i : Nat) : Nat × List Nat := (if p=0 then rows0 else rows1).getD (i%36) (0,[])
def cost (p i : Nat) := (rule p i).1
def children (p i : Nat) := (rule p i).2
def rootIndex (n : Nat) := if n%2=0 then 0 else 30

def aggregate (p i : Nat) (v : Nat → Nat) := cost p i + ((children p i).map v).sum
def length : Nat → Nat → Nat
  | 0 => base
  | k+1 => fun i => aggregate ((k+1)%2) i (length k)

end HanoiPolicy

namespace HanoiRules
open HanoiShapes HanoiPolicy

def ends0 : Array (ℕ × ℕ) := #[
  (0, 5461),
  (0, 12014),
  (4372, 11198),
  (4372, 15555),
  (4372, 12483),
  (1300, 6505),
  (1300, 3267),
  (1044, 3267),
  (276, 771),
  (5204, 6505),
  (276, 963),
  (5140, 13251),
  (5204, 5529),
  (68, 195),
  (5396, 11966),
  (1092, 6761),
  (0, 12222),
  (4372, 15038),
  (5140, 11966),
  (4116, 12483),
  (1300, 6569),
  (1108, 6761),
  (4372, 15083),
  (5140, 13116),
  (5396, 12030),
  (1108, 3843),
  (4372, 9577),
  (4372, 12540),
  (1300, 3324),
  (0, 15291),
  (1092, 5737),
  (4372, 9641),
  (4180, 11198),
  (4180, 11179)]

def ends1 : Array (ℕ × ℕ) := #[
  (0, 12014),
  (1092, 6745),
  (1092, 3891),
  (1092, 3123),
  (4420, 5721),
  (5188, 12014),
  (5188, 13107),
  (4164, 13107),
  (4420, 9625),
  (260, 819),
  (1284, 3315),
  (4164, 12339),
  (1348, 6553),
  (4356, 11246),
  (324, 819),
  (0, 15291),
  (1092, 5785),
  (4164, 9817),
  (4356, 10990),
  (68, 195),
  (5396, 5721),
  (4420, 11246),
  (4164, 11195),
  (1348, 6505),
  (4420, 15411),
  (4420, 10990),
  (1092, 3132),
  (4420, 5737),
  (324, 828),
  (5188, 13260),
  (0, 5461),
  (0, 12206),
  (4356, 15086),
  (1284, 6553),
  (1092, 6761),
  (4356, 15083)]

def ends (p i : ℕ) : ℕ × ℕ := (if p=0 then ends0 else ends1)[i]?.getD (0,0)
def source (p i : ℕ) : Shape := lit (ends p i).1
def target (p i : ℕ) : Shape := lit (ends p i).2
def Holds (p d : ℕ) (L : ℕ → ℕ) : Prop := ∀ i, i < (if p=0 then 34 else 36) →
  Timed (L i) (paint d (source p i)) (paint d (target p i))
def GateGoal (n len : ℕ) : Prop := ∃ (u : Fin n → Fin 4) (l r : ℕ),
  (∀ i, u i ≠ 0 ∧ u i ≠ 1) ∧ Timed l (fun _ => 0) u ∧ Timed r (fun _ => 0) (fun i => 1-u i) ∧ l+1+r=len
end HanoiRules

namespace HanoiRules
open HanoiShapes HanoiPolicy

private theorem row0_0 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 0 + ((children 0 0).map L).sum) (paint (d+1) (source 0 0)) (paint (d+1) (target 0 0)) := by
  have leg0 : Timed (L 0) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 0 (by decide))
  have leg1 : Timed (L 15) (paint d (lit 12014)) (paint d (lit 5461)) :=
    reversed 1 (by decide) (by decide) (ih 15 (by decide))
  have ha : cut (d%2) (source 0 0) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 0) = (lit 5461) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12014), (L 0))] (paint d (lit 5461)) (L 15) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 5461)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 5461)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 0) + ((L 15) + 0)) = ((L 0) + 0) + 1 + (L 15)
  omega

private theorem row0_1 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 1 + ((children 0 1).map L).sum) (paint (d+1) (source 0 1)) (paint (d+1) (target 0 1)) := by
  have leg0 : Timed (L 0) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 0 (by decide))
  have leg1 : Timed (L 1) (paint d (lit 12014)) (paint d (lit 12531)) :=
    rotated 2 (by decide) (by decide) (ih 1 (by decide))
  have leg2 : Timed (L 10) (paint d (lit 12531)) (paint d (lit 15278)) :=
    rotated 3 (by decide) (by decide) (ih 10 (by decide))
  have ha : cut (d%2) (source 0 1) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 1) = (lit 15278) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12014), (L 0)), (paint d (lit 12531), (L 1))] (paint d (lit 15278)) (L 10) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1, clear_shape (p := 1) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15278)) ((0 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (2 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 15278)) (2 : Fin 4))
  convert route using 1
  change 2 + ((L 0) + ((L 1) + ((L 10) + 0))) = ((L 0) + ((L 1) + 0)) + 2 + (L 10)
  omega

private theorem row0_2 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 2 + ((children 0 2).map L).sum) (paint (d+1) (source 0 2)) (paint (d+1) (target 0 2)) := by
  have leg0 : Timed (L 2) (paint d (lit 1092)) (paint d (lit 3891)) :=
    rotated 0 (by decide) (by decide) (ih 2 (by decide))
  have leg1 : Timed (L 7) (paint d (lit 3891)) (paint d (lit 12014)) :=
    rotated 3 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 0 2) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 2) = (lit 12014) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3891), (L 2))] (paint d (lit 12014)) (L 7) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12014)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 12014)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 2) + ((L 7) + 0)) = ((L 2) + 0) + 1 + (L 7)
  omega

private theorem row0_3 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 3 + ((children 0 3).map L).sum) (paint (d+1) (source 0 3)) (paint (d+1) (target 0 3)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have leg1 : Timed (L 8) (paint d (lit 3123)) (paint d (lit 4164)) :=
    rotated 3 (by decide) (by decide) (ih 8 (by decide))
  have leg2 : Timed (L 7) (paint d (lit 4164)) (paint d (lit 13107)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 0 3) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 3) = (lit 13107) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3123), (L 3)), (paint d (lit 4164), (L 8))] (paint d (lit 13107)) (L 7) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 13107)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 13107)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 3) + ((L 8) + ((L 7) + 0))) = ((L 3) + ((L 8) + 0)) + 2 + (L 7)
  omega

private theorem row0_4 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 4 + ((children 0 4).map L).sum) (paint (d+1) (source 0 4)) (paint (d+1) (target 0 4)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have leg1 : Timed (L 4) (paint d (lit 3123)) (paint d (lit 260)) :=
    rotated 3 (by decide) (by decide) (ih 4 (by decide))
  have leg2 : Timed (L 9) (paint d (lit 260)) (paint d (lit 819)) :=
    rotated 0 (by decide) (by decide) (ih 9 (by decide))
  have ha : cut (d%2) (source 0 4) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 4) = (lit 819) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3123), (L 3)), (paint d (lit 260), (L 4))] (paint d (lit 819)) (L 9) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 819)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 819)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 3) + ((L 4) + ((L 9) + 0))) = ((L 3) + ((L 4) + 0)) + 2 + (L 9)
  omega

private theorem row0_5 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 5 + ((children 0 5).map L).sum) (paint (d+1) (source 0 5)) (paint (d+1) (target 0 5)) := by
  have leg0 : Timed (L 5) (paint d (lit 5188)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 5 (by decide))
  have leg1 : Timed (L 2) (paint d (lit 12014)) (paint d (lit 9625)) :=
    rotated 2 (by decide) (by decide) (ih 2 (by decide))
  have ha : cut (d%2) (source 0 5) = (lit 5188) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 5) = (lit 9625) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5188)) [(paint d (lit 12014), (L 5))] (paint d (lit 9625)) (L 2) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 9625)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5188)) (0 : Fin 4)) (attach (paint d (lit 9625)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 5) + ((L 2) + 0)) = ((L 5) + 0) + 1 + (L 2)
  omega

private theorem row0_6 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 6 + ((children 0 6).map L).sum) (paint (d+1) (source 0 6)) (paint (d+1) (target 0 6)) := by
  have leg0 : Timed (L 6) (paint d (lit 5188)) (paint d (lit 13107)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have ha : cut (d%2) (source 0 6) = (lit 5188) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 6) = (lit 13107) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5188)) [] (paint d (lit 13107)) (L 6) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 13107)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5188)) (0 : Fin 4)) (attach (paint d (lit 13107)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 6) + 0) = (0) + 0 + (L 6)
  omega

private theorem row0_7 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 7 + ((children 0 7).map L).sum) (paint (d+1) (source 0 7)) (paint (d+1) (target 0 7)) := by
  have leg0 : Timed (L 7) (paint d (lit 4164)) (paint d (lit 13107)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 0 7) = (lit 4164) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 7) = (lit 13107) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4164)) [] (paint d (lit 13107)) (L 7) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 13107)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4164)) (0 : Fin 4)) (attach (paint d (lit 13107)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 7) + 0) = (0) + 0 + (L 7)
  omega

private theorem row0_8 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 8 + ((children 0 8).map L).sum) (paint (d+1) (source 0 8)) (paint (d+1) (target 0 8)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have ha : cut (d%2) (source 0 8) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 8) = (lit 3123) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 1092)) [] (paint d (lit 3123)) (L 3) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3123)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (0 : Fin 4)) (attach (paint d (lit 3123)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 3) + 0) = (0) + 0 + (L 3)
  omega

private theorem row0_9 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 9 + ((children 0 9).map L).sum) (paint (d+1) (source 0 9)) (paint (d+1) (target 0 9)) := by
  have leg0 : Timed (L 8) (paint d (lit 4420)) (paint d (lit 9625)) :=
    rotated 0 (by decide) (by decide) (ih 8 (by decide))
  have ha : cut (d%2) (source 0 9) = (lit 4420) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 9) = (lit 9625) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4420)) [] (paint d (lit 9625)) (L 8) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 9625)) ((1 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (0 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4420)) (1 : Fin 4)) (attach (paint d (lit 9625)) (1 : Fin 4))
  convert route using 1
  change 0 + ((L 8) + 0) = (0) + 0 + (L 8)
  omega

private theorem row0_10 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 10 + ((children 0 10).map L).sum) (paint (d+1) (source 0 10)) (paint (d+1) (target 0 10)) := by
  have leg0 : Timed (L 2) (paint d (lit 1092)) (paint d (lit 3891)) :=
    rotated 0 (by decide) (by decide) (ih 2 (by decide))
  have ha : cut (d%2) (source 0 10) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 10) = (lit 3891) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 1092)) [] (paint d (lit 3891)) (L 2) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3891)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (0 : Fin 4)) (attach (paint d (lit 3891)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 2) + 0) = (0) + 0 + (L 2)
  omega

private theorem row0_11 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 11 + ((children 0 11).map L).sum) (paint (d+1) (source 0 11)) (paint (d+1) (target 0 11)) := by
  have leg0 : Timed (L 11) (paint d (lit 4164)) (paint d (lit 12339)) :=
    rotated 0 (by decide) (by decide) (ih 11 (by decide))
  have leg1 : Timed (L 12) (paint d (lit 12339)) (paint d (lit 1092)) :=
    rotated 3 (by decide) (by decide) (ih 12 (by decide))
  have leg2 : Timed (L 2) (paint d (lit 1092)) (paint d (lit 3891)) :=
    rotated 0 (by decide) (by decide) (ih 2 (by decide))
  have ha : cut (d%2) (source 0 11) = (lit 4164) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 11) = (lit 3891) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4164)) [(paint d (lit 12339), (L 11)), (paint d (lit 1092), (L 12))] (paint d (lit 3891)) (L 2) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3891)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4164)) (1 : Fin 4)) (attach (paint d (lit 3891)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 11) + ((L 12) + ((L 2) + 0))) = ((L 11) + ((L 12) + 0)) + 2 + (L 2)
  omega

private theorem row0_12 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 12 + ((children 0 12).map L).sum) (paint (d+1) (source 0 12)) (paint (d+1) (target 0 12)) := by
  have leg0 : Timed (L 4) (paint d (lit 4420)) (paint d (lit 5721)) :=
    rotated 0 (by decide) (by decide) (ih 4 (by decide))
  have ha : cut (d%2) (source 0 12) = (lit 4420) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 12) = (lit 5721) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4420)) [] (paint d (lit 5721)) (L 4) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 5721)) ((1 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (0 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4420)) (1 : Fin 4)) (attach (paint d (lit 5721)) (1 : Fin 4))
  convert route using 1
  change 0 + ((L 4) + 0) = (0) + 0 + (L 4)
  omega

private theorem row0_13 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 13 + ((children 0 13).map L).sum) (paint (d+1) (source 0 13)) (paint (d+1) (target 0 13)) := by
  have leg0 : Timed (L 9) (paint d (lit 260)) (paint d (lit 819)) :=
    rotated 0 (by decide) (by decide) (ih 9 (by decide))
  have ha : cut (d%2) (source 0 13) = (lit 260) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 13) = (lit 819) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 260)) [] (paint d (lit 819)) (L 9) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 819)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 260)) (0 : Fin 4)) (attach (paint d (lit 819)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 9) + 0) = (0) + 0 + (L 9)
  omega

private theorem row0_14 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 14 + ((children 0 14).map L).sum) (paint (d+1) (source 0 14)) (paint (d+1) (target 0 14)) := by
  have leg0 : Timed (L 6) (paint d (lit 5188)) (paint d (lit 13107)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have leg1 : Timed (L 2) (paint d (lit 13107)) (paint d (lit 15086)) :=
    rotated 3 (by decide) (by decide) (ih 2 (by decide))
  have ha : cut (d%2) (source 0 14) = (lit 5188) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 14) = (lit 15086) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 5188)) [(paint d (lit 13107), (L 6))] (paint d (lit 15086)) (L 2) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15086)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5188)) (1 : Fin 4)) (attach (paint d (lit 15086)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 6) + ((L 2) + 0)) = ((L 6) + 0) + 1 + (L 2)
  omega

private theorem row0_15 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 15 + ((children 0 15).map L).sum) (paint (d+1) (source 0 15)) (paint (d+1) (target 0 15)) := by
  have leg0 : Timed (L 13) (paint d (lit 4356)) (paint d (lit 11246)) :=
    rotated 0 (by decide) (by decide) (ih 13 (by decide))
  have leg1 : Timed (L 14) (paint d (lit 11246)) (paint d (lit 10649)) :=
    rotated 2 (by decide) (by decide) (ih 14 (by decide))
  have ha : cut (d%2) (source 0 15) = (lit 4356) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 15) = (lit 10649) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4356)) [(paint d (lit 11246), (L 13))] (paint d (lit 10649)) (L 14) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 10649)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4356)) (0 : Fin 4)) (attach (paint d (lit 10649)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 13) + ((L 14) + 0)) = ((L 13) + 0) + 1 + (L 14)
  omega

private theorem row0_16 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 16 + ((children 0 16).map L).sum) (paint (d+1) (source 0 16)) (paint (d+1) (target 0 16)) := by
  have leg0 : Timed (L 0) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 0 (by decide))
  have leg1 : Timed (L 16) (paint d (lit 12014)) (paint d (lit 15411)) :=
    rotated 2 (by decide) (by decide) (ih 16 (by decide))
  have leg2 : Timed (L 14) (paint d (lit 15411)) (paint d (lit 16110)) :=
    rotated 3 (by decide) (by decide) (ih 14 (by decide))
  have ha : cut (d%2) (source 0 16) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 16) = (lit 16110) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12014), (L 0)), (paint d (lit 15411), (L 16))] (paint d (lit 16110)) (L 14) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1, clear_shape (p := 1) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 16110)) ((0 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (2 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 16110)) (2 : Fin 4))
  convert route using 1
  change 2 + ((L 0) + ((L 16) + ((L 14) + 0))) = ((L 0) + ((L 16) + 0)) + 2 + (L 14)
  omega

private theorem row0_17 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 17 + ((children 0 17).map L).sum) (paint (d+1) (source 0 17)) (paint (d+1) (target 0 17)) := by
  have leg0 : Timed (L 2) (paint d (lit 1092)) (paint d (lit 3891)) :=
    rotated 0 (by decide) (by decide) (ih 2 (by decide))
  have leg1 : Timed (L 17) (paint d (lit 3891)) (paint d (lit 4356)) :=
    rotated 3 (by decide) (by decide) (ih 17 (by decide))
  have leg2 : Timed (L 18) (paint d (lit 4356)) (paint d (lit 10990)) :=
    rotated 0 (by decide) (by decide) (ih 18 (by decide))
  have ha : cut (d%2) (source 0 17) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 17) = (lit 10990) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3891), (L 2)), (paint d (lit 4356), (L 17))] (paint d (lit 10990)) (L 18) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 10990)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 10990)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 2) + ((L 17) + ((L 18) + 0))) = ((L 2) + ((L 17) + 0)) + 2 + (L 18)
  omega

private theorem row0_18 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 18 + ((children 0 18).map L).sum) (paint (d+1) (source 0 18)) (paint (d+1) (target 0 18)) := by
  have leg0 : Timed (L 7) (paint d (lit 4164)) (paint d (lit 13107)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have leg1 : Timed (L 2) (paint d (lit 13107)) (paint d (lit 15086)) :=
    rotated 3 (by decide) (by decide) (ih 2 (by decide))
  have ha : cut (d%2) (source 0 18) = (lit 4164) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 18) = (lit 15086) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4164)) [(paint d (lit 13107), (L 7))] (paint d (lit 15086)) (L 2) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15086)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4164)) (1 : Fin 4)) (attach (paint d (lit 15086)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 7) + ((L 2) + 0)) = ((L 7) + 0) + 1 + (L 2)
  omega

private theorem row0_19 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 19 + ((children 0 19).map L).sum) (paint (d+1) (source 0 19)) (paint (d+1) (target 0 19)) := by
  have leg0 : Timed (L 19) (paint d (lit 68)) (paint d (lit 195)) :=
    rotated 0 (by decide) (by decide) (ih 19 (by decide))
  have leg1 : Timed (L 20) (paint d (lit 195)) (paint d (lit 260)) :=
    rotated 3 (by decide) (by decide) (ih 20 (by decide))
  have leg2 : Timed (L 9) (paint d (lit 260)) (paint d (lit 819)) :=
    rotated 0 (by decide) (by decide) (ih 9 (by decide))
  have ha : cut (d%2) (source 0 19) = (lit 68) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 19) = (lit 819) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 68)) [(paint d (lit 195), (L 19)), (paint d (lit 260), (L 20))] (paint d (lit 819)) (L 9) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 819)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 68)) (1 : Fin 4)) (attach (paint d (lit 819)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 19) + ((L 20) + ((L 9) + 0))) = ((L 19) + ((L 20) + 0)) + 2 + (L 9)
  omega

private theorem row0_20 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 20 + ((children 0 20).map L).sum) (paint (d+1) (source 0 20)) (paint (d+1) (target 0 20)) := by
  have leg0 : Timed (L 5) (paint d (lit 5188)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 5 (by decide))
  have leg1 : Timed (L 3) (paint d (lit 12014)) (paint d (lit 9881)) :=
    rotated 2 (by decide) (by decide) (ih 3 (by decide))
  have ha : cut (d%2) (source 0 20) = (lit 5188) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 20) = (lit 9881) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5188)) [(paint d (lit 12014), (L 5))] (paint d (lit 9881)) (L 3) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 9881)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5188)) (0 : Fin 4)) (attach (paint d (lit 9881)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 5) + ((L 3) + 0)) = ((L 5) + 0) + 1 + (L 3)
  omega

private theorem row0_21 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 21 + ((children 0 21).map L).sum) (paint (d+1) (source 0 21)) (paint (d+1) (target 0 21)) := by
  have leg0 : Timed (L 21) (paint d (lit 4420)) (paint d (lit 11246)) :=
    rotated 0 (by decide) (by decide) (ih 21 (by decide))
  have leg1 : Timed (L 14) (paint d (lit 11246)) (paint d (lit 10649)) :=
    rotated 2 (by decide) (by decide) (ih 14 (by decide))
  have ha : cut (d%2) (source 0 21) = (lit 4420) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 21) = (lit 10649) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4420)) [(paint d (lit 11246), (L 21))] (paint d (lit 10649)) (L 14) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 10649)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4420)) (0 : Fin 4)) (attach (paint d (lit 10649)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 21) + ((L 14) + 0)) = ((L 21) + 0) + 1 + (L 14)
  omega

private theorem row0_22 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 22 + ((children 0 22).map L).sum) (paint (d+1) (source 0 22)) (paint (d+1) (target 0 22)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have leg1 : Timed (L 8) (paint d (lit 3123)) (paint d (lit 4164)) :=
    rotated 3 (by decide) (by decide) (ih 8 (by decide))
  have leg2 : Timed (L 22) (paint d (lit 4164)) (paint d (lit 11195)) :=
    rotated 0 (by decide) (by decide) (ih 22 (by decide))
  have ha : cut (d%2) (source 0 22) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 22) = (lit 11195) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3123), (L 3)), (paint d (lit 4164), (L 8))] (paint d (lit 11195)) (L 22) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 11195)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 11195)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 3) + ((L 8) + ((L 22) + 0))) = ((L 3) + ((L 8) + 0)) + 2 + (L 22)
  omega

private theorem row0_23 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 23 + ((children 0 23).map L).sum) (paint (d+1) (source 0 23)) (paint (d+1) (target 0 23)) := by
  have leg0 : Timed (L 11) (paint d (lit 4164)) (paint d (lit 12339)) :=
    rotated 0 (by decide) (by decide) (ih 11 (by decide))
  have leg1 : Timed (L 23) (paint d (lit 12339)) (paint d (lit 1044)) :=
    rotated 3 (by decide) (by decide) (ih 23 (by decide))
  have leg2 : Timed (L 26) (paint d (lit 1044)) (paint d (lit 3276)) :=
    reversed 0 (by decide) (by decide) (ih 26 (by decide))
  have ha : cut (d%2) (source 0 23) = (lit 4164) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 23) = (lit 3276) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4164)) [(paint d (lit 12339), (L 11)), (paint d (lit 1044), (L 23))] (paint d (lit 3276)) (L 26) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3276)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4164)) (1 : Fin 4)) (attach (paint d (lit 3276)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 11) + ((L 23) + ((L 26) + 0))) = ((L 11) + ((L 23) + 0)) + 2 + (L 26)
  omega

private theorem row0_24 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 24 + ((children 0 24).map L).sum) (paint (d+1) (source 0 24)) (paint (d+1) (target 0 24)) := by
  have leg0 : Timed (L 6) (paint d (lit 5188)) (paint d (lit 13107)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have leg1 : Timed (L 3) (paint d (lit 13107)) (paint d (lit 15342)) :=
    rotated 3 (by decide) (by decide) (ih 3 (by decide))
  have ha : cut (d%2) (source 0 24) = (lit 5188) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 24) = (lit 15342) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 5188)) [(paint d (lit 13107), (L 6))] (paint d (lit 15342)) (L 3) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15342)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5188)) (1 : Fin 4)) (attach (paint d (lit 15342)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 6) + ((L 3) + 0)) = ((L 6) + 0) + 1 + (L 3)
  omega

private theorem row0_25 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 25 + ((children 0 25).map L).sum) (paint (d+1) (source 0 25)) (paint (d+1) (target 0 25)) := by
  have leg0 : Timed (L 24) (paint d (lit 4420)) (paint d (lit 15411)) :=
    rotated 0 (by decide) (by decide) (ih 24 (by decide))
  have ha : cut (d%2) (source 0 25) = (lit 4420) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 25) = (lit 15411) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4420)) [] (paint d (lit 15411)) (L 24) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15411)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4420)) (0 : Fin 4)) (attach (paint d (lit 15411)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 24) + 0) = (0) + 0 + (L 24)
  omega

private theorem row0_26 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 26 + ((children 0 26).map L).sum) (paint (d+1) (source 0 26)) (paint (d+1) (target 0 26)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have leg1 : Timed (L 25) (paint d (lit 3123)) (paint d (lit 5529)) :=
    rotated 3 (by decide) (by decide) (ih 25 (by decide))
  have ha : cut (d%2) (source 0 26) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 26) = (lit 5529) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3123), (L 3))] (paint d (lit 5529)) (L 25) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 5529)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 5529)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 3) + ((L 25) + 0)) = ((L 3) + 0) + 1 + (L 25)
  omega

private theorem row0_27 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 27 + ((children 0 27).map L).sum) (paint (d+1) (source 0 27)) (paint (d+1) (target 0 27)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have leg1 : Timed (L 27) (paint d (lit 3123)) (paint d (lit 276)) :=
    rotated 3 (by decide) (by decide) (ih 27 (by decide))
  have leg2 : Timed (L 28) (paint d (lit 276)) (paint d (lit 972)) :=
    reversed 0 (by decide) (by decide) (ih 28 (by decide))
  have ha : cut (d%2) (source 0 27) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 27) = (lit 972) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3123), (L 3)), (paint d (lit 276), (L 27))] (paint d (lit 972)) (L 28) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 972)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 972)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 3) + ((L 27) + ((L 28) + 0))) = ((L 3) + ((L 27) + 0)) + 2 + (L 28)
  omega

private theorem row0_28 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 28 + ((children 0 28).map L).sum) (paint (d+1) (source 0 28)) (paint (d+1) (target 0 28)) := by
  have leg0 : Timed (L 29) (paint d (lit 5188)) (paint d (lit 13260)) :=
    rotated 0 (by decide) (by decide) (ih 29 (by decide))
  have ha : cut (d%2) (source 0 28) = (lit 5188) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 28) = (lit 13260) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5188)) [] (paint d (lit 13260)) (L 29) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 13260)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5188)) (0 : Fin 4)) (attach (paint d (lit 13260)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 29) + 0) = (0) + 0 + (L 29)
  omega

private theorem row0_29 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 29 + ((children 0 29).map L).sum) (paint (d+1) (source 0 29)) (paint (d+1) (target 0 29)) := by
  have leg0 : Timed (L 31) (paint d (lit 0)) (paint d (lit 12206)) :=
    rotated 0 (by decide) (by decide) (ih 31 (by decide))
  have leg1 : Timed (L 33) (paint d (lit 12206)) (paint d (lit 13107)) :=
    rotated 2 (by decide) (by decide) (ih 33 (by decide))
  have leg2 : Timed (L 34) (paint d (lit 13107)) (paint d (lit 1300)) :=
    rotated 3 (by decide) (by decide) (ih 34 (by decide))
  have leg3 : Timed (L 35) (paint d (lit 1300)) (paint d (lit 12027)) :=
    reversed 3 (by decide) (by decide) (ih 35 (by decide))
  have ha : cut (d%2) (source 0 29) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 29) = (lit 12027) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12206), (L 31)), (paint d (lit 13107), (L 33)), (paint d (lit 1300), (L 34))] (paint d (lit 12027)) (L 35) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1, clear_shape (p := 1) (by decide), leg2, clear_shape (p := 2) (by decide), leg3⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12027)) ((0 : Fin 4) + (3 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (3 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 12027)) (3 : Fin 4))
  convert route using 1
  change 3 + ((L 31) + ((L 33) + ((L 34) + ((L 35) + 0)))) = ((L 31) + ((L 33) + ((L 34) + 0))) + 3 + (L 35)
  omega

private theorem row0_30 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 30 + ((children 0 30).map L).sum) (paint (d+1) (source 0 30)) (paint (d+1) (target 0 30)) := by
  have leg0 : Timed (L 32) (paint d (lit 4356)) (paint d (lit 15086)) :=
    rotated 0 (by decide) (by decide) (ih 32 (by decide))
  have leg1 : Timed (L 7) (paint d (lit 15086)) (paint d (lit 6553)) :=
    rotated 2 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 0 30) = (lit 4356) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 30) = (lit 6553) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4356)) [(paint d (lit 15086), (L 32))] (paint d (lit 6553)) (L 7) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 6553)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4356)) (0 : Fin 4)) (attach (paint d (lit 6553)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 32) + ((L 7) + 0)) = ((L 32) + 0) + 1 + (L 7)
  omega

private theorem row0_31 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 31 + ((children 0 31).map L).sum) (paint (d+1) (source 0 31)) (paint (d+1) (target 0 31)) := by
  have leg0 : Timed (L 3) (paint d (lit 1092)) (paint d (lit 3123)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have leg1 : Timed (L 21) (paint d (lit 3123)) (paint d (lit 5785)) :=
    rotated 3 (by decide) (by decide) (ih 21 (by decide))
  have ha : cut (d%2) (source 0 31) = (lit 1092) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 31) = (lit 5785) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1092)) [(paint d (lit 3123), (L 3))] (paint d (lit 5785)) (L 21) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 5785)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1092)) (1 : Fin 4)) (attach (paint d (lit 5785)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 3) + ((L 21) + 0)) = ((L 3) + 0) + 1 + (L 21)
  omega

private theorem row0_32 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 32 + ((children 0 32).map L).sum) (paint (d+1) (source 0 32)) (paint (d+1) (target 0 32)) := by
  have leg0 : Timed (L 14) (paint d (lit 324)) (paint d (lit 819)) :=
    rotated 0 (by decide) (by decide) (ih 14 (by decide))
  have leg1 : Timed (L 6) (paint d (lit 819)) (paint d (lit 12014)) :=
    rotated 3 (by decide) (by decide) (ih 6 (by decide))
  have ha : cut (d%2) (source 0 32) = (lit 324) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 32) = (lit 12014) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 324)) [(paint d (lit 819), (L 14))] (paint d (lit 12014)) (L 6) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12014)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 324)) (1 : Fin 4)) (attach (paint d (lit 12014)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 14) + ((L 6) + 0)) = ((L 14) + 0) + 1 + (L 6)
  omega

private theorem row0_33 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    Timed (cost 0 33 + ((children 0 33).map L).sum) (paint (d+1) (source 0 33)) (paint (d+1) (target 0 33)) := by
  have leg0 : Timed (L 14) (paint d (lit 324)) (paint d (lit 819)) :=
    rotated 0 (by decide) (by decide) (ih 14 (by decide))
  have leg1 : Timed (L 29) (paint d (lit 819)) (paint d (lit 11963)) :=
    rotated 3 (by decide) (by decide) (ih 29 (by decide))
  have ha : cut (d%2) (source 0 33) = (lit 324) := by rw [hp]; decide
  have hb : cut (d%2) (target 0 33) = (lit 11963) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 324)) [(paint d (lit 819), (L 14))] (paint d (lit 11963)) (L 29) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 11963)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 324)) (1 : Fin 4)) (attach (paint d (lit 11963)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 14) + ((L 29) + 0)) = ((L 14) + 0) + 1 + (L 29)
  omega

private theorem row1_0 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 0 + ((children 1 0).map L).sum) (paint (d+1) (source 1 0)) (paint (d+1) (target 1 0)) := by
  have leg0 : Timed (L 1) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 1 (by decide))
  have leg1 : Timed (L 15) (paint d (lit 12014)) (paint d (lit 12483)) :=
    rotated 2 (by decide) (by decide) (ih 15 (by decide))
  have leg2 : Timed (L 6) (paint d (lit 12483)) (paint d (lit 15294)) :=
    rotated 3 (by decide) (by decide) (ih 6 (by decide))
  have ha : cut (d%2) (source 1 0) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 0) = (lit 15294) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12014), (L 1)), (paint d (lit 12483), (L 15))] (paint d (lit 15294)) (L 6) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1, clear_shape (p := 1) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15294)) ((0 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (2 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 15294)) (2 : Fin 4))
  convert route using 1
  change 2 + ((L 1) + ((L 15) + ((L 6) + 0))) = ((L 1) + ((L 15) + 0)) + 2 + (L 6)
  omega

private theorem row1_1 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 1 + ((children 1 1).map L).sum) (paint (d+1) (source 1 1)) (paint (d+1) (target 1 1)) := by
  have leg0 : Timed (L 2) (paint d (lit 4372)) (paint d (lit 11198)) :=
    rotated 0 (by decide) (by decide) (ih 2 (by decide))
  have leg1 : Timed (L 10) (paint d (lit 11198)) (paint d (lit 10601)) :=
    rotated 2 (by decide) (by decide) (ih 10 (by decide))
  have ha : cut (d%2) (source 1 1) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 1) = (lit 10601) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4372)) [(paint d (lit 11198), (L 2))] (paint d (lit 10601)) (L 10) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 10601)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (0 : Fin 4)) (attach (paint d (lit 10601)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 2) + ((L 10) + 0)) = ((L 2) + 0) + 1 + (L 10)
  omega

private theorem row1_2 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 2 + ((children 1 2).map L).sum) (paint (d+1) (source 1 2)) (paint (d+1) (target 1 2)) := by
  have leg0 : Timed (L 3) (paint d (lit 4372)) (paint d (lit 15555)) :=
    rotated 0 (by decide) (by decide) (ih 3 (by decide))
  have ha : cut (d%2) (source 1 2) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 2) = (lit 15555) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4372)) [] (paint d (lit 15555)) (L 3) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15555)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (0 : Fin 4)) (attach (paint d (lit 15555)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 3) + 0) = (0) + 0 + (L 3)
  omega

private theorem row1_3 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 3 + ((children 1 3).map L).sum) (paint (d+1) (source 1 3)) (paint (d+1) (target 1 3)) := by
  have leg0 : Timed (L 4) (paint d (lit 4372)) (paint d (lit 12483)) :=
    rotated 0 (by decide) (by decide) (ih 4 (by decide))
  have ha : cut (d%2) (source 1 3) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 3) = (lit 12483) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4372)) [] (paint d (lit 12483)) (L 4) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12483)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (0 : Fin 4)) (attach (paint d (lit 12483)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 4) + 0) = (0) + 0 + (L 4)
  omega

private theorem row1_4 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 4 + ((children 1 4).map L).sum) (paint (d+1) (source 1 4)) (paint (d+1) (target 1 4)) := by
  have leg0 : Timed (L 5) (paint d (lit 1300)) (paint d (lit 6505)) :=
    rotated 0 (by decide) (by decide) (ih 5 (by decide))
  have ha : cut (d%2) (source 1 4) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 4) = (lit 6505) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1300)) [] (paint d (lit 6505)) (L 5) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 6505)) ((1 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (0 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (1 : Fin 4)) (attach (paint d (lit 6505)) (1 : Fin 4))
  convert route using 1
  change 0 + ((L 5) + 0) = (0) + 0 + (L 5)
  omega

private theorem row1_5 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 5 + ((children 1 5).map L).sum) (paint (d+1) (source 1 5)) (paint (d+1) (target 1 5)) := by
  have leg0 : Timed (L 4) (paint d (lit 4372)) (paint d (lit 12483)) :=
    rotated 0 (by decide) (by decide) (ih 4 (by decide))
  have leg1 : Timed (L 6) (paint d (lit 12483)) (paint d (lit 15294)) :=
    rotated 3 (by decide) (by decide) (ih 6 (by decide))
  have ha : cut (d%2) (source 1 5) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 5) = (lit 15294) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4372)) [(paint d (lit 12483), (L 4))] (paint d (lit 15294)) (L 6) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 15294)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (1 : Fin 4)) (attach (paint d (lit 15294)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 4) + ((L 6) + 0)) = ((L 4) + 0) + 1 + (L 6)
  omega

private theorem row1_6 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 6 + ((children 1 6).map L).sum) (paint (d+1) (source 1 6)) (paint (d+1) (target 1 6)) := by
  have leg0 : Timed (L 4) (paint d (lit 4372)) (paint d (lit 12483)) :=
    rotated 0 (by decide) (by decide) (ih 4 (by decide))
  have leg1 : Timed (L 5) (paint d (lit 12483)) (paint d (lit 1044)) :=
    rotated 3 (by decide) (by decide) (ih 5 (by decide))
  have leg2 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 1 6) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 6) = (lit 3267) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4372)) [(paint d (lit 12483), (L 4)), (paint d (lit 1044), (L 5))] (paint d (lit 3267)) (L 7) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3267)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (1 : Fin 4)) (attach (paint d (lit 3267)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 4) + ((L 5) + ((L 7) + 0))) = ((L 4) + ((L 5) + 0)) + 2 + (L 7)
  omega

private theorem row1_7 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 7 + ((children 1 7).map L).sum) (paint (d+1) (source 1 7)) (paint (d+1) (target 1 7)) := by
  have leg0 : Timed (L 8) (paint d (lit 276)) (paint d (lit 771)) :=
    rotated 0 (by decide) (by decide) (ih 8 (by decide))
  have leg1 : Timed (L 9) (paint d (lit 771)) (paint d (lit 1044)) :=
    rotated 3 (by decide) (by decide) (ih 9 (by decide))
  have leg2 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 1 7) = (lit 276) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 7) = (lit 3267) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 276)) [(paint d (lit 771), (L 8)), (paint d (lit 1044), (L 9))] (paint d (lit 3267)) (L 7) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3267)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 276)) (1 : Fin 4)) (attach (paint d (lit 3267)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 8) + ((L 9) + ((L 7) + 0))) = ((L 8) + ((L 9) + 0)) + 2 + (L 7)
  omega

private theorem row1_8 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 8 + ((children 1 8).map L).sum) (paint (d+1) (source 1 8)) (paint (d+1) (target 1 8)) := by
  have leg0 : Timed (L 6) (paint d (lit 1300)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have leg1 : Timed (L 2) (paint d (lit 3267)) (paint d (lit 5737)) :=
    rotated 3 (by decide) (by decide) (ih 2 (by decide))
  have ha : cut (d%2) (source 1 8) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 8) = (lit 5737) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1300)) [(paint d (lit 3267), (L 6))] (paint d (lit 5737)) (L 2) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 5737)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (1 : Fin 4)) (attach (paint d (lit 5737)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 6) + ((L 2) + 0)) = ((L 6) + 0) + 1 + (L 2)
  omega

private theorem row1_9 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 9 + ((children 1 9).map L).sum) (paint (d+1) (source 1 9)) (paint (d+1) (target 1 9)) := by
  have leg0 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 1 9) = (lit 1044) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 9) = (lit 3267) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 1044)) [] (paint d (lit 3267)) (L 7) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3267)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1044)) (0 : Fin 4)) (attach (paint d (lit 3267)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 7) + 0) = (0) + 0 + (L 7)
  omega

private theorem row1_10 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 10 + ((children 1 10).map L).sum) (paint (d+1) (source 1 10)) (paint (d+1) (target 1 10)) := by
  have leg0 : Timed (L 11) (paint d (lit 5140)) (paint d (lit 13251)) :=
    rotated 0 (by decide) (by decide) (ih 11 (by decide))
  have ha : cut (d%2) (source 1 10) = (lit 5140) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 10) = (lit 13251) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5140)) [] (paint d (lit 13251)) (L 11) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 13251)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5140)) (0 : Fin 4)) (attach (paint d (lit 13251)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 11) + 0) = (0) + 0 + (L 11)
  omega

private theorem row1_11 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 11 + ((children 1 11).map L).sum) (paint (d+1) (source 1 11)) (paint (d+1) (target 1 11)) := by
  have leg0 : Timed (L 8) (paint d (lit 276)) (paint d (lit 771)) :=
    rotated 0 (by decide) (by decide) (ih 8 (by decide))
  have leg1 : Timed (L 12) (paint d (lit 771)) (paint d (lit 68)) :=
    rotated 3 (by decide) (by decide) (ih 12 (by decide))
  have leg2 : Timed (L 13) (paint d (lit 68)) (paint d (lit 195)) :=
    rotated 0 (by decide) (by decide) (ih 13 (by decide))
  have ha : cut (d%2) (source 1 11) = (lit 276) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 11) = (lit 195) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 276)) [(paint d (lit 771), (L 8)), (paint d (lit 68), (L 12))] (paint d (lit 195)) (L 13) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 195)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 276)) (1 : Fin 4)) (attach (paint d (lit 195)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 8) + ((L 12) + ((L 13) + 0))) = ((L 8) + ((L 12) + 0)) + 2 + (L 13)
  omega

private theorem row1_12 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 12 + ((children 1 12).map L).sum) (paint (d+1) (source 1 12)) (paint (d+1) (target 1 12)) := by
  have leg0 : Timed (L 14) (paint d (lit 5396)) (paint d (lit 11966)) :=
    rotated 0 (by decide) (by decide) (ih 14 (by decide))
  have leg1 : Timed (L 7) (paint d (lit 11966)) (paint d (lit 9833)) :=
    rotated 2 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 1 12) = (lit 5396) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 12) = (lit 9833) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5396)) [(paint d (lit 11966), (L 14))] (paint d (lit 9833)) (L 7) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 9833)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5396)) (0 : Fin 4)) (attach (paint d (lit 9833)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 14) + ((L 7) + 0)) = ((L 14) + 0) + 1 + (L 7)
  omega

private theorem row1_13 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 13 + ((children 1 13).map L).sum) (paint (d+1) (source 1 13)) (paint (d+1) (target 1 13)) := by
  have leg0 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have leg1 : Timed (L 4) (paint d (lit 3267)) (paint d (lit 12222)) :=
    rotated 3 (by decide) (by decide) (ih 4 (by decide))
  have ha : cut (d%2) (source 1 13) = (lit 1044) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 13) = (lit 12222) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1044)) [(paint d (lit 3267), (L 7))] (paint d (lit 12222)) (L 4) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12222)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1044)) (1 : Fin 4)) (attach (paint d (lit 12222)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 7) + ((L 4) + 0)) = ((L 7) + 0) + 1 + (L 4)
  omega

private theorem row1_14 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 14 + ((children 1 14).map L).sum) (paint (d+1) (source 1 14)) (paint (d+1) (target 1 14)) := by
  have leg0 : Timed (L 6) (paint d (lit 1300)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have ha : cut (d%2) (source 1 14) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 14) = (lit 3267) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 1300)) [] (paint d (lit 3267)) (L 6) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3267)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (0 : Fin 4)) (attach (paint d (lit 3267)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 6) + 0) = (0) + 0 + (L 6)
  omega

private theorem row1_15 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 15 + ((children 1 15).map L).sum) (paint (d+1) (source 1 15)) (paint (d+1) (target 1 15)) := by
  have leg0 : Timed (L 16) (paint d (lit 0)) (paint d (lit 12222)) :=
    rotated 0 (by decide) (by decide) (ih 16 (by decide))
  have leg1 : Timed (L 20) (paint d (lit 12222)) (paint d (lit 13059)) :=
    rotated 2 (by decide) (by decide) (ih 20 (by decide))
  have leg2 : Timed (L 21) (paint d (lit 13059)) (paint d (lit 1300)) :=
    rotated 3 (by decide) (by decide) (ih 21 (by decide))
  have leg3 : Timed (L 22) (paint d (lit 1300)) (paint d (lit 12011)) :=
    reversed 3 (by decide) (by decide) (ih 22 (by decide))
  have ha : cut (d%2) (source 1 15) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 15) = (lit 12011) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12222), (L 16)), (paint d (lit 13059), (L 20)), (paint d (lit 1300), (L 21))] (paint d (lit 12011)) (L 22) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1, clear_shape (p := 1) (by decide), leg2, clear_shape (p := 2) (by decide), leg3⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12011)) ((0 : Fin 4) + (3 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (3 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 12011)) (3 : Fin 4))
  convert route using 1
  change 3 + ((L 16) + ((L 20) + ((L 21) + ((L 22) + 0)))) = ((L 16) + ((L 20) + ((L 21) + 0))) + 3 + (L 22)
  omega

private theorem row1_16 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 16 + ((children 1 16).map L).sum) (paint (d+1) (source 1 16)) (paint (d+1) (target 1 16)) := by
  have leg0 : Timed (L 17) (paint d (lit 4372)) (paint d (lit 15038)) :=
    rotated 0 (by decide) (by decide) (ih 17 (by decide))
  have leg1 : Timed (L 19) (paint d (lit 15038)) (paint d (lit 6761)) :=
    rotated 2 (by decide) (by decide) (ih 19 (by decide))
  have ha : cut (d%2) (source 1 16) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 16) = (lit 6761) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4372)) [(paint d (lit 15038), (L 17))] (paint d (lit 6761)) (L 19) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 6761)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (0 : Fin 4)) (attach (paint d (lit 6761)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 17) + ((L 19) + 0)) = ((L 17) + 0) + 1 + (L 19)
  omega

private theorem row1_17 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 17 + ((children 1 17).map L).sum) (paint (d+1) (source 1 17)) (paint (d+1) (target 1 17)) := by
  have leg0 : Timed (L 10) (paint d (lit 276)) (paint d (lit 963)) :=
    rotated 0 (by decide) (by decide) (ih 10 (by decide))
  have leg1 : Timed (L 18) (paint d (lit 963)) (paint d (lit 6505)) :=
    rotated 3 (by decide) (by decide) (ih 18 (by decide))
  have ha : cut (d%2) (source 1 17) = (lit 276) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 17) = (lit 6505) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 276)) [(paint d (lit 963), (L 10))] (paint d (lit 6505)) (L 18) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 6505)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 276)) (1 : Fin 4)) (attach (paint d (lit 6505)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 10) + ((L 18) + 0)) = ((L 10) + 0) + 1 + (L 18)
  omega

private theorem row1_18 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 18 + ((children 1 18).map L).sum) (paint (d+1) (source 1 18)) (paint (d+1) (target 1 18)) := by
  have leg0 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have leg1 : Timed (L 3) (paint d (lit 3267)) (paint d (lit 11198)) :=
    rotated 3 (by decide) (by decide) (ih 3 (by decide))
  have ha : cut (d%2) (source 1 18) = (lit 1044) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 18) = (lit 11198) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1044)) [(paint d (lit 3267), (L 7))] (paint d (lit 11198)) (L 3) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 11198)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1044)) (1 : Fin 4)) (attach (paint d (lit 11198)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 7) + ((L 3) + 0)) = ((L 7) + 0) + 1 + (L 3)
  omega

private theorem row1_19 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 19 + ((children 1 19).map L).sum) (paint (d+1) (source 1 19)) (paint (d+1) (target 1 19)) := by
  have leg0 : Timed (L 8) (paint d (lit 276)) (paint d (lit 771)) :=
    rotated 0 (by decide) (by decide) (ih 8 (by decide))
  have ha : cut (d%2) (source 1 19) = (lit 276) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 19) = (lit 771) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 276)) [] (paint d (lit 771)) (L 8) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 771)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 276)) (0 : Fin 4)) (attach (paint d (lit 771)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 8) + 0) = (0) + 0 + (L 8)
  omega

private theorem row1_20 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 20 + ((children 1 20).map L).sum) (paint (d+1) (source 1 20)) (paint (d+1) (target 1 20)) := by
  have leg0 : Timed (L 9) (paint d (lit 5204)) (paint d (lit 6505)) :=
    rotated 0 (by decide) (by decide) (ih 9 (by decide))
  have ha : cut (d%2) (source 1 20) = (lit 5204) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 20) = (lit 6505) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 5204)) [] (paint d (lit 6505)) (L 9) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 6505)) ((1 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (0 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5204)) (1 : Fin 4)) (attach (paint d (lit 6505)) (1 : Fin 4))
  convert route using 1
  change 0 + ((L 9) + 0) = (0) + 0 + (L 9)
  omega

private theorem row1_21 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 21 + ((children 1 21).map L).sum) (paint (d+1) (source 1 21)) (paint (d+1) (target 1 21)) := by
  have leg0 : Timed (L 6) (paint d (lit 1300)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have leg1 : Timed (L 4) (paint d (lit 3267)) (paint d (lit 12222)) :=
    rotated 3 (by decide) (by decide) (ih 4 (by decide))
  have ha : cut (d%2) (source 1 21) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 21) = (lit 12222) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1300)) [(paint d (lit 3267), (L 6))] (paint d (lit 12222)) (L 4) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12222)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (1 : Fin 4)) (attach (paint d (lit 12222)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 6) + ((L 4) + 0)) = ((L 6) + 0) + 1 + (L 4)
  omega

private theorem row1_22 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 22 + ((children 1 22).map L).sum) (paint (d+1) (source 1 22)) (paint (d+1) (target 1 22)) := by
  have leg0 : Timed (L 10) (paint d (lit 276)) (paint d (lit 963)) :=
    rotated 0 (by decide) (by decide) (ih 10 (by decide))
  have leg1 : Timed (L 23) (paint d (lit 963)) (paint d (lit 12011)) :=
    rotated 3 (by decide) (by decide) (ih 23 (by decide))
  have ha : cut (d%2) (source 1 22) = (lit 276) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 22) = (lit 12011) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 276)) [(paint d (lit 963), (L 10))] (paint d (lit 12011)) (L 23) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12011)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 276)) (1 : Fin 4)) (attach (paint d (lit 12011)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 10) + ((L 23) + 0)) = ((L 10) + 0) + 1 + (L 23)
  omega

private theorem row1_23 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 23 + ((children 1 23).map L).sum) (paint (d+1) (source 1 23)) (paint (d+1) (target 1 23)) := by
  have leg0 : Timed (L 24) (paint d (lit 5396)) (paint d (lit 12030)) :=
    rotated 0 (by decide) (by decide) (ih 24 (by decide))
  have leg1 : Timed (L 25) (paint d (lit 12030)) (paint d (lit 9641)) :=
    rotated 2 (by decide) (by decide) (ih 25 (by decide))
  have ha : cut (d%2) (source 1 23) = (lit 5396) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 23) = (lit 9641) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5396)) [(paint d (lit 12030), (L 24))] (paint d (lit 9641)) (L 25) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 9641)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5396)) (0 : Fin 4)) (attach (paint d (lit 9641)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 24) + ((L 25) + 0)) = ((L 24) + 0) + 1 + (L 25)
  omega

private theorem row1_24 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 24 + ((children 1 24).map L).sum) (paint (d+1) (source 1 24)) (paint (d+1) (target 1 24)) := by
  have leg0 : Timed (L 6) (paint d (lit 1300)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have leg1 : Timed (L 26) (paint d (lit 3267)) (paint d (lit 4116)) :=
    rotated 3 (by decide) (by decide) (ih 26 (by decide))
  have leg2 : Timed (L 19) (paint d (lit 4116)) (paint d (lit 12483)) :=
    rotated 0 (by decide) (by decide) (ih 19 (by decide))
  have ha : cut (d%2) (source 1 24) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 24) = (lit 12483) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1300)) [(paint d (lit 3267), (L 6)), (paint d (lit 4116), (L 26))] (paint d (lit 12483)) (L 19) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12483)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (1 : Fin 4)) (attach (paint d (lit 12483)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 6) + ((L 26) + ((L 19) + 0))) = ((L 6) + ((L 26) + 0)) + 2 + (L 19)
  omega

private theorem row1_25 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 25 + ((children 1 25).map L).sum) (paint (d+1) (source 1 25)) (paint (d+1) (target 1 25)) := by
  have leg0 : Timed (L 6) (paint d (lit 1300)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 6 (by decide))
  have leg1 : Timed (L 3) (paint d (lit 3267)) (paint d (lit 11198)) :=
    rotated 3 (by decide) (by decide) (ih 3 (by decide))
  have ha : cut (d%2) (source 1 25) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 25) = (lit 11198) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1300)) [(paint d (lit 3267), (L 6))] (paint d (lit 11198)) (L 3) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 11198)) ((1 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (1 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (1 : Fin 4)) (attach (paint d (lit 11198)) (2 : Fin 4))
  convert route using 1
  change 1 + ((L 6) + ((L 3) + 0)) = ((L 6) + 0) + 1 + (L 3)
  omega

private theorem row1_26 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 26 + ((children 1 26).map L).sum) (paint (d+1) (source 1 26)) (paint (d+1) (target 1 26)) := by
  have leg0 : Timed (L 27) (paint d (lit 4372)) (paint d (lit 12540)) :=
    rotated 0 (by decide) (by decide) (ih 27 (by decide))
  have ha : cut (d%2) (source 1 26) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 26) = (lit 12540) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4372)) [] (paint d (lit 12540)) (L 27) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 12540)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (0 : Fin 4)) (attach (paint d (lit 12540)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 27) + 0) = (0) + 0 + (L 27)
  omega

private theorem row1_27 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 27 + ((children 1 27).map L).sum) (paint (d+1) (source 1 27)) (paint (d+1) (target 1 27)) := by
  have leg0 : Timed (L 20) (paint d (lit 1300)) (paint d (lit 6569)) :=
    rotated 0 (by decide) (by decide) (ih 20 (by decide))
  have ha : cut (d%2) (source 1 27) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 27) = (lit 6569) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1300)) [] (paint d (lit 6569)) (L 20) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 6569)) ((1 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (0 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (1 : Fin 4)) (attach (paint d (lit 6569)) (1 : Fin 4))
  convert route using 1
  change 0 + ((L 20) + 0) = (0) + 0 + (L 20)
  omega

private theorem row1_28 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 28 + ((children 1 28).map L).sum) (paint (d+1) (source 1 28)) (paint (d+1) (target 1 28)) := by
  have leg0 : Timed (L 28) (paint d (lit 1300)) (paint d (lit 3324)) :=
    rotated 0 (by decide) (by decide) (ih 28 (by decide))
  have ha : cut (d%2) (source 1 28) = (lit 1300) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 28) = (lit 3324) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 1300)) [] (paint d (lit 3324)) (L 28) :=
    leg0
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3324)) ((0 : Fin 4) + (0 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (0 : ℕ) • 1 = 0 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1300)) (0 : Fin 4)) (attach (paint d (lit 3324)) (0 : Fin 4))
  convert route using 1
  change 0 + ((L 28) + 0) = (0) + 0 + (L 28)
  omega

private theorem row1_29 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 29 + ((children 1 29).map L).sum) (paint (d+1) (source 1 29)) (paint (d+1) (target 1 29)) := by
  have leg0 : Timed (L 4) (paint d (lit 4372)) (paint d (lit 12483)) :=
    rotated 0 (by decide) (by decide) (ih 4 (by decide))
  have leg1 : Timed (L 20) (paint d (lit 12483)) (paint d (lit 1108)) :=
    rotated 3 (by decide) (by decide) (ih 20 (by decide))
  have leg2 : Timed (L 28) (paint d (lit 1108)) (paint d (lit 3900)) :=
    reversed 0 (by decide) (by decide) (ih 28 (by decide))
  have ha : cut (d%2) (source 1 29) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 29) = (lit 3900) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 4372)) [(paint d (lit 12483), (L 4)), (paint d (lit 1108), (L 20))] (paint d (lit 3900)) (L 28) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 3900)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (1 : Fin 4)) (attach (paint d (lit 3900)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 4) + ((L 20) + ((L 28) + 0))) = ((L 4) + ((L 20) + 0)) + 2 + (L 28)
  omega

private theorem row1_30 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 30 + ((children 1 30).map L).sum) (paint (d+1) (source 1 30)) (paint (d+1) (target 1 30)) := by
  have leg0 : Timed (L 1) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 1 (by decide))
  have leg1 : Timed (L 29) (paint d (lit 12014)) (paint d (lit 5461)) :=
    reversed 1 (by decide) (by decide) (ih 29 (by decide))
  have ha : cut (d%2) (source 1 30) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 30) = (lit 5461) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12014), (L 1))] (paint d (lit 5461)) (L 29) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 5461)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 5461)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 1) + ((L 29) + 0)) = ((L 1) + 0) + 1 + (L 29)
  omega

private theorem row1_31 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 31 + ((children 1 31).map L).sum) (paint (d+1) (source 1 31)) (paint (d+1) (target 1 31)) := by
  have leg0 : Timed (L 1) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 1 (by decide))
  have leg1 : Timed (L 30) (paint d (lit 12014)) (paint d (lit 15555)) :=
    rotated 2 (by decide) (by decide) (ih 30 (by decide))
  have leg2 : Timed (L 10) (paint d (lit 15555)) (paint d (lit 16062)) :=
    rotated 3 (by decide) (by decide) (ih 10 (by decide))
  have ha : cut (d%2) (source 1 31) = (lit 0) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 31) = (lit 16062) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 0)) [(paint d (lit 12014), (L 1)), (paint d (lit 15555), (L 30))] (paint d (lit 16062)) (L 10) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1, clear_shape (p := 1) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 16062)) ((0 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (2 : ℕ) • 1 = 2 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 0)) (0 : Fin 4)) (attach (paint d (lit 16062)) (2 : Fin 4))
  convert route using 1
  change 2 + ((L 1) + ((L 30) + ((L 10) + 0))) = ((L 1) + ((L 30) + 0)) + 2 + (L 10)
  omega

private theorem row1_32 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 32 + ((children 1 32).map L).sum) (paint (d+1) (source 1 32)) (paint (d+1) (target 1 32)) := by
  have leg0 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have leg1 : Timed (L 31) (paint d (lit 3267)) (paint d (lit 4180)) :=
    rotated 3 (by decide) (by decide) (ih 31 (by decide))
  have leg2 : Timed (L 32) (paint d (lit 4180)) (paint d (lit 11198)) :=
    rotated 0 (by decide) (by decide) (ih 32 (by decide))
  have ha : cut (d%2) (source 1 32) = (lit 1044) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 32) = (lit 11198) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1044)) [(paint d (lit 3267), (L 7)), (paint d (lit 4180), (L 31))] (paint d (lit 11198)) (L 32) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 11198)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1044)) (1 : Fin 4)) (attach (paint d (lit 11198)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 7) + ((L 31) + ((L 32) + 0))) = ((L 7) + ((L 31) + 0)) + 2 + (L 32)
  omega

private theorem row1_33 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 33 + ((children 1 33).map L).sum) (paint (d+1) (source 1 33)) (paint (d+1) (target 1 33)) := by
  have leg0 : Timed (L 18) (paint d (lit 5140)) (paint d (lit 11966)) :=
    rotated 0 (by decide) (by decide) (ih 18 (by decide))
  have leg1 : Timed (L 7) (paint d (lit 11966)) (paint d (lit 9833)) :=
    rotated 2 (by decide) (by decide) (ih 7 (by decide))
  have ha : cut (d%2) (source 1 33) = (lit 5140) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 33) = (lit 9833) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 5140)) [(paint d (lit 11966), (L 18))] (paint d (lit 9833)) (L 7) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 9833)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 5140)) (0 : Fin 4)) (attach (paint d (lit 9833)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 18) + ((L 7) + 0)) = ((L 18) + 0) + 1 + (L 7)
  omega

private theorem row1_34 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 34 + ((children 1 34).map L).sum) (paint (d+1) (source 1 34)) (paint (d+1) (target 1 34)) := by
  have leg0 : Timed (L 2) (paint d (lit 4372)) (paint d (lit 11198)) :=
    rotated 0 (by decide) (by decide) (ih 2 (by decide))
  have leg1 : Timed (L 8) (paint d (lit 11198)) (paint d (lit 10665)) :=
    rotated 2 (by decide) (by decide) (ih 8 (by decide))
  have ha : cut (d%2) (source 1 34) = (lit 4372) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 34) = (lit 10665) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (0 : Fin 4) (paint d (lit 4372)) [(paint d (lit 11198), (L 2))] (paint d (lit 10665)) (L 8) :=
    ⟨leg0, clear_shape (p := 0) (by decide), leg1⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 10665)) ((0 : Fin 4) + (1 : ℕ) • 1)) at route
  have peg : (0 : Fin 4) + (1 : ℕ) • 1 = 1 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 4372)) (0 : Fin 4)) (attach (paint d (lit 10665)) (1 : Fin 4))
  convert route using 1
  change 1 + ((L 2) + ((L 8) + 0)) = ((L 2) + 0) + 1 + (L 8)
  omega

private theorem row1_35 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    Timed (cost 1 35 + ((children 1 35).map L).sum) (paint (d+1) (source 1 35)) (paint (d+1) (target 1 35)) := by
  have leg0 : Timed (L 7) (paint d (lit 1044)) (paint d (lit 3267)) :=
    rotated 0 (by decide) (by decide) (ih 7 (by decide))
  have leg1 : Timed (L 31) (paint d (lit 3267)) (paint d (lit 4180)) :=
    rotated 3 (by decide) (by decide) (ih 31 (by decide))
  have leg2 : Timed (L 33) (paint d (lit 4180)) (paint d (lit 11179)) :=
    rotated 0 (by decide) (by decide) (ih 33 (by decide))
  have ha : cut (d%2) (source 1 35) = (lit 1044) := by rw [hp]; decide
  have hb : cut (d%2) (target 1 35) = (lit 11179) := by rw [hp]; decide
  rw [paint_attach, paint_attach, ha, hb]
  have h : Follows (1 : Fin 4) (paint d (lit 1044)) [(paint d (lit 3267), (L 7)), (paint d (lit 4180), (L 31))] (paint d (lit 11179)) (L 33) :=
    ⟨leg0, clear_shape (p := 1) (by decide), leg1, clear_shape (p := 2) (by decide), leg2⟩
  have route := compose h
  change Timed _ _ (attach (paint d (lit 11179)) ((1 : Fin 4) + (2 : ℕ) • 1)) at route
  have peg : (1 : Fin 4) + (2 : ℕ) • 1 = 3 := by decide
  rw [peg] at route
  change Timed _ (attach (paint d (lit 1044)) (1 : Fin 4)) (attach (paint d (lit 11179)) (3 : Fin 4))
  convert route using 1
  change 2 + ((L 7) + ((L 31) + ((L 33) + 0))) = ((L 7) + ((L 31) + 0)) + 2 + (L 33)
  omega

private theorem gate0 {d : ℕ} (hp : d%2 = 1) (L : ℕ → ℕ) (ih : Holds 1 d L) :
    GateGoal (8+d) (cost 0 0 + ((children 0 0).map L).sum) := by
  have leg0 : Timed (L 0) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 0 (by decide))
  have leg1 : Timed (L 15) (paint d (lit 12014)) (paint d (lit 5461)) :=
    reversed 1 (by decide) (by decide) (ih 15 (by decide))
  refine ⟨paint d (lit 12014), (L 0), (L 15), clear_shape (by decide), ?_, ?_, ?_⟩
  · have ez : lit 0 = (fun _ => 0) := by decide
    rw [ez] at leg0
    exact leg0
  · have eo : lit 5461 = (fun _ => 1) := by decide
    rw [eo] at leg1
    simpa only [paint,sub_self] using reflect_timed 1 leg1
  · change _ = 1 + ((L 0) + (L 15) + 0)
    omega

private theorem gate1 {d : ℕ} (hp : d%2 = 0) (L : ℕ → ℕ) (ih : Holds 0 d L) :
    GateGoal (8+d) (cost 1 30 + ((children 1 30).map L).sum) := by
  have leg0 : Timed (L 1) (paint d (lit 0)) (paint d (lit 12014)) :=
    rotated 0 (by decide) (by decide) (ih 1 (by decide))
  have leg1 : Timed (L 29) (paint d (lit 12014)) (paint d (lit 5461)) :=
    reversed 1 (by decide) (by decide) (ih 29 (by decide))
  refine ⟨paint d (lit 12014), (L 1), (L 29), clear_shape (by decide), ?_, ?_, ?_⟩
  · have ez : lit 0 = (fun _ => 0) := by decide
    rw [ez] at leg0
    exact leg0
  · have eo : lit 5461 = (fun _ => 1) := by decide
    rw [eo] at leg1
    simpa only [paint,sub_self] using reflect_timed 1 leg1
  · change _ = 1 + ((L 1) + (L 29) + 0)
    omega

theorem next {d : ℕ} (L : ℕ → ℕ) (ih : Holds (d%2) d L) : Holds ((d+1)%2) (d+1) (fun i => cost ((d+1)%2) i + ((children ((d+1)%2) i).map L).sum) := by
  intro i hi
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · have e : (d+1)%2 = 1 := by omega
    rw [e] at hi ⊢
    rw [h] at ih
    change i < 36 at hi
    interval_cases i
    · exact row1_0 h L ih
    · exact row1_1 h L ih
    · exact row1_2 h L ih
    · exact row1_3 h L ih
    · exact row1_4 h L ih
    · exact row1_5 h L ih
    · exact row1_6 h L ih
    · exact row1_7 h L ih
    · exact row1_8 h L ih
    · exact row1_9 h L ih
    · exact row1_10 h L ih
    · exact row1_11 h L ih
    · exact row1_12 h L ih
    · exact row1_13 h L ih
    · exact row1_14 h L ih
    · exact row1_15 h L ih
    · exact row1_16 h L ih
    · exact row1_17 h L ih
    · exact row1_18 h L ih
    · exact row1_19 h L ih
    · exact row1_20 h L ih
    · exact row1_21 h L ih
    · exact row1_22 h L ih
    · exact row1_23 h L ih
    · exact row1_24 h L ih
    · exact row1_25 h L ih
    · exact row1_26 h L ih
    · exact row1_27 h L ih
    · exact row1_28 h L ih
    · exact row1_29 h L ih
    · exact row1_30 h L ih
    · exact row1_31 h L ih
    · exact row1_32 h L ih
    · exact row1_33 h L ih
    · exact row1_34 h L ih
    · exact row1_35 h L ih
  · have e : (d+1)%2 = 0 := by omega
    rw [e] at hi ⊢
    rw [h] at ih
    change i < 34 at hi
    interval_cases i
    · exact row0_0 h L ih
    · exact row0_1 h L ih
    · exact row0_2 h L ih
    · exact row0_3 h L ih
    · exact row0_4 h L ih
    · exact row0_5 h L ih
    · exact row0_6 h L ih
    · exact row0_7 h L ih
    · exact row0_8 h L ih
    · exact row0_9 h L ih
    · exact row0_10 h L ih
    · exact row0_11 h L ih
    · exact row0_12 h L ih
    · exact row0_13 h L ih
    · exact row0_14 h L ih
    · exact row0_15 h L ih
    · exact row0_16 h L ih
    · exact row0_17 h L ih
    · exact row0_18 h L ih
    · exact row0_19 h L ih
    · exact row0_20 h L ih
    · exact row0_21 h L ih
    · exact row0_22 h L ih
    · exact row0_23 h L ih
    · exact row0_24 h L ih
    · exact row0_25 h L ih
    · exact row0_26 h L ih
    · exact row0_27 h L ih
    · exact row0_28 h L ih
    · exact row0_29 h L ih
    · exact row0_30 h L ih
    · exact row0_31 h L ih
    · exact row0_32 h L ih
    · exact row0_33 h L ih

theorem rootGate {d : ℕ} (L : ℕ → ℕ) (ih : Holds (d%2) d L) : GateGoal (8+d) (cost ((d+1)%2) (rootIndex (8+(d+1))) + ((children ((d+1)%2) (rootIndex (8+(d+1)))).map L).sum) := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · have e : (d+1)%2 = 1 := by omega
    have r : rootIndex (8+(d+1)) = 30 := by unfold rootIndex; simp (disch := omega) <;> omega
    rw [e,r]
    rw [h] at ih
    exact gate1 h L ih
  · have e : (d+1)%2 = 0 := by omega
    have r : rootIndex (8+(d+1)) = 0 := by unfold rootIndex; simp (disch := omega) <;> omega
    rw [e,r]
    rw [h] at ih
    exact gate0 h L ih

end HanoiRules

/- Exact recurrence identity for the 70-state cyclic Hanoi route policy. -/
namespace HanoiPolicy

private def samples : Array (Array Nat) := #[
  #[304,219,91,131,76,99,76,45,26,58,45,131,33,15,122,69,224,155,91,45,80,80,140,116,103,76,99,80,80,301,124,80,103,107],
  #[366,137,131,76,99,153,222,131,168,45,131,76,168,122,76,527,201,137,177,26,58,153,162,180,222,208,80,80,80,238,521,390,230,137,118,234],
  #[894,636,263,377,222,285,222,131,76,168,131,377,99,45,354,199,645,447,263,131,230,230,408,338,299,222,285,238,238,882,362,230,299,315],
  #[1059,395,377,222,285,445,640,377,486,131,377,222,486,354,222,1516,579,395,509,76,168,445,470,522,640,600,238,230,238,692,1519,1131,662,395,340,678],
  #[2576,1833,755,1087,640,823,640,377,222,486,377,1087,285,131,1018,577,1862,1283,755,377,668,668,1180,984,863,640,823,692,692,2547,1040,668,863,915],
  #[3052,1133,1087,640,823,1281,1842,1087,1396,377,1087,640,1396,1018,640,4381,1661,1133,1465,222,486,1281,1362,1504,1842,1728,692,668,692,2002,4381,3252,1910,1133,978,1962],
  #[7434,5274,2175,3125,1842,2369,1842,1087,640,1396,1087,3125,823,377,2930,1659,5355,3687,2175,1087,1922,1922,3400,2838,2483,1842,2369,2002,2002,7328,2998,1922,2483,2643],
  #[8777,3263,3125,1842,2369,3685,5300,3125,4018,1087,3125,1842,4018,2930,1842,12602,4775,3263,4213,640,1396,3685,3926,4326,5300,4968,2002,1922,2002,5768,12603,9361,5494,3263,2816,5654],
  #[21380,15167,6251,8987,5300,6811,5300,3125,1842,4018,3125,8987,2369,1087,8426,4773,15396,10603,6251,3125,5528,5528,9788,8172,7143,5300,6811,5768,5768,21097,8620,5528,7143,7611],
  #[25242,9377,8987,5300,6811,10601,15238,8987,11552,3125,8987,5300,11552,8426,5300,36243,13729,9377,12113,1842,4018,10601,11298,12444,15238,14288,5768,5528,5768,16598,36265,26914,15798,9377,8094,16266],
  #[61486,43608,17975,25841,15238,19589,15238,8987,5300,11552,8987,25841,6811,3125,24226,13727,44273,30479,17975,8987,15902,15902,28152,23514,20539,15238,19589,16598,16598,60654,24786,15902,20539,21899],
  #[72575,26963,25841,15238,19589,30477,43816,25841,33214,8987,25841,15238,33214,24226,15238,104232,39467,26963,34829,5300,11552,30477,32502,35778,43816,41080,16598,15902,16598,47740,104263,77383,45430,26963,23276,46790],
  #[176808,125381,51683,74295,43816,56319,43816,25841,15238,33214,25841,74295,19589,8987,69658,39465,127282,87635,51683,25841,45716,45716,80956,67616,59055,43816,56319,47740,47740,174415,71272,45716,59055,62979],
  #[208664,77525,74295,43816,56319,87633,125978,74295,95500,25841,74295,43816,95500,69658,43816,299673,113477,77525,100137,15238,33214,87633,93458,102872,125978,118112,47740,45716,47740,137274,299797,222496,130614,77525,66922,134538],
  #[508338,360486,148591,213613,125978,161929,125978,74295,43816,95500,74295,213613,56319,25841,200274,113475,365959,251959,148591,74295,131450,131450,232776,194430,169795,125978,161929,137274,137274,501484,204910,131450,169795,181091]
]

private def values (k i : Nat) := (samples.getD k #[]).getD (i%36) 0

private def initialTable : List Int := [0,1,6,15,28,57,98,179,304,521,894,1519,2576,4381,7434,12603,21380,36265,61486,104263,176808,299797,508338]

private theorem finite_base : ∀ i : Fin 36, base i = values 0 i := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem finite_steps : ∀ k : Fin 14, ∀ i : Fin 36,
    aggregate ((k.val+1)%2) i (values k) = values (k.val+1) i := by decide +kernel

private theorem values_checked (k : Nat) (hk : k≤14) : length k = values k := by
  induction k with
  | zero =>
    funext i
    have h := finite_base (⟨i%36,Nat.mod_lt _ (by decide)⟩ : Fin 36)
    simpa only [length,base,values,Nat.mod_mod] using h
  | succ k ih =>
    funext i
    rw [length,ih (by omega)]
    have h := finite_steps (⟨k,by omega⟩ : Fin 14) (⟨i%36,Nat.mod_lt _ (by decide)⟩ : Fin 36)
    simpa only [aggregate,cost,children,rule,values,Nat.mod_mod] using h

private def lin (a b c d e : Int) := 3*a+b-3*c-4*d+4*e

private theorem linear_sum (xs : List Nat) (a b c d e z : Nat → Nat)
    (h : ∀ i, (z i : Int)=lin (a i) (b i) (c i) (d i) (e i)) :
    ((xs.map z).sum : Int)=lin ((xs.map a).sum) ((xs.map b).sum)
      ((xs.map c).sum) ((xs.map d).sum) ((xs.map e).sum) := by
  induction xs with
  | nil => simp [lin]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [h x,ih]
    unfold lin; ring

private theorem linear_step (p i : Nat) (a b c d e z : Nat → Nat)
    (h : ∀ j, (z j : Int)=lin (a j) (b j) (c j) (d j) (e j)) :
    (aggregate p i z : Int)=lin (aggregate p i a) (aggregate p i b)
      (aggregate p i c) (aggregate p i d) (aggregate p i e) := by
  simp only [aggregate,Nat.cast_add]
  rw [linear_sum _ _ _ _ _ _ _ h]
  unfold lin; ring

private def rel (k : Nat) := ∀ i,
    (length (k+10) i : Int) = lin (length (k+8) i) (length (k+6) i)
      (length (k+4) i) (length (k+2) i) (length k i)

private theorem numeric_relation : ∀ i : Fin 36, (values 14 i : Int) =
    lin (values 12 i) (values 10 i) (values 8 i) (values 6 i) (values 4 i) := by decide +kernel

private theorem initial_relation : rel 4 := by
  intro i
  change (length 14 i : Int)=lin (length 12 i) (length 10 i) (length 8 i) (length 6 i) (length 4 i)
  rw [values_checked 14 (by decide),values_checked 12 (by decide),values_checked 10 (by decide),
    values_checked 8 (by decide),values_checked 6 (by decide),values_checked 4 (by decide)]
  have h := numeric_relation (⟨i%36,Nat.mod_lt _ (by decide)⟩ : Fin 36)
  simpa only [values,Nat.mod_mod] using h

private theorem next_relation (k : Nat) (h : rel k) : rel (k+1) := by
  intro i
  change (aggregate ((k+11)%2) i (length (k+10)) : Int) =
    lin (aggregate ((k+9)%2) i (length (k+8))) (aggregate ((k+7)%2) i (length (k+6)))
      (aggregate ((k+5)%2) i (length (k+4))) (aggregate ((k+3)%2) i (length (k+2)))
      (aggregate ((k+1)%2) i (length k))
  rw [show (k+11)%2=(k+1)%2 by omega, show (k+9)%2=(k+1)%2 by omega,
      show (k+7)%2=(k+1)%2 by omega, show (k+5)%2=(k+1)%2 by omega,
      show (k+3)%2=(k+1)%2 by omega]
  exact linear_step _ _ _ _ _ _ _ _ h

private theorem all_relation (k : Nat) (h : 4≤k) : rel k := by
  induction k, h using Nat.le_induction with
  | base => exact initial_relation
  | succ k _ ih => exact next_relation k ih

private def tower (n : Nat) : Int := length (n-8) (rootIndex n)

private theorem tower_rec (n : Nat) (hn : 12≤n) :
    tower (n+10)=lin (tower (n+8)) (tower (n+6)) (tower (n+4)) (tower (n+2)) (tower n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
  have h := all_relation k (by omega) (rootIndex (k+8))
  have shrink (d : Nat) (hd : d%2=0) :
      tower (k+8+d) = length (k+d) (rootIndex (k+8)) := by
    unfold tower rootIndex
    rw [show k+8+d-8=k+d by omega,show (k+8+d)%2=(k+8)%2 by omega]
  rw [shrink 10 (by decide),shrink 8 (by decide),shrink 6 (by decide),
      shrink 4 (by decide),shrink 2 (by decide)]
  have last : tower (k+8) = length k (rootIndex (k+8)) := by
    unfold tower; rw [Nat.add_sub_cancel]
  rw [last]
  exact h

private theorem tower_prefix : ∀ k : Fin 14, (values k (rootIndex (k.val+8)) : Int) =
    initialTable.getD (k.val+8) 0 := by decide +kernel

private theorem f_prefix (f : Nat → Int)
    (initial : ∀ n<12, f n=([0,1,6,15,28,57,98,179,304,521,894,1519] : List Int).getD n 0)
    (rec : ∀ n>11, f n=f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (n : Nat) (hn : n<22) : f n=initialTable.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<12
    · rw [initial n small]
      interval_cases n <;> decide
    · rw [rec n (by omega),ih (n-1) (by omega) (by omega),ih (n-2) (by omega) (by omega),
          ih (n-3) (by omega) (by omega),ih (n-5) (by omega) (by omega)]
      interval_cases n <;> decide

private theorem f_rec (f : Nat → Int)
    (rec : ∀ n>11, f n=f (n-1)+f (n-2)+f (n-3)-2*f (n-5)) (n : Nat) (hn : 12≤n) :
    f (n+10)=lin (f (n+8)) (f (n+6)) (f (n+4)) (f (n+2)) (f n) := by
  have r (i : Nat) (hi : 12 ≤ i) : f (i+5)=f (i+4)+f (i+3)+f (i+2)-2*f i := by
    have h := rec (i+5) (by omega)
    simpa only [show i+5-1=i+4 by omega,show i+5-2=i+3 by omega,
      show i+5-3=i+2 by omega,show i+5-5=i by omega] using h
  unfold lin
  linear_combination r (n+5) (by omega) + r (n+4) (by omega) - r (n+3) (by omega) +
    r (n+2) (by omega) - 2*r n hn

/-- The length of the explicit policy equals any sequence with the proposed initial values
and recurrence, for every disk count at least eight. -/
theorem target (f : Nat → Int)
    (initial : ∀ n<12, f n=([0,1,6,15,28,57,98,179,304,521,894,1519] : List Int).getD n 0)
    (rec : ∀ n>11, f n=f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (n : Nat) (hn : 8≤n) : (length (n-8) (rootIndex n) : Int)=f n := by
  change tower n=f n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<22
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
      unfold tower
      rw [Nat.add_sub_cancel,values_checked k (by omega),f_prefix f initial rec _ small]
      exact tower_prefix ⟨k,by omega⟩
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
      rw [tower_rec k (by omega),f_rec f rec k (by omega),ih (k+8) (by omega) (by omega),
        ih (k+6) (by omega) (by omega),ih (k+4) (by omega) (by omega),
        ih (k+2) (by omega) (by omega),ih k (by omega) (by omega)]


end HanoiPolicy

/- The finite routes start the induction on the number of disks. The arithmetic
certificate identifies the length of the root route with every sequence
satisfying the initial data and the registered recurrence. -/
namespace HanoiClosure
open HanoiPolicy HanoiRules HanoiShapes

private theorem base_agrees (i : Fin 34) :
    HanoiBase.baseLength i = base i ∧
    HanoiBase.decode (n := 8) (HanoiBase.startCode i) = paint 0 (source 0 i) ∧
    HanoiBase.decode (n := 8) (HanoiBase.finishCode i) = paint 0 (HanoiRules.target 0 i) := by
  revert i
  decide +kernel

private theorem starting_routes : Holds 0 0 (length 0) := by
  intro i hi
  let j : Fin 34 := ⟨i, hi⟩
  obtain ⟨hl, hs, ht⟩ := base_agrees j
  have h := HanoiBase.allBase j
  rw [hl, hs, ht] at h
  exact h

private theorem all_routes (d : ℕ) : Holds (d % 2) d (length d) := by
  induction d with
  | zero => exact starting_routes
  | succ d ih => exact HanoiRules.next (length d) ih

end HanoiClosure

theorem OMA.solution : OMA.R_oeis_a338024_R1.H2 := by
  intro f initial rec n hn
  obtain ⟨len, gate, value⟩ : ∃ len : ℕ, HanoiRules.GateGoal n len ∧ (len : ℤ) = f (n+1) := by
    by_cases h : n = 7
    · subst n
      exact ⟨304, HanoiBase.sevenGate, (initial 8 (by decide)).symm⟩
    · obtain ⟨d, rfl⟩ : ∃ d, n = 8 + d := ⟨n-8, by omega⟩
      let idx := HanoiPolicy.rootIndex (8+(d+1))
      refine ⟨HanoiPolicy.length (d+1) idx, HanoiRules.rootGate (HanoiPolicy.length d)
        (HanoiClosure.all_routes d), ?_⟩
      have eq := HanoiPolicy.target f initial rec (8+(d+1)) (by omega)
      rw [show 8+(d+1)-8 = d+1 by omega] at eq
      exact eq
  obtain ⟨u, l, r, hu, hl, hr, hlen⟩ := gate
  exact ⟨u, l, r, hu, hl, hr, by rw [hlen]; exact value⟩
