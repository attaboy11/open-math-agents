import Route

namespace WeightedHanoi
open HanoiSubstitution HanoiSubstitution.Route

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part000 : Counted 18 30 (decode 14 0) (decode 14 1586) :=
  chunk_sound (moves := [0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part001 : Counted 18 30 (decode 14 1586) (decode 14 7220) :=
  chunk_sound (moves := [1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part002 : Counted 16 32 (decode 14 7220) (decode 14 25412) :=
  chunk_sound (moves := [1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part003 : Counted 17 31 (decode 14 25412) (decode 14 45921) :=
  chunk_sound (moves := [1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 7, 0, 0, 2, 0, 2, 3, 0, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part004 : Counted 17 31 (decode 14 45921) (decode 14 113038) :=
  chunk_sound (moves := [2, 0, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 8, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part005 : Counted 15 33 (decode 14 113038) (decode 14 115217) :=
  chunk_sound (moves := [2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part006 : Counted 16 32 (decode 14 115217) (decode 14 186465) :=
  chunk_sound (moves := [4, 0, 0, 2, 1, 0, 2, 1, 1, 8, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part007 : Counted 17 31 (decode 14 186465) (decode 14 454286) :=
  chunk_sound (moves := [2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 9, 0, 0, 2, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part008 : Counted 17 31 (decode 14 454286) (decode 14 406711) :=
  chunk_sound (moves := [2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 7, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part009 : Counted 18 30 (decode 14 406711) (decode 14 460905) :=
  chunk_sound (moves := [1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part010 : Counted 18 30 (decode 14 460905) (decode 14 728851) :=
  chunk_sound (moves := [1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 9, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part011 : Counted 15 33 (decode 14 728851) (decode 14 745846) :=
  chunk_sound (moves := [2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1]) (by decide +kernel)

theorem block00 : Counted 202 374 (decode 14 0) (decode 14 745846) :=
  (combine (combine (combine part000 (combine part001 part002)) (combine part003 (combine part004 part005))) (combine (combine part006 (combine part007 part008)) (combine part009 (combine part010 part011))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part012 : Counted 17 31 (decode 14 745846) (decode 14 767939) :=
  chunk_sound (moves := [2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part013 : Counted 16 32 (decode 14 767939) (decode 14 1805587) :=
  chunk_sound (moves := [5, 1, 1, 2, 0, 1, 2, 0, 0, 10, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part014 : Counted 15 33 (decode 14 1805587) (decode 14 1611382) :=
  chunk_sound (moves := [2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part015 : Counted 17 31 (decode 14 1611382) (decode 14 1629379) :=
  chunk_sound (moves := [2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part016 : Counted 15 33 (decode 14 1629379) (decode 14 1697510) :=
  chunk_sound (moves := [6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part017 : Counted 17 31 (decode 14 1697510) (decode 14 1652851) :=
  chunk_sound (moves := [3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part018 : Counted 16 32 (decode 14 1652851) (decode 14 1900995) :=
  chunk_sound (moves := [3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0, 1, 3, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part019 : Counted 16 32 (decode 14 1900995) (decode 14 2032659) :=
  chunk_sound (moves := [4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 8, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part020 : Counted 17 31 (decode 14 2032659) (decode 14 3088088) :=
  chunk_sound (moves := [2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 10, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part021 : Counted 16 32 (decode 14 3088088) (decode 14 3108200) :=
  chunk_sound (moves := [0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part022 : Counted 16 32 (decode 14 3108200) (decode 14 3127224) :=
  chunk_sound (moves := [0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part023 : Counted 17 31 (decode 14 3127224) (decode 14 7309937) :=
  chunk_sound (moves := [0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 11, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2]) (by decide +kernel)

theorem block01 : Counted 195 381 (decode 14 745846) (decode 14 7309937) :=
  (combine (combine (combine part012 (combine part013 part014)) (combine part015 (combine part016 part017))) (combine (combine part018 (combine part019 part020)) (combine part021 (combine part022 part023))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part024 : Counted 16 32 (decode 14 7309937) (decode 14 7118017) :=
  chunk_sound (moves := [0, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 8, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part025 : Counted 17 31 (decode 14 7118017) (decode 14 7186158) :=
  chunk_sound (moves := [0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part026 : Counted 18 30 (decode 14 7186158) (decode 14 6391188) :=
  chunk_sound (moves := [1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 9, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part027 : Counted 15 33 (decode 14 6391188) (decode 14 6413099) :=
  chunk_sound (moves := [3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part028 : Counted 16 32 (decode 14 6413099) (decode 14 6364747) :=
  chunk_sound (moves := [3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part029 : Counted 18 30 (decode 14 6364747) (decode 14 7414029) :=
  chunk_sound (moves := [2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 10, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part030 : Counted 17 31 (decode 14 7414029) (decode 14 7502630) :=
  chunk_sound (moves := [1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 8, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part031 : Counted 16 32 (decode 14 7502630) (decode 14 7487814) :=
  chunk_sound (moves := [0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part032 : Counted 16 32 (decode 14 7487814) (decode 14 7570582) :=
  chunk_sound (moves := [0, 0, 8, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part033 : Counted 18 30 (decode 14 7570582) (decode 14 11783676) :=
  chunk_sound (moves := [0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 11, 0, 0, 1, 0, 1, 4, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part034 : Counted 18 30 (decode 14 11783676) (decode 14 12053922) :=
  chunk_sound (moves := [4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 9, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part035 : Counted 16 32 (decode 14 12053922) (decode 14 12003218) :=
  chunk_sound (moves := [1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1]) (by decide +kernel)

theorem block02 : Counted 201 375 (decode 14 7309937) (decode 14 12003218) :=
  (combine (combine (combine part024 (combine part025 part026)) (combine part027 (combine part028 part029))) (combine (combine part030 (combine part031 part032)) (combine part033 (combine part034 part035))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part036 : Counted 16 32 (decode 14 12003218) (decode 14 12271074) :=
  chunk_sound (moves := [1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 9, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part037 : Counted 16 32 (decode 14 12271074) (decode 14 12301170) :=
  chunk_sound (moves := [1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part038 : Counted 17 31 (decode 14 12301170) (decode 14 29080171) :=
  chunk_sound (moves := [0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 12, 0, 0, 1, 0, 1, 3, 0, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part039 : Counted 18 30 (decode 14 29080171) (decode 14 28875025) :=
  chunk_sound (moves := [0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 8, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part040 : Counted 17 31 (decode 14 28875025) (decode 14 28894014) :=
  chunk_sound (moves := [5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part041 : Counted 16 32 (decode 14 28894014) (decode 14 28961166) :=
  chunk_sound (moves := [3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 8, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part042 : Counted 16 32 (decode 14 28961166) (decode 14 28926702) :=
  chunk_sound (moves := [2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part043 : Counted 17 31 (decode 14 28926702) (decode 14 25773463) :=
  chunk_sound (moves := [5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 10, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part044 : Counted 17 31 (decode 14 25773463) (decode 14 26037388) :=
  chunk_sound (moves := [0, 3, 1, 0, 3, 1, 1, 9, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part045 : Counted 16 32 (decode 14 26037388) (decode 14 26055404) :=
  chunk_sound (moves := [0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part046 : Counted 16 32 (decode 14 26055404) (decode 14 25286716) :=
  chunk_sound (moves := [0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 9, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part047 : Counted 17 31 (decode 14 25286716) (decode 14 25236057) :=
  chunk_sound (moves := [0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5]) (by decide +kernel)

theorem block03 : Counted 199 377 (decode 14 12003218) (decode 14 25236057) :=
  (combine (combine (combine part036 (combine part037 part038)) (combine part039 (combine part040 part041))) (combine (combine part042 (combine part043 part044)) (combine part045 (combine part046 part047))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part048 : Counted 18 30 (decode 14 25236057) (decode 14 29438211) :=
  chunk_sound (moves := [1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 11, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part049 : Counted 17 31 (decode 14 29438211) (decode 14 29522792) :=
  chunk_sound (moves := [4, 1, 0, 4, 1, 1, 8, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part050 : Counted 16 32 (decode 14 29522792) (decode 14 29573448) :=
  chunk_sound (moves := [0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 8, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part051 : Counted 16 32 (decode 14 29573448) (decode 14 29590744) :=
  chunk_sound (moves := [1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part052 : Counted 18 30 (decode 14 29590744) (decode 14 46391038) :=
  chunk_sound (moves := [0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 12, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part053 : Counted 16 32 (decode 14 46391038) (decode 14 46657006) :=
  chunk_sound (moves := [1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 9, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part054 : Counted 16 32 (decode 14 46657006) (decode 14 46920574) :=
  chunk_sound (moves := [1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 9, 0, 0, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part055 : Counted 17 31 (decode 14 46920574) (decode 14 47970859) :=
  chunk_sound (moves := [1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 10, 0, 0, 1, 0, 1, 3, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part056 : Counted 17 31 (decode 14 47970859) (decode 14 47913028) :=
  chunk_sound (moves := [3, 0, 0, 6, 1, 1, 2, 0, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part057 : Counted 16 32 (decode 14 47913028) (decode 14 47932052) :=
  chunk_sound (moves := [5, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part058 : Counted 16 32 (decode 14 47932052) (decode 14 47739940) :=
  chunk_sound (moves := [3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part059 : Counted 16 32 (decode 14 47739940) (decode 14 47726916) :=
  chunk_sound (moves := [2, 1, 1, 5, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0]) (by decide +kernel)

theorem block04 : Counted 199 377 (decode 14 25236057) (decode 14 47726916) :=
  (combine (combine (combine part048 (combine part049 part050)) (combine part051 (combine part052 part053))) (combine (combine part054 (combine part055 part056)) (combine part057 (combine part058 part059))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part060 : Counted 16 32 (decode 14 47726916) (decode 14 48006292) :=
  chunk_sound (moves := [9, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part061 : Counted 17 31 (decode 14 48006292) (decode 14 49073917) :=
  chunk_sound (moves := [3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 10, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part062 : Counted 17 31 (decode 14 49073917) (decode 14 49144230) :=
  chunk_sound (moves := [0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part063 : Counted 16 32 (decode 14 49144230) (decode 14 49095830) :=
  chunk_sound (moves := [0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part064 : Counted 16 32 (decode 14 49095830) (decode 14 49167654) :=
  chunk_sound (moves := [0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part065 : Counted 17 31 (decode 14 49167654) (decode 14 49198003) :=
  chunk_sound (moves := [0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part066 : Counted 18 30 (decode 14 49198003) (decode 14 116308585) :=
  chunk_sound (moves := [1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 13, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part067 : Counted 17 31 (decode 14 116308585) (decode 14 115514642) :=
  chunk_sound (moves := [6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 9, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part068 : Counted 16 32 (decode 14 115514642) (decode 14 115532658) :=
  chunk_sound (moves := [0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part069 : Counted 16 32 (decode 14 115532658) (decode 14 115796370) :=
  chunk_sound (moves := [0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part070 : Counted 16 32 (decode 14 115796370) (decode 14 115762914) :=
  chunk_sound (moves := [1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part071 : Counted 18 30 (decode 14 115762914) (decode 14 103171540) :=
  chunk_sound (moves := [1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 11, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3]) (by decide +kernel)

theorem block05 : Counted 200 376 (decode 14 47726916) (decode 14 103171540) :=
  (combine (combine (combine part060 (combine part061 part062)) (combine part063 (combine part064 part065))) (combine (combine part066 (combine part067 part068)) (combine part069 (combine part070 part071))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part072 : Counted 15 33 (decode 14 103171540) (decode 14 103242603) :=
  chunk_sound (moves := [1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part073 : Counted 16 32 (decode 14 103242603) (decode 14 103046747) :=
  chunk_sound (moves := [0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 8, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part074 : Counted 19 29 (decode 14 103046747) (decode 14 104116286) :=
  chunk_sound (moves := [0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 10, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part075 : Counted 16 32 (decode 14 104116286) (decode 14 104105870) :=
  chunk_sound (moves := [3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part076 : Counted 17 31 (decode 14 104105870) (decode 14 104385783) :=
  chunk_sound (moves := [2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 9, 0, 0, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part077 : Counted 17 31 (decode 14 104385783) (decode 14 104459436) :=
  chunk_sound (moves := [1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part078 : Counted 18 30 (decode 14 104459436) (decode 14 104408918) :=
  chunk_sound (moves := [0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 7, 0, 0, 1, 0, 1, 4, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part079 : Counted 18 30 (decode 14 104408918) (decode 14 104662792) :=
  chunk_sound (moves := [4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 9, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part080 : Counted 18 30 (decode 14 104662792) (decode 14 104734462) :=
  chunk_sound (moves := [1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 8, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part081 : Counted 16 32 (decode 14 104734462) (decode 14 104754670) :=
  chunk_sound (moves := [1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part082 : Counted 16 32 (decode 14 104754670) (decode 14 104772478) :=
  chunk_sound (moves := [1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part083 : Counted 17 31 (decode 14 104772478) (decode 14 108968491) :=
  chunk_sound (moves := [1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 11, 0, 0, 1, 0, 1, 3, 0, 1]) (by decide +kernel)

theorem block06 : Counted 203 373 (decode 14 103171540) (decode 14 108968491) :=
  (combine (combine (combine part072 (combine part073 part074)) (combine part075 (combine part076 part077))) (combine (combine part078 (combine part079 part080)) (combine part081 (combine part082 part083))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part084 : Counted 18 30 (decode 14 108968491) (decode 14 108173597) :=
  chunk_sound (moves := [3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 9, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part085 : Counted 16 32 (decode 14 108173597) (decode 14 108192573) :=
  chunk_sound (moves := [1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part086 : Counted 16 32 (decode 14 108192573) (decode 14 108456333) :=
  chunk_sound (moves := [0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part087 : Counted 16 32 (decode 14 108456333) (decode 14 108421869) :=
  chunk_sound (moves := [0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part088 : Counted 17 31 (decode 14 108421869) (decode 14 105268630) :=
  chunk_sound (moves := [0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 10, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part089 : Counted 18 30 (decode 14 105268630) (decode 14 105335884) :=
  chunk_sound (moves := [0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part090 : Counted 16 32 (decode 14 105335884) (decode 14 105353948) :=
  chunk_sound (moves := [3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part091 : Counted 16 32 (decode 14 105353948) (decode 14 105174076) :=
  chunk_sound (moves := [2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part092 : Counted 17 31 (decode 14 105174076) (decode 14 105127513) :=
  chunk_sound (moves := [5, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part093 : Counted 17 31 (decode 14 105127513) (decode 14 121909506) :=
  chunk_sound (moves := [5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 12, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part094 : Counted 17 31 (decode 14 121909506) (decode 14 122190699) :=
  chunk_sound (moves := [0, 4, 1, 0, 4, 1, 1, 9, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part095 : Counted 17 31 (decode 14 122190699) (decode 14 122437956) :=
  chunk_sound (moves := [0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9]) (by decide +kernel)

theorem block07 : Counted 201 375 (decode 14 108968491) (decode 14 122437956) :=
  (combine (combine (combine part084 (combine part085 part086)) (combine part087 (combine part088 part089))) (combine (combine part090 (combine part091 part092)) (combine part093 (combine part094 part095))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part096 : Counted 16 32 (decode 14 122437956) (decode 14 122455252) :=
  chunk_sound (moves := [1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part097 : Counted 18 30 (decode 14 122455252) (decode 14 126668542) :=
  chunk_sound (moves := [1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 11, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part098 : Counted 17 31 (decode 14 126668542) (decode 14 126738855) :=
  chunk_sound (moves := [6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part099 : Counted 16 32 (decode 14 126738855) (decode 14 126690455) :=
  chunk_sound (moves := [0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part100 : Counted 16 32 (decode 14 126690455) (decode 14 126762279) :=
  chunk_sound (moves := [0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part101 : Counted 16 32 (decode 14 126762279) (decode 14 126792631) :=
  chunk_sound (moves := [0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part102 : Counted 18 30 (decode 14 126792631) (decode 14 127830633) :=
  chunk_sound (moves := [1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 10, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part103 : Counted 18 30 (decode 14 127830633) (decode 14 127048979) :=
  chunk_sound (moves := [1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 9, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part104 : Counted 16 32 (decode 14 127048979) (decode 14 127066995) :=
  chunk_sound (moves := [2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part105 : Counted 15 33 (decode 14 127066995) (decode 14 127330710) :=
  chunk_sound (moves := [3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part106 : Counted 16 32 (decode 14 127330710) (decode 14 127297254) :=
  chunk_sound (moves := [7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part107 : Counted 18 30 (decode 14 127297254) (decode 14 76957144) :=
  chunk_sound (moves := [3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 12, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1]) (by decide +kernel)

theorem block08 : Counted 200 376 (decode 14 122437956) (decode 14 76957144) :=
  (combine (combine (combine part096 (combine part097 part098)) (combine part099 (combine part100 part101))) (combine (combine part102 (combine part103 part104)) (combine part105 (combine part106 part107))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part108 : Counted 17 31 (decode 14 76957144) (decode 14 77024449) :=
  chunk_sound (moves := [0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part109 : Counted 17 31 (decode 14 77024449) (decode 14 77043438) :=
  chunk_sound (moves := [0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part110 : Counted 16 32 (decode 14 77043438) (decode 14 76863614) :=
  chunk_sound (moves := [1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part111 : Counted 15 33 (decode 14 76863614) (decode 14 76813137) :=
  chunk_sound (moves := [1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part112 : Counted 19 29 (decode 14 76813137) (decode 14 81015300) :=
  chunk_sound (moves := [0, 0, 2, 1, 0, 0, 4, 2, 2, 11, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part113 : Counted 17 31 (decode 14 81015300) (decode 14 81295469) :=
  chunk_sound (moves := [4, 1, 1, 9, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part114 : Counted 16 32 (decode 14 81295469) (decode 14 81543565) :=
  chunk_sound (moves := [1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part115 : Counted 16 32 (decode 14 81543565) (decode 14 81560605) :=
  chunk_sound (moves := [1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part116 : Counted 17 31 (decode 14 81560605) (decode 14 82632390) :=
  chunk_sound (moves := [1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 10, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part117 : Counted 19 29 (decode 14 82632390) (decode 14 82698681) :=
  chunk_sound (moves := [0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part118 : Counted 16 32 (decode 14 82698681) (decode 14 82650329) :=
  chunk_sound (moves := [2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part119 : Counted 15 33 (decode 14 82650329) (decode 14 82722108) :=
  chunk_sound (moves := [3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1]) (by decide +kernel)

theorem block09 : Counted 200 376 (decode 14 76957144) (decode 14 82722108) :=
  (combine (combine (combine part108 (combine part109 part110)) (combine part111 (combine part112 part113))) (combine (combine part114 (combine part115 part116)) (combine part117 (combine part118 part119))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part120 : Counted 17 31 (decode 14 82722108) (decode 14 82753465) :=
  chunk_sound (moves := [4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part121 : Counted 17 31 (decode 14 82753465) (decode 14 99519090) :=
  chunk_sound (moves := [2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 12, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part122 : Counted 17 31 (decode 14 99519090) (decode 14 98737515) :=
  chunk_sound (moves := [1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 9, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part123 : Counted 16 32 (decode 14 98737515) (decode 14 98756539) :=
  chunk_sound (moves := [0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 7, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part124 : Counted 17 31 (decode 14 98756539) (decode 14 98970068) :=
  chunk_sound (moves := [0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part125 : Counted 16 32 (decode 14 98970068) (decode 14 98985524) :=
  chunk_sound (moves := [1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part126 : Counted 17 31 (decode 14 98985524) (decode 14 86394129) :=
  chunk_sound (moves := [1, 0, 0, 3, 2, 2, 11, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part127 : Counted 16 32 (decode 14 86394129) (decode 14 86464609) :=
  chunk_sound (moves := [8, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part128 : Counted 16 32 (decode 14 86464609) (decode 14 86266449) :=
  chunk_sound (moves := [2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 8, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part129 : Counted 18 30 (decode 14 86266449) (decode 14 87339191) :=
  chunk_sound (moves := [4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 10, 0, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part130 : Counted 16 32 (decode 14 87339191) (decode 14 87327895) :=
  chunk_sound (moves := [1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part131 : Counted 17 31 (decode 14 87327895) (decode 14 87609084) :=
  chunk_sound (moves := [0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 9, 0, 0, 1, 0, 1, 4, 0, 1, 4]) (by decide +kernel)

theorem block10 : Counted 200 376 (decode 14 82722108) (decode 14 87609084) :=
  (combine (combine (combine part120 (combine part121 part122)) (combine part123 (combine part124 part125))) (combine (combine part126 (combine part127 part128)) (combine part129 (combine part130 part131))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part132 : Counted 16 32 (decode 14 87609084) (decode 14 87682284) :=
  chunk_sound (moves := [0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part133 : Counted 16 32 (decode 14 87682284) (decode 14 87749436) :=
  chunk_sound (moves := [0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 8]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part134 : Counted 18 30 (decode 14 87749436) (decode 14 91945702) :=
  chunk_sound (moves := [0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 2, 11, 0, 0, 1, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part135 : Counted 16 32 (decode 14 91945702) (decode 14 91887734) :=
  chunk_sound (moves := [3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part136 : Counted 16 32 (decode 14 91887734) (decode 14 91909782) :=
  chunk_sound (moves := [2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part137 : Counted 18 30 (decode 14 91909782) (decode 14 88765880) :=
  chunk_sound (moves := [5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 10, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part138 : Counted 16 32 (decode 14 88765880) (decode 14 88820696) :=
  chunk_sound (moves := [0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part139 : Counted 16 32 (decode 14 88820696) (decode 14 88628584) :=
  chunk_sound (moves := [1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 8, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part140 : Counted 16 32 (decode 14 88628584) (decode 14 88893368) :=
  chunk_sound (moves := [0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 9, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part141 : Counted 16 32 (decode 14 88893368) (decode 14 88915160) :=
  chunk_sound (moves := [0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part142 : Counted 16 32 (decode 14 88915160) (decode 14 88979048) :=
  chunk_sound (moves := [1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part143 : Counted 16 32 (decode 14 88979048) (decode 14 88984648) :=
  chunk_sound (moves := [0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1]) (by decide +kernel)

theorem block11 : Counted 196 380 (decode 14 87609084) (decode 14 88984648) :=
  (combine (combine (combine part132 (combine part133 part134)) (combine part135 (combine part136 part137))) (combine (combine part138 (combine part139 part140)) (combine part141 (combine part142 part143))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part144 : Counted 16 32 (decode 14 88984648) (decode 14 89051864) :=
  chunk_sound (moves := [1, 3, 0, 1, 3, 0, 0, 8, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part145 : Counted 16 32 (decode 14 89051864) (decode 14 90106728) :=
  chunk_sound (moves := [0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 10, 1, 1, 3, 0, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part146 : Counted 16 32 (decode 14 90106728) (decode 14 90074808) :=
  chunk_sound (moves := [0, 4, 1, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 7, 0, 0, 3, 1, 0, 3, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part147 : Counted 17 31 (decode 14 90074808) (decode 14 89289841) :=
  chunk_sound (moves := [0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 9, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part148 : Counted 18 30 (decode 14 89289841) (decode 14 89344811) :=
  chunk_sound (moves := [0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part149 : Counted 18 30 (decode 14 89344811) (decode 14 89366045) :=
  chunk_sound (moves := [3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 7, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part150 : Counted 18 30 (decode 14 89366045) (decode 14 89629379) :=
  chunk_sound (moves := [1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 9, 0, 0, 2, 0, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 1, 5, 0, 0, 2, 1, 0, 2, 1, 1, 3, 0, 0, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part151 : Counted 18 30 (decode 14 89629379) (decode 14 89437625) :=
  chunk_sound (moves := [1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 2, 8, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part152 : Counted 15 33 (decode 14 89437625) (decode 14 89443292) :=
  chunk_sound (moves := [2, 1, 0, 2, 1, 1, 6, 0, 0, 3, 1, 0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part153 : Counted 16 32 (decode 14 89443292) (decode 14 89451836) :=
  chunk_sound (moves := [2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part154 : Counted 16 32 (decode 14 89451836) (decode 14 89466700) :=
  chunk_sound (moves := [4, 0, 0, 3, 1, 0, 3, 1, 1, 8, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0, 0, 3, 1, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0, 0, 7, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part155 : Counted 18 30 (decode 14 89466700) (decode 14 89471858) :=
  chunk_sound (moves := [3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 6, 0, 0, 4, 1, 0, 4, 1, 1, 5, 0, 0, 2, 0, 2, 3, 0, 0, 1, 2, 0]) (by decide +kernel)

theorem block12 : Counted 202 374 (decode 14 88984648) (decode 14 89471858) :=
  (combine (combine (combine part144 (combine part145 part146)) (combine part147 (combine part148 part149))) (combine (combine part150 (combine part151 part152)) (combine part153 (combine part154 part155))))



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part156 : Counted 16 32 (decode 14 89471858) (decode 14 89476546) :=
  chunk_sound (moves := [0, 3, 1, 1, 7, 0, 0, 2, 1, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3, 0]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part157 : Counted 16 32 (decode 14 89476546) (decode 14 89478298) :=
  chunk_sound (moves := [0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 0, 5, 2, 2, 4]) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem part158 : Counted 15 19 (decode 14 89478298) (decode 14 89478485) :=
  chunk_sound (moves := [0, 0, 1, 0, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2, 0, 1, 0, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 0, 0, 0]) (by decide +kernel)

theorem block13 : Counted 47 83 (decode 14 89471858) (decode 14 89478485) :=
  (combine part156 (combine part157 part158))



open OMA.S_oeis_a338024

/-- The fourteen-disk route advances the smallest disk 2,645 times. -/
theorem template14 : Counted 2645 4973 (fun _ : Fin 14 => 0) (fun _ => 1) := by
  have zero : decode 14 0 = (fun _ => 0) := by decide +kernel
  have one : decode 14 89478485 = (fun _ => 1) := by decide +kernel
  rw [← zero, ← one]
  exact (combine (combine (combine block00 (combine block01 block02)) (combine (combine block03 block04) (combine block05 block06))) (combine (combine block07 (combine block08 block09)) (combine (combine block10 block11) (combine block12 block13))))

/-- Replacing the smallest disk with an optimal tower of k disks lifts this finite route. -/
theorem adjacent_upper (k : ℕ) : a (k+13) ≤ 2645 * a k + 4973 := by
  simpa only [Nat.add_comm 13 k] using (distance_le_shortest (n := 13) (k := k) template14)

#print axioms adjacent_upper
end WeightedHanoi
