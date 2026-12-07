import WindowReplay
namespace WindowNumeric
open AntisigmaPacked.WindowSlices

theorem coverageExample (s : ℕ)
    (p00 : test s 1 1048576=true)
    (p01 : test s 1048577 1048576=true)
    (p02 : test s 2097153 1048576=true)
    (p03 : test s 3145729 1048576=true)
    (p04 : test s 4194305 1048576=true)
    (p05 : test s 5242881 1048576=true)
    (p06 : test s 6291457 1048576=true)
    (p07 : test s 7340033 1048576=true)
    (p08 : test s 8388609 1048576=true)
    (p09 : test s 9437185 1048576=true)
    (p10 : test s 10485761 1048576=true)
    (p11 : test s 11534337 1048576=true)
    (p12 : test s 12582913 1048576=true)
    (p13 : test s 13631489 1048576=true)
    (p14 : test s 14680065 1048576=true)
    (p15 : test s 15728641 1048576=true)
    (p16 : test s 16777217 1048576=true)
    (p17 : test s 17825793 1048576=true)
    (p18 : test s 18874369 1048576=true)
    (p19 : test s 19922945 1048576=true)
    (p20 : test s 20971521 1048576=true)
    (p21 : test s 22020097 1048576=true)
    (p22 : test s 23068673 1048576=true)
    (p23 : test s 24117249 1048576=true)
    (p24 : test s 25165825 1048576=true)
    (p25 : test s 26214401 1048576=true)
    (p26 : test s 27262977 1048576=true)
    (p27 : test s 28311553 1048576=true)
    (p28 : test s 29360129 526032=true)
    (k : Fin 29) : Good s (1048576*k.val+1)
      (min 1048576 (29886160-1048576*k.val)) := by
  fin_cases k
  · exact good_of_test p00
  · exact good_of_test p01
  · exact good_of_test p02
  · exact good_of_test p03
  · exact good_of_test p04
  · exact good_of_test p05
  · exact good_of_test p06
  · exact good_of_test p07
  · exact good_of_test p08
  · exact good_of_test p09
  · exact good_of_test p10
  · exact good_of_test p11
  · exact good_of_test p12
  · exact good_of_test p13
  · exact good_of_test p14
  · exact good_of_test p15
  · exact good_of_test p16
  · exact good_of_test p17
  · exact good_of_test p18
  · exact good_of_test p19
  · exact good_of_test p20
  · exact good_of_test p21
  · exact good_of_test p22
  · exact good_of_test p23
  · exact good_of_test p24
  · exact good_of_test p25
  · exact good_of_test p26
  · exact good_of_test p27
  · exact good_of_test p28
#print axioms coverageExample
end WindowNumeric
