import CXFourthConverse.Sharp.Spine.Finite

/-!
Optional finite calculation. Check the two moments on successive disjoint
intervals. Each interval is used once per moment. Every pair of partial
sums is a separate equality to be verified by reduction.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open FiniteCheck

private theorem row_6 : Row (6^4) 231086 151978324 := by
  apply extend_row row_zero
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_7 : Row (7^4) 434819 530735641 := by
  apply extend_row row_6
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_8 : Row (8^4) 743446 1538059944 := by
  apply extend_row row_7
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_9 : Row (9^4) 1191199 3925343155 := by
  apply extend_row row_8
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_10 : Row (10^4) 1826831 9192908887 := by
  apply extend_row row_9
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_11 : Row (11^4) 2671296 19599908330 := by
  apply extend_row row_10
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_12 : Row (12^4) 3788088 39318778252 := by
  apply extend_row row_11
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_13 : Row (13^4) 5230244 74806662518 := by
  apply extend_row row_12
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_14 : Row (14^4) 7047103 135616965285 := by
  apply extend_row row_13
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_15 : Row (15^4) 9297099 235793296349 := by
  apply extend_row row_14
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_16 : Row (16^4) 12032093 394500186417 := by
  apply extend_row row_15
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_17 : Row (17^4) 15365971 642995649629 := by
  apply extend_row row_16
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_18 : Row (18^4) 19319492 1015723600006 := by
  apply extend_row row_17
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_19 : Row (19^4) 23985569 1564968672231 := by
  apply extend_row row_18
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_20 : Row (20^4) 29461670 2359764574692 := by
  apply extend_row row_19
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_21 : Row (21^4) 35815457 3486383471353 := by
  apply extend_row row_20
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_22 : Row (22^4) 43150586 5058713808228 := by
  apply extend_row row_21
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_23 : Row (23^4) 51550985 7218036824461 := by
  apply extend_row row_22
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_24 : Row (24^4) 61169624 10161022291728 := by
  apply extend_row row_23
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_25 : Row (25^4) 71970720 14062039120824 := by
  apply extend_row row_24
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_26 : Row (26^4) 84212817 19249660863145 := by
  apply extend_row row_25
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_27 : Row (27^4) 98004350 26066509951686 := by
  apply extend_row row_26
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_28 : Row (28^4) 113349525 34862211340837 := by
  apply extend_row row_27
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_29 : Row (29^4) 130406331 46138865168763 := by
  apply extend_row row_28
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_30 : Row (30^4) 149368169 60525054667715 := by
  apply extend_row row_29
  · decide
  · decide +kernel
  · decide +kernel

private theorem row_31 : Row (31^4) 170341542 78703037564870 := by
  apply extend_row row_30
  · decide
  · decide +kernel
  · decide +kernel

theorem checked_prefix : PrefixCertificate := by
  intro m hm hu
  interval_cases m
  · exact good_of_row row_6 (by decide +kernel)
  · exact good_of_row row_7 (by decide +kernel)
  · exact good_of_row row_8 (by decide +kernel)
  · exact good_of_row row_9 (by decide +kernel)
  · exact good_of_row row_10 (by decide +kernel)
  · exact good_of_row row_11 (by decide +kernel)
  · exact good_of_row row_12 (by decide +kernel)
  · exact good_of_row row_13 (by decide +kernel)
  · exact good_of_row row_14 (by decide +kernel)
  · exact good_of_row row_15 (by decide +kernel)
  · exact good_of_row row_16 (by decide +kernel)
  · exact good_of_row row_17 (by decide +kernel)
  · exact good_of_row row_18 (by decide +kernel)
  · exact good_of_row row_19 (by decide +kernel)
  · exact good_of_row row_20 (by decide +kernel)
  · exact good_of_row row_21 (by decide +kernel)
  · exact good_of_row row_22 (by decide +kernel)
  · exact good_of_row row_23 (by decide +kernel)
  · exact good_of_row row_24 (by decide +kernel)
  · exact good_of_row row_25 (by decide +kernel)
  · exact good_of_row row_26 (by decide +kernel)
  · exact good_of_row row_27 (by decide +kernel)
  · exact good_of_row row_28 (by decide +kernel)
  · exact good_of_row row_29 (by decide +kernel)
  · exact good_of_row row_30 (by decide +kernel)
  · exact good_of_row row_31 (by decide +kernel)

#print axioms checked_prefix

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
