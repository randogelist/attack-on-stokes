import CollatzMonks.R3.Spine.Native
import CollatzMonks.R2.main

namespace CollatzMonks.R3

theorem main (hne : Nonvanishing) (ha : CX_ARITH_SQUARED) : Collatz :=
  CollatzMonks.R2.main (native_positive hne) ha

theorem of_weight (hw : CollatzDeltaOne.CofinalWeight)
    (ha : CX_ARITH_SQUARED) : Collatz :=
  by
    obtain ⟨hl, δ, hd, hu, ht⟩ := CollatzDeltaOne.of_cofinal_weight hw
    exact main (nonvanishing_of_native ⟨δ, lt_of_lt_of_le hl hd, hu, ht⟩) ha

theorem of_r7 (hr : CollatzDeltaOne.RowBound) (hc : CollatzDeltaOne.RankComparison)
    (ha : CX_ARITH_SQUARED) : Collatz :=
  main (nonvanishing_of_native (CollatzDeltaOne.positive hr hc)) ha

#print axioms CollatzMonks.R3.main
#print axioms CollatzMonks.R3.of_weight
#print axioms CollatzMonks.R3.of_r7

end CollatzMonks.R3
