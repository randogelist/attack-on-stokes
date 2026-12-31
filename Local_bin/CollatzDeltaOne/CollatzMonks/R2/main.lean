import CollatzMonks.R2.Spine.Squared

namespace CollatzMonks.R2

theorem main (hp : CX_POS) (ha : CX_ARITH_SQUARED) : Collatz :=
  progression_iff.mp (solved hp ha)

#print axioms CollatzMonks.R2.main

end CollatzMonks.R2
