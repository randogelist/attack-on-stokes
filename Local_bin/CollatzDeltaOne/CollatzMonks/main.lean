import CollatzMonks.Spine.Transfer

namespace CollatzMonks

theorem main (hp : CX_POS) (ha : CX_ARITH) : Collatz :=
  progression_iff.mp (solved hp ha)

end CollatzMonks
