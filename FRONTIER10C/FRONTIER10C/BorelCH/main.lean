import FRONTIER10C.BorelCH.Spine.Specialize

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

/-- Royal Court Borel Isometry Theorem, with the frozen T03 proposition. -/
theorem main : T03_Equivalence :=
  Iff.intro forward_isometry reverse_isometry

theorem ch_iff_borelIsometry : CH ↔ BorelIsometry := main

end FRONTIER10C.BorelCH
