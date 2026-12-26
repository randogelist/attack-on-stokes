import RHRedPrimeRoot.RRProfile.BX26.Spine.Riesz
import CXFourthConverse.Contour.Spine.Assembly

/-! Connect the integrated explicit formula to the actual LCM product. -/
set_option autoImplicit false

namespace RRProfile.BX26

open RHRedPrimeRoot.RRProfile.BX26
open Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

theorem envelope_of_rh (hr : _root_.RiemannHypothesis) : Envelope := by
  obtain ⟨c, hc⟩ := envelope_of_tent Contour.tent_formula hr
  refine ⟨c, fun n => ?_⟩
  rw [logV_eq_primeSum]
  exact hc n

theorem four_of_rh (hr : _root_.RiemannHypothesis) : IntegerTest 4 :=
  four_of_envelope (envelope_of_rh hr)

end RRProfile.BX26
