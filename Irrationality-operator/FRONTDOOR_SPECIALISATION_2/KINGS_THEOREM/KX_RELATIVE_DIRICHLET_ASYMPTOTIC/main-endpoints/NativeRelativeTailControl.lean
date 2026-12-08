import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».NativeProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».RelativeTailControl

/-! Optional KX03 donor. The original KX02 native facade is unchanged.
This separate endpoint has no additional mathematical assumptions. -/

namespace NumberTheory.FrontdoorSpecialisation2.Kings

theorem kx02_native_tail_control : RelativeShiftTailControl :=
  kx02_tail_control_of_band kx02_native

end NumberTheory.FrontdoorSpecialisation2.Kings
