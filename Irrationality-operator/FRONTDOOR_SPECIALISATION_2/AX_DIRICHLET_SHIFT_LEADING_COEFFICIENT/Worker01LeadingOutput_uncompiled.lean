import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Worker01NativeAnalytic_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.SUB_PACKAGE_CLOSURE

/-! AX03 output candidate for the downstream AX06 finite-fibre receiver.
The AX01 public closure supplies coefficient independence and zero-coordinate
vanishing. AX04 supplies the shared analytic estimates. No research premise
is an explicit argument of this output theorem.

This is source preparation, not a native work pass. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax03_worker01_leading_output : DirichletShiftLeadingCoefficient :=
  ax03_worker01_native AX01_CLOSURE AX01_ZERO_CLOSURE

end NumberTheory.FrontdoorSpecialisation2
