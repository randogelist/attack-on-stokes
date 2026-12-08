import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».Endpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.supplication_03.DerivativeDescentProvider_uncompiled

/-! Prepared source candidate; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- KX04 now consumes only the regular-zero isolation output from KX03. -/
theorem kx04_from_isolation_candidate (hIso : KX03) : KX04 :=
  kx04_of_isolation_and_descent hIso kx04_derivative_descent_candidate

end NumberTheory.FrontdoorSpecialisation2.Kings
