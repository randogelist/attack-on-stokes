import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Coarse_Target_Theorem

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- The exact previously compiled five-condition capstone is the receiver.
The aligned KX nodes supply its mathematical arguments. -/
theorem kx07_endpoint_of_nodes (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hParent : KX07Parent) (h₁ : KX01Endpoint)
    (h₅ : KX05Endpoint K) (h₆ : KX06 K) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_COARSE K hParent h₁.admission h₁.summability h₅ h₆

end NumberTheory.FrontdoorSpecialisation2.Kings
