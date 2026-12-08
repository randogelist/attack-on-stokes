import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.«main-endpoints».NativeProvider_uncompiled

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Reduced conditional source path: five of the nine baseline inputs now
have explicit theorem-backed candidate providers. The baseline receiver is
unchanged and remains independently available. -/
theorem KINGS_THEOREM_CONDITIONAL_REDUCED
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFrontdoor : ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b)
    (hLinear : LinearDominanceFromBounds)
    (hTaylor : TaylorSmallFromGrowth)
    (hDescent : DerivativeDescent) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_CONDITIONAL_CLOSURE K hFrontdoor
    kx01_maximal_digit_growth_candidate
    kx02_relative_band_extraction_candidate
    hLinear hTaylor hDescent
    kx06_index_cardinality_candidate
    (kx06_lower_candidate K) (kx06_upper_countable_candidate K)

end NumberTheory.FrontdoorSpecialisation2.Kings
