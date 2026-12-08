import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_01.PolynomialCountability_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».ConditionalProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_01.FullCodeAdmission_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Exclusion

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- The older uniform-real receiver now factors through the new full-code
endpoint and the already compiled coarse exceptional-set transfer. -/
theorem kx05_exclusion_from_fibers (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hAdmit : FullCodeAdmission) (hFib : KX04) : UniformAlgebraicIndependence K :=
  coarse_kx05_uniform K hAdmit (kx05_endpoint_of_fibers K hFib)

end NumberTheory.FrontdoorSpecialisation2.Kings
