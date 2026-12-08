import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».ConditionalProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».NativeProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.«main-endpoints».NativeProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».NativeProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».NativeProvider

/-! Additive KX05 upstream assembly, PREPARED_UNCOMPILED.
This consumes the actual KX01--KX04 source candidates and the existing KX05
provider. The previous standalone KX05 target, its request, and the historical
aligned work-pass receipt remain unchanged. No native work pass, imported-axiom
audit, final certification, or unconditional KINGS theorem is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- KX05 endpoint assembled from the upstream source candidates. The signature
has no external mathematical proof argument; imported dependencies still
require their own native work check and certification. -/
theorem KX05_upstream_candidate
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    KX05Endpoint K :=
  kx05_endpoint_of_fibers K
    (kx04_native (kx03_endpoint_of_bridge kx01_native kx02_native kx03_native))

end NumberTheory.FrontdoorSpecialisation2.Kings
