import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».NativeProvider

/-! KX05 standalone source. All upstream conditions remain explicit.
No native work pass is claimed by this new source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Standalone KX05 work-check target. This theorem closes the KX05
provider relative to KX04, not KX04 itself. -/
theorem KX05_native
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFib : KX04) : KX05Endpoint K :=
  kx05_native_of_fibers K hFib

end NumberTheory.FrontdoorSpecialisation2.Kings
