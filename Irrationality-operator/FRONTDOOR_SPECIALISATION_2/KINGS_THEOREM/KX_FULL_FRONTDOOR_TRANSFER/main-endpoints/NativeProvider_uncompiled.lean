import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.«main-endpoints».ConditionalProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.supplication_03.ParentProvider_uncompiled

/-! KX07 source candidate. Native work evidence is required separately. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Discharge the local KX07 parent input. Only the exact public upstream
node outputs are retained as arguments; those belong to KX01, KX05, KX06. -/
theorem kx07_native_of_upstream
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (h₁ : KX01Endpoint) (h₅ : KX05Endpoint K) (h₆ : KX06 K) :
    KINGS_THEOREM_TARGET K :=
  kx07_endpoint_of_nodes K kx07_parent_native h₁ h₅ h₆

end NumberTheory.FrontdoorSpecialisation2.Kings
