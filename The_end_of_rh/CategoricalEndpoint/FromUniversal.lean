import TheEndOfRH.Providers.Coverage
import CategoricalEndpoint.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- AX05: the real-locus counit is an isomorphism on underlying sets. -/
theorem UNIVERSAL_TO_CATEGORICAL (U : UniversalCompletedLFamily)
    (h : UNIVERSAL_RH U) : UNIVERSAL_CATEGORICAL_ENDPOINT U := by
  constructor
  · intro a b hab
    exact Subtype.ext hab
  · intro p
    exact ⟨⟨p, h p.val.1 p.val.2 p.property⟩, rfl⟩

end TheEndOfRH
