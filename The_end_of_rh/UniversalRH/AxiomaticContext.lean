import UniversalRH.CanonicalFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.RHAxioms

open LanglandsAssembly
open TheEndOfRH

/-- RHAX00: fixed represented family-data context. A data declaration,
not RH, and not a proof of complete literal arithmetic realization. -/
axiom RHAX00_FAMILY_DATA : RHFamilyData

/-- Use the genuine analytic continuation carrier for Dedekind zeta. -/
def selectedFamilies : RHFamilyData :=
  { RHAX00_FAMILY_DATA with dedekind := literalDedekindFamily }

/-- Fix the tagged Universal family before the root RH hypothesis.
No RH or Master proof on an earlier family is extended to this one. -/
def selectedUniversal : UniversalCompletedLFamily :=
  canonicalDownwardFamily literalDirichletFamily selectedFamilies

/-- Grand coverage is the tagged inclusion, not an admitted axiom. -/
def selectedGrandEmbedding :
    GrandSubfamilyEmbedding selectedFamilies.grand selectedUniversal where
  embed := fun D =>
    taggedFamilyInclusion
      (downwardTagFamily literalDirichletFamily selectedFamilies) .grand D
  zero_preserving := by
    intro D ρ hz
    exact hz

/-- Direct covered motivic specialization, for the represented family. -/
theorem selectedMotivicCover :
    ZeroCover selectedFamilies.motivic.marked selectedUniversal :=
  canonicalMotivicCover literalDirichletFamily selectedFamilies

end TheEndOfRH.RHAxioms
