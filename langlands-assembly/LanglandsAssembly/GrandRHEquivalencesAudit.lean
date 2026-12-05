import LanglandsAssembly.GrandRHEquivalences

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural

/-- The Cayley structural adapter is one explicitly named package axiom. -/
example : CayleyAxiomEndpointPackage :=
  cayleyAxiomEndpointPackage

example : IdentityPackage :=
  identities

/-- The generic atlas is theorem-parametric in the structural identities. -/
example (A : IdentityPackage) (F : LanglandsFamily) :
    (GRAND_RH_PLUS F ↔ FamilyAllSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCofinalSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCayleyZeroLoss A F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCayleySaturation A F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCayleyUnitEnergyPreservation A F) :=
  GRAND_RH_PLUS_EQUIVALENCE_ATLAS A F

/-- The lightweight package may instantiate the atlas through the A-Tier adapter. -/
example (F : LanglandsFamily) :
    (GRAND_RH_PLUS F ↔ FamilyAllSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCofinalSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔
      FamilyCayleyZeroLoss ATierGrandRHStructural.identities F) ∧
    (GRAND_RH_PLUS F ↔
      FamilyCayleySaturation ATierGrandRHStructural.identities F) ∧
    (GRAND_RH_PLUS F ↔
      FamilyCayleyUnitEnergyPreservation
        ATierGrandRHStructural.identities F) :=
  A_TIER_GRAND_RH_PLUS_EQUIVALENCE_ATLAS F

/- Keep generic and A-Tier-instantiated dependency boundaries visible. -/
#print axioms LanglandsAssembly.ATierGrandRHStructural.cayleyAxiomEndpointPackage
#print axioms LanglandsAssembly.ATierGrandRHStructural.A_TIER_CAYLEY_STRUCTURAL_PACKAGE
#print axioms LanglandsAssembly.ATierGrandRHStructural.A_TIER_CAYLEY_STRUCTURAL_IDENTITIES
#print axioms LanglandsAssembly.GRAND_RH_PLUS_EQUIVALENCE_ATLAS
#print axioms LanglandsAssembly.A_TIER_GRAND_RH_PLUS_EQUIVALENCE_ATLAS
#print axioms LanglandsAssembly.GRAND_RH_PLUS_iff_familyAllSlopeQQRH
#print axioms LanglandsAssembly.GRAND_RH_PLUS_iff_familyCayleyZeroLoss

end LanglandsAssembly
