import LanglandsAssembly.SoftATierGrandRHArithmeticClosure
import LanglandsAssembly.UniversalGrandRHBridge

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierUniversalArithmeticClosure

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton

/-!
# Soft A-Tier Universal and arithmetic closure

This module joins three already separated investigation layers:

* the project-selected `GRAND_RH_PLUS` endpoint assembled from the project's
  A-Tierable endpoint package;
* the Universal completed-L Cayley-zero-loss node;
* the finite prime--Laguerre arithmetic realization and its all-automorphic
  universe.

The new Universal package contains only a completed-L family and a
Grand-to-Universal Cayley transport.  It stores no inhabitant of
`GRAND_RH_PLUS`, `UNIVERSAL_RH_PLUS`, arithmetic `GRAND_RH`, or
`FiniteArithmeticBound`.

The generic constructor below takes project `GRAND_RH_PLUS` as an explicit
argument.  The selected Soft A-Tier object supplies that argument only through
`ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS`.  Thus the
formal consequences are available for replacement and further investigation
without being classified as an unconditional proof.
-/

/-- The project Cayley identity package used across all three layers. -/
abbrev cayleyIdentities : IdentityPackage :=
  ATierableProjectEndpointAssembly.cayleyIdentities

/--
Potentially A-Tierable Universal bridge data for the exact project Langlands
family.  No RH-level proposition is a field.
-/
structure UniversalBridgePackage where
  universalFamily : UniversalCompletedLFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      cayleyIdentities
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      universalFamily

/--
Visible selected Universal bridge package.  Replacing this axiom requires an
exact completed-L provider and a proof of the displayed Cayley transport, not a
direct RH target axiom.
-/
axiom universalBridgePackage : UniversalBridgePackage

/-- The selected Universal completed-L family. -/
abbrev universalFamily : UniversalCompletedLFamily :=
  universalBridgePackage.universalFamily

/--
All forward formal properties produced from one explicit project
`GRAND_RH_PLUS` argument.
-/
structure FormalProperties where
  projectGrandRHPlus :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily
  projectAllSlopeQQRH :
    FamilyAllSlopeQQRH ATierableProjectEndpointAssembly.projectLanglandsFamily
  projectCofinalSlopeQQRH :
    FamilyCofinalSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily
  projectCayleyZeroLoss :
    FamilyCayleyZeroLoss
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily
  projectCayleySaturation :
    FamilyCayleySaturation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily
  projectCayleyUnitEnergyPreservation :
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily
  universalRHPlus : UNIVERSAL_RH_PLUS universalFamily
  universalCayleyZeroLoss :
    UniversalCayleyZeroLoss cayleyIdentities universalFamily
  arithmeticGrandRH :
    GRAND_RH SoftATierGrandRHArithmeticClosure.arithmeticData
  finiteArithmeticBound :
    FiniteArithmeticBound SoftATierGrandRHArithmeticClosure.arithmeticData
  allAutomorphicGrandRH :
    GRAND_RH_on SoftATierGrandRHArithmeticClosure.arithmeticUniverse
  primeLaguerreIdentity :
    PrimeLaguerreIdentity SoftATierGrandRHArithmeticClosure.arithmeticData

/--
Generic forward constructor.  The only RH-level input is the displayed project
`GRAND_RH_PLUS` argument; all remaining requirements are visible bridge-package
fields.
-/
def formalPropertiesOfProjectGrandRHPlus
    (hProject :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily) :
    FormalProperties := by
  let P :
      SoftATierGrandRHClosure.FormalProperties
        cayleyIdentities
        ATierableProjectEndpointAssembly.projectLanglandsFamily :=
    SoftATierGrandRHClosure.formalPropertiesOfGrandRHPlus
      cayleyIdentities hProject
  have hUniversal : UNIVERSAL_RH_PLUS universalFamily :=
    GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
      cayleyIdentities
      universalBridgePackage.grandToUniversalTransport
      hProject
  have hUniversalLoss :
      UniversalCayleyZeroLoss cayleyIdentities universalFamily :=
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      cayleyIdentities universalFamily).1 hUniversal
  have hArithmetic :
      GRAND_RH SoftATierGrandRHArithmeticClosure.arithmeticData :=
    grandRH_of_historicalFamily
      SoftATierGrandRHArithmeticClosure.arithmeticData
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage.historicalCoverage
      hProject
  have hFinite :
      FiniteArithmeticBound
        SoftATierGrandRHArithmeticClosure.arithmeticData :=
    (GRAND_RH_iff_finiteArithmeticBound
      SoftATierGrandRHArithmeticClosure.arithmeticData
      SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage.
        equivalenceConditions).1 hArithmetic
  have hAll :
      GRAND_RH_on SoftATierGrandRHArithmeticClosure.arithmeticUniverse :=
    GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL
      SoftATierGrandRHArithmeticClosure.arithmeticData
      SoftATierGrandRHArithmeticClosure.arithmeticUniverse
      SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage.exactCoverage
      SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage.
        equivalenceConditions.forward
      hFinite
  exact
    { projectGrandRHPlus := hProject
      projectAllSlopeQQRH := P.allSlopeQQRH
      projectCofinalSlopeQQRH := P.cofinalSlopeQQRH
      projectCayleyZeroLoss := P.cayleyZeroLoss
      projectCayleySaturation := P.cayleySaturation
      projectCayleyUnitEnergyPreservation :=
        P.cayleyUnitEnergyPreservation
      universalRHPlus := hUniversal
      universalCayleyZeroLoss := hUniversalLoss
      arithmeticGrandRH := hArithmetic
      finiteArithmeticBound := hFinite
      allAutomorphicGrandRH := hAll
      primeLaguerreIdentity :=
        SoftATierGrandRHArithmeticClosure.
          SOFT_A_TIER_PRIME_LAGUERRE_IDENTITY }

/-- The selected proof-carrying Soft A-Tier consequence object. -/
def formalProperties : FormalProperties :=
  formalPropertiesOfProjectGrandRHPlus
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/--
The selected Universal node is derived through the exact project-family Cayley
transport rather than stored in the bridge package.
-/
theorem SOFT_A_TIER_UNIVERSAL_RH_PLUS :
    UNIVERSAL_RH_PLUS universalFamily :=
  formalProperties.universalRHPlus

/-- The corresponding Universal Cayley-zero-loss endpoint. -/
theorem SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS :
    UniversalCayleyZeroLoss cayleyIdentities universalFamily :=
  formalProperties.universalCayleyZeroLoss

/--
A single capstone exposing the project, Universal, and arithmetic investigation
nodes.  Its custom dependencies remain visible to the theorem-level axiom
audit.
-/
theorem SOFT_A_TIER_UNIVERSAL_ARITHMETIC_CLOSURE :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyAllSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleyZeroLoss
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleySaturation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    UNIVERSAL_RH_PLUS universalFamily ∧
    UniversalCayleyZeroLoss cayleyIdentities universalFamily ∧
    GRAND_RH SoftATierGrandRHArithmeticClosure.arithmeticData ∧
    FiniteArithmeticBound SoftATierGrandRHArithmeticClosure.arithmeticData ∧
    GRAND_RH_on SoftATierGrandRHArithmeticClosure.arithmeticUniverse ∧
    PrimeLaguerreIdentity SoftATierGrandRHArithmeticClosure.arithmeticData := by
  exact
    ⟨formalProperties.projectGrandRHPlus,
      formalProperties.projectAllSlopeQQRH,
      formalProperties.projectCofinalSlopeQQRH,
      formalProperties.projectCayleyZeroLoss,
      formalProperties.projectCayleySaturation,
      formalProperties.projectCayleyUnitEnergyPreservation,
      formalProperties.universalRHPlus,
      formalProperties.universalCayleyZeroLoss,
      formalProperties.arithmeticGrandRH,
      formalProperties.finiteArithmeticBound,
      formalProperties.allAutomorphicGrandRH,
      formalProperties.primeLaguerreIdentity⟩

/-- All three explicit custom input packages, with no target theorem field. -/
structure InputBatch where
  project : ATierableProjectEndpointAssembly.ProjectEndpointAssembly
  arithmetic : SoftATierGrandRHArithmeticClosure.ArithmeticBridgePackage
  universal : UniversalBridgePackage

/-- Selected input registry for replacement work and dependency inspection. -/
def inputBatch : InputBatch where
  project := ATierableProjectEndpointAssembly.projectEndpointAssembly
  arithmetic := SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage
  universal := universalBridgePackage

/-- Public witness for the selected Soft A-Tier input registry. -/
theorem SOFT_A_TIER_UNIVERSAL_ARITHMETIC_INPUT_BATCH :
    Nonempty InputBatch :=
  ⟨inputBatch⟩

end SoftATierUniversalArithmeticClosure
end LanglandsAssembly
