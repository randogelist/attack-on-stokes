import LanglandsAssembly.NativeImports.PLSI
import LanglandsAssembly.NativeImports.Arithmetic
import LanglandsAssembly.SoftATierGrandRHArithmeticClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierPoissonLelongArithmeticClosure

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open SoftATierGrandRHArithmeticClosure

/-!
# Legacy selected Poisson--Lelong arithmetic compatibility surface

The generic Grand-RH/PLSI/Ramanujan and arithmetic implications now live in
`NativeImports.PLSI` and `NativeImports.Arithmetic`.  This module retains only
the selected global/local adapter package, the selected arithmetic bridge, the
optional reverse zero coverage, and the historical theorem names.
-/

/-- Reverse zero coverage needed only for the optional arithmetic-to-family
direction. -/
structure ReverseHistoricalFamilyCoverage
    (A : AutomorphicData) (F : LanglandsFamily) where
  encode : F.Datum → A.Datum
  preserveZero : ∀ (D : F.Datum) (ρ : ℂ),
    F.nontrivialZero D ρ → NontrivialZero A (encode D) ρ

/-- Arithmetic Grand RH transports back to the historical family under exact
reverse zero coverage. -/
theorem grandRHPlus_of_arithmeticGrandRH
    (A : AutomorphicData) (F : LanglandsFamily)
    (R : ReverseHistoricalFamilyCoverage A F)
    (h : GRAND_RH A) : GRAND_RH_PLUS F := by
  intro D ρ hρ
  exact h (R.encode D) ρ (R.preserveZero D ρ hρ)

/-- Selected global/local PLSI and Satake adapter package. -/
structure PLSIArithmeticBridgePackage where
  Place : Type
  satake : Place → SatakeDatum
  globalAdapter :
    GlobalPLSIAdapter
      ATierableProjectEndpointAssembly.projectLanglandsFamily.nontrivialZero
  localAdapter : ∀ v : Place, SatakePLSIAdapter (satake v)
  localZeroDomination :
    LocalZeroDomination
      ATierableProjectEndpointAssembly.projectLanglandsFamily satake

/-- Historical selected PLSI/local bridge package. -/
axiom plsiArithmeticBridgePackage : PLSIArithmeticBridgePackage

/-- Exact selected projections. -/
abbrev Place : Type := plsiArithmeticBridgePackage.Place

abbrev satakeFamily : Place → SatakeDatum :=
  plsiArithmeticBridgePackage.satake

abbrev globalAdapter :
    GlobalPLSIAdapter
      ATierableProjectEndpointAssembly.projectLanglandsFamily.nontrivialZero :=
  plsiArithmeticBridgePackage.globalAdapter

abbrev localAdapter : ∀ v : Place, SatakePLSIAdapter (satakeFamily v) :=
  plsiArithmeticBridgePackage.localAdapter

/-- Every selected completed global datum has the PLSI identity. -/
theorem SOFT_A_TIER_GLOBAL_PLSI_IDENTITIES :
    ∀ D, PoissonLelong.PLSI (globalAdapter.data D) :=
  NativeImports.GLOBAL_PLSI_IDENTITY_OF_ADAPTER
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    globalAdapter

/-- Every selected local Satake datum has the PLSI identity. -/
theorem SOFT_A_TIER_LOCAL_PLSI_IDENTITIES :
    ∀ v : Place, PoissonLelong.PLSI (localAdapter v).data :=
  fun v => PLSI_LOCAL_SATAKE_IDENTITY (satakeFamily v) (localAdapter v)

/-- The selected project Grand-RH-plus endpoint yields global conservation. -/
theorem SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION :
    GlobalConservation globalAdapter :=
  NativeImports.GRAND_RH_PLUS_TO_GLOBAL_PLSI_CONSERVATION
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    globalAdapter
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- The selected local-zero domination yields finite-place Ramanujan. -/
theorem SOFT_A_TIER_RAMANUJAN_GL :
    RAMANUJAN_GL satakeFamily :=
  NativeImports.GRAND_RH_PLUS_TO_RAMANUJAN
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    satakeFamily
    plsiArithmeticBridgePackage.localZeroDomination
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- The selected local adapters satisfy spectral conservation. -/
theorem SOFT_A_TIER_LOCAL_SPECTRAL_CONSERVATION :
    LocalConservation localAdapter :=
  NativeImports.GRAND_RH_PLUS_TO_LOCAL_PLSI_CONSERVATION
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    satakeFamily localAdapter
    plsiArithmeticBridgePackage.localZeroDomination
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- Global and local PLSI conservation hold simultaneously. -/
theorem SOFT_A_TIER_GLOBAL_LOCAL_PLSI_CONSERVATION :
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  NativeImports.GRAND_RH_PLUS_TO_GLOBAL_LOCAL_PLSI_CONSERVATION
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    satakeFamily globalAdapter localAdapter
    plsiArithmeticBridgePackage.localZeroDomination
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- Global conservation gives the selected finite arithmetic bound. -/
theorem GLOBAL_CONSERVATION_TO_FINITE_ARITHMETIC_BOUND
    (h : GlobalConservation globalAdapter) :
    FiniteArithmeticBound arithmeticData := by
  have hFamily :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      globalAdapter).1 h
  exact NativeImports.GRAND_RH_PLUS_TO_FINITE_ARITHMETIC_BOUND
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    arithmeticBridgePackage.strict hFamily

/-- Optional reverse arithmetic coverage. -/
structure EquivalenceExtension where
  reverseCoverage :
    ReverseHistoricalFamilyCoverage
      arithmeticData ATierableProjectEndpointAssembly.projectLanglandsFamily

/-- Finite arithmetic control recovers global conservation under reverse
coverage. -/
theorem FINITE_ARITHMETIC_BOUND_TO_GLOBAL_CONSERVATION
    (E : EquivalenceExtension)
    (h : FiniteArithmeticBound arithmeticData) :
    GlobalConservation globalAdapter := by
  have hArithmetic : GRAND_RH arithmeticData :=
    (NativeImports.ARITHMETIC_GRAND_RH_IFF_FINITE_BOUND
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      arithmeticBridgePackage.strict).2 h
  have hFamily :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily :=
    grandRHPlus_of_arithmeticGrandRH
      arithmeticData
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      E.reverseCoverage hArithmetic
  exact
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      globalAdapter).2 hFamily

/-- Exact selected PLSI/arithmetic equivalence under two-sided zero coverage. -/
theorem GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND
    (E : EquivalenceExtension) :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  ⟨GLOBAL_CONSERVATION_TO_FINITE_ARITHMETIC_BOUND,
    FINITE_ARITHMETIC_BOUND_TO_GLOBAL_CONSERVATION E⟩

/-- Historical selected reverse extension. -/
axiom equivalenceExtension : EquivalenceExtension

/-- Historical selected PLSI/arithmetic equivalence. -/
theorem SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND equivalenceExtension

/-- Finite arithmetic control yields the selected local Ramanujan endpoint. -/
theorem FINITE_ARITHMETIC_BOUND_TO_RAMANUJAN_GL
    (E : EquivalenceExtension)
    (h : FiniteArithmeticBound arithmeticData) :
    RAMANUJAN_GL satakeFamily := by
  have hGlobal : GlobalConservation globalAdapter :=
    FINITE_ARITHMETIC_BOUND_TO_GLOBAL_CONSERVATION E h
  have hFamily :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      globalAdapter).1 hGlobal
  exact NativeImports.GRAND_RH_PLUS_TO_RAMANUJAN
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    satakeFamily
    plsiArithmeticBridgePackage.localZeroDomination
    hFamily

/-- Proof-carrying selected consequence bundle. -/
structure FormalProperties where
  projectGrandRHPlus :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily
  arithmeticGrandRH : GRAND_RH arithmeticData
  finiteArithmeticBound : FiniteArithmeticBound arithmeticData
  globalPLSI : ∀ D, PoissonLelong.PLSI (globalAdapter.data D)
  localPLSI : ∀ v : Place, PoissonLelong.PLSI (localAdapter v).data
  globalConservation : GlobalConservation globalAdapter
  ramanujan : RAMANUJAN_GL satakeFamily
  localConservation : LocalConservation localAdapter
  globalLocalConservation :
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter
  conservationIffFiniteArithmeticBound :
    GlobalConservation globalAdapter ↔ FiniteArithmeticBound arithmeticData

/-- Historical selected proof-carrying consequence object. -/
def formalProperties : FormalProperties where
  projectGrandRHPlus :=
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS
  arithmeticGrandRH := SOFT_A_TIER_ARITHMETIC_GRAND_RH
  finiteArithmeticBound := SOFT_A_TIER_FINITE_ARITHMETIC_BOUND
  globalPLSI := SOFT_A_TIER_GLOBAL_PLSI_IDENTITIES
  localPLSI := SOFT_A_TIER_LOCAL_PLSI_IDENTITIES
  globalConservation := SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION
  ramanujan := SOFT_A_TIER_RAMANUJAN_GL
  localConservation := SOFT_A_TIER_LOCAL_SPECTRAL_CONSERVATION
  globalLocalConservation := SOFT_A_TIER_GLOBAL_LOCAL_PLSI_CONSERVATION
  conservationIffFiniteArithmeticBound :=
    SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND

/-- Historical proposition-level capstone. -/
theorem SOFT_A_TIER_PLSI_ARITHMETIC_RAMANUJAN_CLOSURE :
    GlobalConservation globalAdapter ∧
    FiniteArithmeticBound arithmeticData ∧
    RAMANUJAN_GL satakeFamily ∧
    LocalConservation localAdapter ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  ⟨formalProperties.globalConservation,
    formalProperties.finiteArithmeticBound,
    formalProperties.ramanujan,
    formalProperties.localConservation,
    formalProperties.globalLocalConservation⟩

end SoftATierPoissonLelongArithmeticClosure
end LanglandsAssembly
