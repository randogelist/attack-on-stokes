import LanglandsAssembly.PoissonLelongTopLevel
import LanglandsAssembly.SoftATierGrandRHArithmeticClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierPoissonLelongArithmeticClosure

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open SoftATierGrandRHArithmeticClosure

/-!
# Soft A-Tier Poisson--Lelong arithmetic closure

This module joins three previously separated formal layers:

* the project-selected `GRAND_RH_PLUS` endpoint;
* global and local Poisson--Lelong spectral conservation;
* the finite prime--Laguerre arithmetic criterion for the explicit automorphic
  skeleton.

The selected Poisson--Lelong package contains adapters and a local-zero
comparison only. It stores no inhabitant of `GRAND_RH_PLUS`, `GRAND_RH`,
`FiniteArithmeticBound`, `GlobalConservation`, `LocalConservation`, or
`RAMANUJAN_GL`.

The forward family-to-arithmetic coverage already belongs to
`SoftATierGrandRHArithmeticClosure.ArithmeticBridgePackage`. A separately
visible reverse coverage is required only for the optional equivalence

`GlobalConservation <-> FiniteArithmeticBound`.

This is Soft A-Tier formal architecture. It is not an unconditional proof claim.
-/

/-- Reverse zero coverage needed to recover a historical family statement from
an arithmetic `GRAND_RH` statement. This is deliberately separate from the
existing forward `HistoricalFamilyCoverage`. -/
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

/--
Selected Poisson--Lelong and local Satake adapters. The place type is part of
this package so any all-place interpretation remains tied to an explicit
coverage choice.
-/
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

/-- Visible potentially A-Tierable PLSI/local bridge package. -/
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
  GLOBAL_PLSI_IDENTITY globalAdapter

/-- Every selected local Satake datum has the PLSI identity. -/
theorem SOFT_A_TIER_LOCAL_PLSI_IDENTITIES :
    ∀ v : Place, PoissonLelong.PLSI (localAdapter v).data :=
  fun v => PLSI_LOCAL_SATAKE_IDENTITY (satakeFamily v) (localAdapter v)

/-- The project GrandRH-plus endpoint yields global PLSI conservation. -/
theorem SOFT_A_TIER_GLOBAL_SPECTRAL_CONSERVATION :
    GlobalConservation globalAdapter :=
  (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    globalAdapter).2
      ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- Local-zero domination converts the project GrandRH-plus endpoint into
finite-place Ramanujan for every explicitly indexed selected place. -/
theorem SOFT_A_TIER_RAMANUJAN_GL :
    RAMANUJAN_GL satakeFamily :=
  GRAND_RH_TO_RAMANUJAN_OF_LOCAL_ZERO_DOMINATION
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    satakeFamily
    plsiArithmeticBridgePackage.localZeroDomination
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- The local PLSI adapters therefore satisfy spectral conservation. -/
theorem SOFT_A_TIER_LOCAL_SPECTRAL_CONSERVATION :
    LocalConservation localAdapter :=
  (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
    satakeFamily localAdapter).2 SOFT_A_TIER_RAMANUJAN_GL

/-- Global and local PLSI conservation hold simultaneously for the selected
project family and selected local place system. -/
theorem SOFT_A_TIER_GLOBAL_LOCAL_PLSI_CONSERVATION :
    GLOBAL_LOCAL_PLSI_CONSERVATION globalAdapter localAdapter :=
  (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    satakeFamily globalAdapter localAdapter).2
      ⟨ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS,
        SOFT_A_TIER_RAMANUJAN_GL⟩

/-- Generic forward bridge from global PLSI conservation to the finite
prime--Laguerre arithmetic condition. -/
theorem GLOBAL_CONSERVATION_TO_FINITE_ARITHMETIC_BOUND
    (h : GlobalConservation globalAdapter) :
    FiniteArithmeticBound arithmeticData := by
  have hFamily :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily :=
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      globalAdapter).1 h
  have hArithmetic : GRAND_RH arithmeticData :=
    grandRH_of_historicalFamily
      arithmeticData
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      arithmeticBridgePackage.historicalCoverage
      hFamily
  exact
    (GRAND_RH_iff_finiteArithmeticBound
      arithmeticData arithmeticBridgePackage.equivalenceConditions).1
        hArithmetic

/-- Optional reverse arithmetic coverage. It is not needed for the selected
forward closure or for the selected Ramanujan consequence. -/
structure EquivalenceExtension where
  reverseCoverage :
    ReverseHistoricalFamilyCoverage
      arithmeticData ATierableProjectEndpointAssembly.projectLanglandsFamily

/-- Finite arithmetic control recovers global PLSI conservation under the
explicit reverse coverage. -/
theorem FINITE_ARITHMETIC_BOUND_TO_GLOBAL_CONSERVATION
    (E : EquivalenceExtension)
    (h : FiniteArithmeticBound arithmeticData) :
    GlobalConservation globalAdapter := by
  have hArithmetic : GRAND_RH arithmeticData :=
    (GRAND_RH_iff_finiteArithmeticBound
      arithmeticData arithmeticBridgePackage.equivalenceConditions).2 h
  have hFamily :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily :=
    grandRHPlus_of_arithmeticGrandRH
      arithmeticData
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      E.reverseCoverage
      hArithmetic
  exact
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      globalAdapter).2 hFamily

/-- Exact generic PLSI/arithmetic equivalence under two-sided zero coverage. -/
theorem GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND
    (E : EquivalenceExtension) :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  ⟨GLOBAL_CONSERVATION_TO_FINITE_ARITHMETIC_BOUND,
    FINITE_ARITHMETIC_BOUND_TO_GLOBAL_CONSERVATION E⟩

/-- Visible potentially A-Tierable reverse extension for the selected
replacement-equivalence atlas. -/
axiom equivalenceExtension : EquivalenceExtension

/-- Selected PLSI/arithmetic equivalence. Its reverse dependency remains visible
as `equivalenceExtension`. -/
theorem SOFT_A_TIER_GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND :
    GlobalConservation globalAdapter ↔
      FiniteArithmeticBound arithmeticData :=
  GLOBAL_CONSERVATION_IFF_FINITE_ARITHMETIC_BOUND equivalenceExtension

/-- Finite arithmetic control also yields the selected local Ramanujan endpoint
through the explicit reverse coverage and local-zero domination. -/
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
  exact
    GRAND_RH_TO_RAMANUJAN_OF_LOCAL_ZERO_DOMINATION
      ATierableProjectEndpointAssembly.projectLanglandsFamily
      satakeFamily
      plsiArithmeticBridgePackage.localZeroDomination
      hFamily

/-- Proof-carrying selected PLSI/arithmetic/local consequence bundle. -/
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

/-- Selected proof-carrying consequence object. -/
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

/--
One proposition-level capstone exposing the global PLSI, finite arithmetic,
local Ramanujan, and joint conservation nodes. Custom dependencies remain
visible in the theorem-level audit.
-/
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
