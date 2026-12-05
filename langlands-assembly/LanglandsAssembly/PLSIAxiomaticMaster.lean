import LanglandsAssembly.PLSIHVRSatakeTransport
import LanglandsAssembly.PLSIAHVRPNTExhaustion
import LanglandsAssembly.GrandRHArithmeticSkeleton

set_option autoImplicit false
noncomputable section
namespace LanglandsAssembly.PLSIAxiomatic
open PoissonLelongTopLevel
open ATierGrandRHStructural

theorem PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS
    (A : IdentityPackage) (F : LanglandsFamily)
    (G : GlobalPLSIAdapter F.nontrivialZero) :
    (GlobalConservation G ↔ FamilyCayleyZeroLoss A F) ∧
    (GlobalConservation G ↔ FamilyCayleySaturation A F) ∧
    (GlobalConservation G ↔ FamilyCayleyUnitEnergyPreservation A F) ∧
    (GlobalConservation G ↔ FamilyAllSlopeQQRH F) ∧
    (GlobalConservation G ↔ FamilyCofinalSlopeQQRH F) := by
  have h := PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G
  exact ⟨h.trans (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F),
    h.trans (GRAND_RH_PLUS_iff_familyCayleySaturation A F),
    h.trans (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation A F),
    h.trans (GRAND_RH_PLUS_iff_familyAllSlopeQQRH A F),
    h.trans (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH A F)⟩

/-- Both directions of zero coverage are necessary for the prime-Laguerre
equivalence, even with an existing one-way historical-family adapter. -/
structure ArithmeticPLSIAlignment
    (A : GrandRHArithmeticSkeleton.AutomorphicData) (F : LanglandsFamily) where
  forward : GrandRHArithmeticSkeleton.HistoricalFamilyCoverage A F
  decode : F.Datum → A.Datum
  preserveZero : ∀ D ρ, F.nontrivialZero D ρ →
    GrandRHArithmeticSkeleton.NontrivialZero A (decode D) ρ

theorem GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
    (A : GrandRHArithmeticSkeleton.AutomorphicData) (F : LanglandsFamily)
    (J : ArithmeticPLSIAlignment A F) :
    GRAND_RH_PLUS F ↔ GrandRHArithmeticSkeleton.GRAND_RH A := by
  constructor
  · exact GrandRHArithmeticSkeleton.grandRH_of_historicalFamily A F J.forward
  · intro h D ρ hρ
    exact h (J.decode D) ρ (J.preserveZero D ρ hρ)

theorem PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND
    (A : GrandRHArithmeticSkeleton.AutomorphicData) (F : LanglandsFamily)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (J : ArithmeticPLSIAlignment A F)
    (E : GrandRHArithmeticSkeleton.EquivalenceConditions A) :
    GlobalConservation G ↔ GrandRHArithmeticSkeleton.FiniteArithmeticBound A :=
  (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G).trans
    ((GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH A F J).trans
      (GrandRHArithmeticSkeleton.GRAND_RH_iff_finiteArithmeticBound A E))

theorem GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT
    (H : HVRPositiveResolvent) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (T : HVRSatakeCofinalTransport H F S)
    (hU : ∀ v, CentralCharacterUnitary (S v)) :
    GlobalConservation G ↔ GLOBAL_LOCAL_PLSI_CONSERVATION G L := by
  constructor
  · intro hg
    have hr := GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT H F S T hU
      ((PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G).mp hg)
    exact ⟨hg, (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL S L).mpr hr⟩
  · intro h
    exact h.1

theorem PLSI_HVR_LANGLANDS_RAMANUJAN_MASTER_EQUIVALENCE
    (H : HVRPositiveResolvent) {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.FullEquivalenceConditions A)
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter C.forward.langlandsFamily.nontrivialZero)
    (U : GlobalPLSIAdapter C.forward.universalFamily.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (T : HVRSatakeCofinalTransport H C.forward.langlandsFamily S)
    (hU : ∀ v, CentralCharacterUnitary (S v)) :
    (DEDEKIND_RH C.forward.dedekindFamily ↔
      UNIVERSAL_RH_PLUS C.forward.universalFamily) ∧
    (UNIVERSAL_RH_PLUS C.forward.universalFamily ↔
      GRAND_RH_PLUS C.forward.langlandsFamily) ∧
    (UNIVERSAL_RH_PLUS C.forward.universalFamily ↔ GlobalConservation U) ∧
    (GRAND_RH_PLUS C.forward.langlandsFamily ↔ GlobalConservation G) ∧
    (GlobalConservation G ↔ GLOBAL_LOCAL_PLSI_CONSERVATION G L) ∧
    (GLOBAL_LOCAL_PLSI_CONSERVATION G L ↔
      GRAND_RH_PLUS C.forward.langlandsFamily ∧ RAMANUJAN_GL S) := by
  let chain := C.fullEquivalenceChain
  exact ⟨(chain.universalRHPlus_iff_dedekindRH).symm,
    chain.universalRHPlus_iff_grandRHPlus,
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH C.forward.universalFamily U).symm,
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH C.forward.langlandsFamily G).symm,
    GLOBAL_PLSI_IFF_GLOBAL_LOCAL_OF_HVR_TRANSPORT H C.forward.langlandsFamily S G L T hU,
    GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
      C.forward.langlandsFamily S G L⟩

/-- Two independent input routes. No RH or Ramanujan conclusion is an
unconditional new axiom. -/
theorem PLSI_AXIOMATIC_MASTER_CLOSURE
    (H : HVRPositiveResolvent) {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.FullEquivalenceConditions A)
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter C.forward.langlandsFamily.nontrivialZero)
    (U : GlobalPLSIAdapter C.forward.universalFamily.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (T : HVRSatakeCofinalTransport H C.forward.langlandsFamily S)
    (hU : ∀ v, CentralCharacterUnitary (S v))
    {AH : PrincipalAHVR} {AP : PrincipalAHVRPNT}
    {E : AHVRPNTFamilyExtension G AH AP}
    (W : WeightedArithmeticReadout E)
    (h : DEDEKIND_RH C.forward.dedekindFamily ∨ AHVRPNTUniversalResolventExhaustion W) :
    DEDEKIND_RH C.forward.dedekindFamily ∧
    UNIVERSAL_RH_PLUS C.forward.universalFamily ∧
    GRAND_RH_PLUS C.forward.langlandsFamily ∧
    RAMANUJAN_GL S ∧ GlobalConservation U ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION G L := by
  have hg : GRAND_RH_PLUS C.forward.langlandsFamily := by
    cases h with
    | inl hd =>
      exact PotentiallyATierableUniversalClosure.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C.forward hd
    | inr ha =>
      exact (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH C.forward.langlandsFamily G).mp
        ((AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI W).mp ha)
  have hd := C.fullEquivalenceChain.grandRHPlus_iff_dedekindRH.mp hg
  have hu := C.fullEquivalenceChain.universalRHPlus_iff_grandRHPlus.mpr hg
  have hr := GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
    H C.forward.langlandsFamily S T hU hg
  exact ⟨hd, hu, hg, hr,
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH C.forward.universalFamily U).mpr hu,
    (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
      C.forward.langlandsFamily S G L).mpr ⟨hg, hr⟩⟩

abbrev selectedConditions :=
  PotentiallyATierableUniversalClosure.selectedFullEquivalenceConditions
abbrev registeredHVR : HVRPositiveResolvent :=
  ATierableAxiomEndpoints.A_TIERABLE_HVR_RESOLVENT_ENDPOINT
abbrev registeredAHVR : PrincipalAHVR :=
  ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT
abbrev registeredAHVRPNT : PrincipalAHVRPNT :=
  ATierableAxiomEndpoints.A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT

theorem REGISTERED_PLSI_HVR_MASTER_EQUIVALENCE
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter selectedConditions.forward.langlandsFamily.nontrivialZero)
    (U : GlobalPLSIAdapter selectedConditions.forward.universalFamily.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (T : HVRSatakeCofinalTransport registeredHVR selectedConditions.forward.langlandsFamily S)
    (hU : ∀ v, CentralCharacterUnitary (S v)) :
    (DEDEKIND_RH selectedConditions.forward.dedekindFamily ↔
      UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily) ∧
    (UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily ↔
      GRAND_RH_PLUS selectedConditions.forward.langlandsFamily) ∧
    (UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily ↔ GlobalConservation U) ∧
    (GRAND_RH_PLUS selectedConditions.forward.langlandsFamily ↔ GlobalConservation G) ∧
    (GlobalConservation G ↔ GLOBAL_LOCAL_PLSI_CONSERVATION G L) ∧
    (GLOBAL_LOCAL_PLSI_CONSERVATION G L ↔
      GRAND_RH_PLUS selectedConditions.forward.langlandsFamily ∧ RAMANUJAN_GL S) :=
  PLSI_HVR_LANGLANDS_RAMANUJAN_MASTER_EQUIVALENCE
    registeredHVR selectedConditions S G U L T hU

theorem REGISTERED_AHVRPNT_EXHAUSTION_IFF_GRAND_RH
    (G : GlobalPLSIAdapter selectedConditions.forward.langlandsFamily.nontrivialZero)
    (E : AHVRPNTFamilyExtension G registeredAHVR registeredAHVRPNT)
    (W : WeightedArithmeticReadout E) :
    AHVRPNTUniversalResolventExhaustion W ↔
      GRAND_RH_PLUS selectedConditions.forward.langlandsFamily :=
  (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI W).trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH selectedConditions.forward.langlandsFamily G)

theorem REGISTERED_PLSI_AXIOMATIC_MASTER_CLOSURE
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter selectedConditions.forward.langlandsFamily.nontrivialZero)
    (U : GlobalPLSIAdapter selectedConditions.forward.universalFamily.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (T : HVRSatakeCofinalTransport registeredHVR selectedConditions.forward.langlandsFamily S)
    (hU : ∀ v, CentralCharacterUnitary (S v))
    (E : AHVRPNTFamilyExtension G registeredAHVR registeredAHVRPNT)
    (W : WeightedArithmeticReadout E)
    (h : DEDEKIND_RH selectedConditions.forward.dedekindFamily ∨
      AHVRPNTUniversalResolventExhaustion W) :
    DEDEKIND_RH selectedConditions.forward.dedekindFamily ∧
    UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily ∧
    GRAND_RH_PLUS selectedConditions.forward.langlandsFamily ∧
    RAMANUJAN_GL S ∧ GlobalConservation U ∧
    GLOBAL_LOCAL_PLSI_CONSERVATION G L :=
  PLSI_AXIOMATIC_MASTER_CLOSURE registeredHVR selectedConditions S G U L T hU W h

/-- A separately chosen Dedekind endpoint is not silently identified with
the master selected family. Exact zero-preserving coverage is required. -/
structure RegisteredDedekindCoverage where
  embed : selectedConditions.forward.dedekindFamily.Field →
    ATierableAxiomEndpoints.endpointBatch.dedekindRH.family.Field
  preserve : ∀ D ρ, selectedConditions.forward.dedekindFamily.nontrivialZero D ρ →
    ATierableAxiomEndpoints.endpointBatch.dedekindRH.family.nontrivialZero (embed D) ρ

theorem REGISTERED_DEDEKIND_RH_SUPPLIES_MASTER_ANCHOR
    (J : RegisteredDedekindCoverage) :
    DEDEKIND_RH selectedConditions.forward.dedekindFamily := by
  intro D ρ hρ
  exact ATierableAxiomEndpoints.A_TIERABLE_DEDEKIND_RH_ENDPOINT
    (J.embed D) ρ (J.preserve D ρ hρ)

end LanglandsAssembly.PLSIAxiomatic
