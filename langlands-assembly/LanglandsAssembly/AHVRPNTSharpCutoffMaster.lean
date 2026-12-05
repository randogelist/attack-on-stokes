import LanglandsAssembly.AHVRPNTSharpCutoffDuality

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.AHVRPNTSharpCutoff

open PoissonLelongTopLevel PLSIAxiomatic

abbrev registeredDirichlet :=
  ATierableAxiomEndpoints.A_TIERABLE_DIRICHLET_GRH_IDENTITY_ENDPOINT

/-- The registry's primitive-GRH proposition is abstract. The literal
Mathlib character predicate must be matched before it can enter that atlas. -/
structure LiteralDirichletIdentification : Prop where
  exact : PoissonLelong.PrimitiveDirichletGRH ↔
    registeredDirichlet.closure.primitiveGRH

/-- Reuse the already-defined three Dedekind-facing bridge types, rather
than assert that Dirichlet GRH proves all-field Dedekind RH unconditionally. -/
abbrev DirichletBridges :=
  DirichletDedekindBridgePackage registeredDirichlet.closure
    selectedConditions.forward.dedekindFamily

theorem LITERAL_GRH_TO_REGISTERED_DEDEKIND
    (I : LiteralDirichletIdentification) (B : DirichletBridges)
    (h : PoissonLelong.PrimitiveDirichletGRH) :
    DEDEKIND_RH selectedConditions.forward.dedekindFamily := by
  have hp := I.exact.mp h
  have hf := registeredDirichlet.closure.primitiveGRH_iff_finiteFactorizationGRH.mp hp
  have hc := B.finiteFactorization_iff_cyclotomicDedekindRH.mp hf
  have ha := B.cyclotomicDedekindRH_iff_abelianQDedekindRH.mp hc
  exact B.abelianQDedekindRH_iff_allDedekindRH.mp ha

theorem LITERAL_GRH_IFF_REGISTERED_DEDEKIND
    (I : LiteralDirichletIdentification) (B : DirichletBridges) :
    PoissonLelong.PrimitiveDirichletGRH ↔
      DEDEKIND_RH selectedConditions.forward.dedekindFamily := by
  constructor
  · exact LITERAL_GRH_TO_REGISTERED_DEDEKIND I B
  · intro h
    have ha := B.abelianQDedekindRH_iff_allDedekindRH.mpr h
    have hc := B.cyclotomicDedekindRH_iff_abelianQDedekindRH.mpr ha
    have hf := B.finiteFactorization_iff_cyclotomicDedekindRH.mpr hc
    exact I.exact.mpr
      (registeredDirichlet.closure.primitiveGRH_iff_finiteFactorizationGRH.mpr hf)

structure SharpCutoffMasterConditions where
  character : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → CharacterSharpCutoffProviders χ
  dirichletIdentification : LiteralDirichletIdentification
  dirichletBridges : DirichletBridges
  globalAdapter : GlobalPLSIAdapter selectedConditions.forward.langlandsFamily.nontrivialZero
  universalAdapter : GlobalPLSIAdapter selectedConditions.forward.universalFamily.nontrivialZero
  Place : Type
  satake : Place → SatakeDatum
  localAdapter : ∀ v, SatakePLSIAdapter (satake v)
  hvrTransport : HVRSatakeCofinalTransport registeredHVR
    selectedConditions.forward.langlandsFamily satake
  centralCharacterUnitary : ∀ v, CentralCharacterUnitary (satake v)

structure MasterConclusions (C : SharpCutoffMasterConditions) : Prop where
  primitiveGRH : PoissonLelong.PrimitiveDirichletGRH
  registeredPrimitiveGRH : registeredDirichlet.closure.primitiveGRH
  finiteFactorizationGRH : registeredDirichlet.closure.finiteDirichletFactorizationGRH
  dedekindRH : DEDEKIND_RH selectedConditions.forward.dedekindFamily
  grandRH : GRAND_RH_PLUS selectedConditions.forward.langlandsFamily
  universalRH : UNIVERSAL_RH_PLUS selectedConditions.forward.universalFamily
  globalConservation : GlobalConservation C.globalAdapter
  universalConservation : GlobalConservation C.universalAdapter
  ramanujan : RAMANUJAN_GL C.satake
  localConservation : LocalConservation C.localAdapter
  globalLocalConservation : GLOBAL_LOCAL_PLSI_CONSERVATION C.globalAdapter C.localAdapter

/-- The sole arithmetic premise is the exact AHVRPNT reconstruction.
Every extra analytic and cross-family condition is visible in C. No
Dedekind-RH inhabitant, historical target axiom, or ARE premise is used. -/
theorem AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE
    (C : SharpCutoffMasterConditions) (h : AHVRPNT_UNCONDITIONAL) :
    MasterConclusions C := by
  have hp := AHVRPNT_SHARP_CUTOFF_TO_GRH C.character h
  have hreg := C.dirichletIdentification.exact.mp hp
  have hfinite := registeredDirichlet.closure.primitiveGRH_iff_finiteFactorizationGRH.mp hreg
  have hd := LITERAL_GRH_TO_REGISTERED_DEDEKIND
    C.dirichletIdentification C.dirichletBridges hp
  have hg := selectedConditions.fullEquivalenceChain.grandRHPlus_iff_dedekindRH.mpr hd
  have hu := selectedConditions.fullEquivalenceChain.universalRHPlus_iff_grandRHPlus.mpr hg
  have hglobal := (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    selectedConditions.forward.langlandsFamily C.globalAdapter).mpr hg
  have huniversal := (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    selectedConditions.forward.universalFamily C.universalAdapter).mpr hu
  have hr := GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
    registeredHVR selectedConditions.forward.langlandsFamily C.satake
    C.hvrTransport C.centralCharacterUnitary hg
  have hl := (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL C.satake C.localAdapter).mpr hr
  exact ⟨hp, hreg, hfinite, hd, hg, hu, hglobal, huniversal, hr, hl, ⟨hglobal, hl⟩⟩

/-- Selected Soft-A investigation closure from the user-admitted literal
AHVRPNT axiom and the exact existing project endpoint projections. -/
theorem REGISTERED_AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE
    (C : SharpCutoffMasterConditions) : MasterConclusions C :=
  AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE C ahvrpntUnconditional

/-- The old ARE condition can now be received as a consequence, not an input,
when its independent analytic decomposition/readout data are supplied. -/
theorem AHVRPNT_SHARP_CUTOFF_TO_ARE
    (C : SharpCutoffMasterConditions) (h : AHVRPNT_UNCONDITIONAL)
    (E : AHVRPNTFamilyExtension C.globalAdapter registeredAHVR registeredAHVRPNT)
    (W : WeightedArithmeticReadout E) :
    AHVRPNTUniversalResolventExhaustion W :=
  (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI W).mpr
    (AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE C h).globalConservation

/-- The receiving end also preserves the master equivalence atlas, without
an independent target-RH inhabitant. -/
theorem AHVRPNT_DIRICHLET_DEDEKIND_GRAND_EQUIVALENCE
    (C : SharpCutoffMasterConditions) :
    PoissonLelong.PrimitiveDirichletGRH ↔
      GRAND_RH_PLUS selectedConditions.forward.langlandsFamily :=
  (LITERAL_GRH_IFF_REGISTERED_DEDEKIND
    C.dirichletIdentification C.dirichletBridges).trans
    selectedConditions.fullEquivalenceChain.grandRHPlus_iff_dedekindRH.symm


/-- The reduced master conditions replace the abstract duality provider by
the actual continuous-functional construction in AHVRPNTSharpCutoffDuality.
All other analytic and cross-family conditions remain visible. -/
structure SharpCutoffMasterConditionsWithoutDuality where
  character : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → CharacterSharpCutoffProvidersWithoutDuality χ
  dirichletIdentification : LiteralDirichletIdentification
  dirichletBridges : DirichletBridges
  globalAdapter : GlobalPLSIAdapter selectedConditions.forward.langlandsFamily.nontrivialZero
  universalAdapter : GlobalPLSIAdapter selectedConditions.forward.universalFamily.nontrivialZero
  Place : Type
  satake : Place → SatakeDatum
  localAdapter : ∀ v, SatakePLSIAdapter (satake v)
  hvrTransport : HVRSatakeCofinalTransport registeredHVR
    selectedConditions.forward.langlandsFamily satake
  centralCharacterUnitary : ∀ v, CentralCharacterUnitary (satake v)

/-- Expand reduced conditions without assuming any additional mathematical
claim: the duality field is constructed from the finite response. -/
def SharpCutoffMasterConditionsWithoutDuality.expand
    (C : SharpCutoffMasterConditionsWithoutDuality) : SharpCutoffMasterConditions where
  character q _ χ hp := (C.character q χ hp).expand
  dirichletIdentification := C.dirichletIdentification
  dirichletBridges := C.dirichletBridges
  globalAdapter := C.globalAdapter
  universalAdapter := C.universalAdapter
  Place := C.Place
  satake := C.satake
  localAdapter := C.localAdapter
  hvrTransport := C.hvrTransport
  centralCharacterUnitary := C.centralCharacterUnitary

theorem AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE
    (C : SharpCutoffMasterConditionsWithoutDuality) (h : AHVRPNT_UNCONDITIONAL) :
    MasterConclusions C.expand :=
  AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE C.expand h

theorem REGISTERED_AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE
    (C : SharpCutoffMasterConditionsWithoutDuality) :
    MasterConclusions C.expand :=
  AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE C ahvrpntUnconditional

#print axioms AHVRPNT_APPROX_RESPONSE_CONTINUOUS
#print axioms actualLocalDualityProvider
#print axioms AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY
#print axioms AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE
#print axioms REGISTERED_AHVRPNT_NATIVE_DUALITY_MASTER_CLOSURE

-- These are native compiler-facing audits, not assistant-local execution.
#print axioms AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS
#print axioms CONTRACTING_PREFIX_ENVELOPE_BOUNDED
#print axioms MOVING_ABSCISSA_CANCELLATION_TRANSFER
#print axioms SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY
#print axioms HARMONIC_EXTENSION_TO_ZERO_EXCLUSION
#print axioms AHVRPNT_SHARP_CUTOFF_TO_GRH
#print axioms AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE
#print axioms REGISTERED_AHVRPNT_SHARP_CUTOFF_MASTER_CLOSURE

end LanglandsAssembly.AHVRPNTSharpCutoff
