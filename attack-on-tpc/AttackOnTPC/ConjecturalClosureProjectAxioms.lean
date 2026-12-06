import AttackOnTPC.ConjecturalClosureExtensions
import AttackOnTPC.ConjecturalClosureLanglands
import AttackOnTPC.AxiomaticFixedAnchor
import AttackOnTPC.WeilShiftedAdmitted
import AttackOnTPC.UniversalRHShiftedEdgeAdmitted
import AttackOnTPC.SignedMinorArcAdmitted

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.AxiomaticReceiver
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.WeilKernel
open AttackOnTPC.WeilShifted
open AttackOnTPC.SignedMinorArc

namespace AttackOnTPC.ConjecturalClosure.ProjectAxioms

/-!
Consecutive TPC closures supplied by the project's existing axiom endpoints.
This module introduces no new axiom. Every unconditional-looking wrapper is
conditional on the existing imported research admissions. Separate receivers
retain the distinct fixed-anchor, Weil, shifted-edge and signed-arc routes.

The exact PLSI master family is kept separate from the older Hypothesized
Universal/Grand/Dedekind family. The numerical joint certificate consumes the
exact master's zero predicate; no unprovided family identification is used.
-/

theorem RECONSTRUCTION_FROM_ANCHOR_ANALYTICS
    (χ : DirichletCharacter ℂ 1)
    (hSummable : AnchorSummable χ) (hWindow : AnchorWindowIdentity χ) :
    ProjectReconstruction χ :=
  ⟨anchor_cutoff_limit χ hSummable,
    fun _ hn => FIXED_ANCHOR_RATIO_READOUT χ hWindow hn⟩

/-- The former broad reconstruction conjecture is supplied by two
already registered analytic project axioms. -/
theorem REGISTERED_ANCHOR_RECONSTRUCTION :
    ProjectReconstruction principalCharacter :=
  RECONSTRUCTION_FROM_ANCHOR_ANALYTICS principalCharacter
    AxiomaticFixedAnchor.AX01_CRITICAL_ANCHOR_SUMMABILITY
    AxiomaticFixedAnchor.AX02_FIXED_ANCHOR_WINDOW_MATCH

theorem REGISTERED_RECONSTRUCTION_CONJECTURE :
    PrincipalReconstructionConjecture :=
  fun _ => REGISTERED_ANCHOR_RECONSTRUCTION

/-- The terminal shifted-pair admission is reused with its exact anchor. -/
theorem REGISTERED_ORDERED_PROJECT_CONJECTURE :
    PrincipalProjectClosureConjecture := by
  intro hSharp hReconstruction
  refine ⟨anchorOfCutoffLimit principalCharacter hSharp hReconstruction.1, rfl, ?_⟩
  change CofinalSpectralPairs principalCharacter (criticalAnchor principalCharacter)
  exact AxiomaticFixedAnchor.AX03_COFINAL_SHIFTED_SPECTRAL_PAIRS

theorem REGISTERED_ANCHOR_CLOSURE_CHAIN : ProjectClosureChain principalCharacter :=
  PROJECT_CLOSURE_CHAIN principalCharacter
    (ahvrpntUnconditional 1 principalCharacter DirichletCharacter.isPrimitive_one_level_one)
    REGISTERED_ANCHOR_RECONSTRUCTION

theorem REGISTERED_ORDERED_PROJECT_CLOSURE : OrderedProjectClosure principalCharacter :=
  REGISTERED_ORDERED_PROJECT_CONJECTURE
    (ahvrpntUnconditional 1 principalCharacter DirichletCharacter.isPrimitive_one_level_one)
    REGISTERED_ANCHOR_RECONSTRUCTION

theorem REGISTERED_TPC_FROM_FIXED_ANCHOR : TwinPrimeConjecture :=
  TPC_OF_PROJECT_CONJECTURES ahvrpntUnconditional
    REGISTERED_RECONSTRUCTION_CONJECTURE REGISTERED_ORDERED_PROJECT_CONJECTURE

/-- One existing anchor-summability axiom also supplies the Weil kernel. -/
theorem REGISTERED_WEIL_SUMMABILITY_FROM_ANCHOR : ZeroKernelSummable :=
  zeroKernelSummable_of_anchor AxiomaticFixedAnchor.AX01_CRITICAL_ANCHOR_SUMMABILITY

theorem REGISTERED_WEIL_READOUT_EXACT : ExactRatioReadout weilReadout :=
  WEIL_EXACT_RATIO_READOUT WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA
    REGISTERED_PRINCIPAL_STRIP_RH

theorem REGISTERED_WEIL_CLOSURE_CHAIN : WeilClosureChain :=
  WEIL_CLOSURE_CHAIN ahvrpntUnconditional REGISTERED_WEIL_SUMMABILITY_FROM_ANCHOR
    WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA REGISTERED_PRINCIPAL_STRIP_RH

/-- Alternative receiver using the independently registered Weil summability
endpoint. It does not need the fixed-anchor window identity. -/
theorem REGISTERED_WEIL_CHAIN_FROM_WEIL_ENDPOINTS : WeilClosureChain :=
  WEIL_CLOSURE_CHAIN ahvrpntUnconditional
    WeilShifted.Admitted.AX_WEIL_ZERO_KERNEL_SUMMABILITY
    WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA REGISTERED_PRINCIPAL_STRIP_RH

theorem REGISTERED_PROJECT_IFF_ORDERED_WEIL :
    OrderedProjectClosure principalCharacter ↔ CofinalOrderedMargin :=
  ORDERED_PROJECT_IFF_ORDERED_WEIL_MARGIN principalCharacter
    DirichletCharacter.isPrimitive_one_level_one ahvrpntUnconditional
    REGISTERED_ANCHOR_RECONSTRUCTION REGISTERED_WEIL_SUMMABILITY_FROM_ANCHOR
    WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA REGISTERED_PRINCIPAL_STRIP_RH

theorem REGISTERED_TPC_FROM_ORDERED_WEIL : TwinPrimeConjecture :=
  (AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE ahvrpntUnconditional
    WeilShifted.Admitted.AX_WEIL_ZERO_KERNEL_SUMMABILITY
    WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA REGISTERED_PRINCIPAL_STRIP_RH).mpr
      WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN

theorem REGISTERED_WEIL_WEIGHTED_EXHAUSTION : WeightedTailExhaustion weilReadout :=
  (ORDERED_WEIL_MARGIN_IFF_WEIGHTED_TAIL_EXHAUSTION ahvrpntUnconditional
    WeilShifted.Admitted.AX_WEIL_ZERO_KERNEL_SUMMABILITY
    WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA REGISTERED_PRINCIPAL_STRIP_RH).mp
      WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN

/-- Both project zero loss and the actual Weil arithmetic readout enter
the joint numerical certificate. The shifted margin supplies its TPC node. -/
theorem REGISTERED_WEIL_JOINT_PROJECT_CERTIFICATE :
    JointProjectCertificate weilReadout SoftATierExactPLSIMasterClosure.langlandsFamily :=
  (TPC_IFF_JOINT_CERTIFICATE weilReadout REGISTERED_WEIL_READOUT_EXACT
    SoftATierExactPLSIMasterClosure.langlandsFamily
    SoftATierExactPLSIMasterClosure.formalProperties.family.grandRHPlus).mp
      REGISTERED_TPC_FROM_ORDERED_WEIL

theorem REGISTERED_CANONICAL_JOINT_FROM_FIXED_ANCHOR :
    JointProjectCertificate canonicalReadout
      SoftATierExactPLSIMasterClosure.langlandsFamily :=
  (TPC_IFF_JOINT_CERTIFICATE canonicalReadout canonicalReadout_exact
    SoftATierExactPLSIMasterClosure.langlandsFamily
    SoftATierExactPLSIMasterClosure.formalProperties.family.grandRHPlus).mp
      REGISTERED_TPC_FROM_FIXED_ANCHOR

/-- The older universal shifted-edge provider gives a second explicit
reconstruction route once the registered native QQRH endpoint supplies RH. -/
theorem REGISTERED_EDGE_PROVIDER_RECONSTRUCTION :
    ProjectReconstruction principalCharacter :=
  ⟨UniversalShiftedEdge.Admitted.AX_UNIVERSAL_RH_HVR_SHIFTED_PROVIDERS.cutoff,
    UniversalShiftedEdge.Admitted.AX_UNIVERSAL_RH_HVR_SHIFTED_PROVIDERS.abel_of_RH
      REGISTERED_PRINCIPAL_STRIP_RH⟩

theorem REGISTERED_ACTUAL_READOUT_EXACT : ExactRatioReadout actualReadout :=
  actualReadout_exact
    (UniversalShiftedEdge.Admitted.AX_UNIVERSAL_RH_HVR_SHIFTED_PROVIDERS.abel_of_RH
      REGISTERED_PRINCIPAL_STRIP_RH)

theorem REGISTERED_ACTUAL_READOUT_CHAIN : ClosureChain actualReadout :=
  EXACT_READOUT_CLOSURE_CHAIN actualReadout REGISTERED_ACTUAL_READOUT_EXACT

theorem REGISTERED_TPC_FROM_SHIFTED_EDGE_PROVIDER : TwinPrimeConjecture :=
  (TPC_IFF_SHIFTED_EDGE_SATURATION actualReadout REGISTERED_ACTUAL_READOUT_EXACT).mpr
    (UniversalShiftedEdge.Admitted.AX_UNIVERSAL_RH_HVR_SHIFTED_PROVIDERS.edge_of_RH
      REGISTERED_PRINCIPAL_STRIP_RH)

theorem REGISTERED_ACTUAL_JOINT_FROM_SHIFTED_EDGE :
    JointProjectCertificate actualReadout SoftATierExactPLSIMasterClosure.langlandsFamily :=
  (TPC_IFF_JOINT_CERTIFICATE actualReadout REGISTERED_ACTUAL_READOUT_EXACT
    SoftATierExactPLSIMasterClosure.langlandsFamily
    SoftATierExactPLSIMasterClosure.formalProperties.family.grandRHPlus).mp
      REGISTERED_TPC_FROM_SHIFTED_EDGE_PROVIDER

/-- Actual primitive Dirichlet GRH remains explicit for this quantitatively
stronger branch. An abstract-family RH theorem is not silently substituted. -/
theorem REGISTERED_SIGNED_MARGIN_IFF_LINEAR_CORRELATION
    (hGRH : PoissonLelong.PrimitiveDirichletGRH) :
    SignedMinorArcMargin actualReadout ↔ PositiveLinearCorrelation actualReadout := by
  let P := SignedMinorArc.Admitted.AX_CLASSICAL_MINOR_ARC_PLUMBING
  have hExact := actualReadout_exact (P.abel_of_RH REGISTERED_PRINCIPAL_STRIP_RH)
  exact SIGNED_MARGIN_IFF_POSITIVE_LINEAR_CORRELATION actualReadout
    P.circle_identity (P.major_of_GRH hGRH hExact)

theorem REGISTERED_STRONG_SIGNED_CLOSURE
    (hGRH : PoissonLelong.PrimitiveDirichletGRH) :
    PositiveLinearCorrelation actualReadout ∧
      WeightedTailExhaustion actualReadout ∧ TwinPrimeConjecture := by
  let P := SignedMinorArc.Admitted.AX_CLASSICAL_MINOR_ARC_PLUMBING
  have hExact := actualReadout_exact (P.abel_of_RH REGISTERED_PRINCIPAL_STRIP_RH)
  have hMinor := SignedMinorArc.Admitted.AHVRPNT_TPC_SIGNED_MINOR_ARC_MARGIN hGRH hExact
  have hGrowth := (REGISTERED_SIGNED_MARGIN_IFF_LINEAR_CORRELATION hGRH).mp hMinor
  exact ⟨hGrowth,
    POSITIVE_LINEAR_CORRELATION_TO_WEIGHTED_EXHAUSTION actualReadout hExact hGrowth,
    TPC_OF_POSITIVE_LINEAR_CORRELATION actualReadout hExact hGrowth⟩

/-- The combined investigation object records both equivalences and the
terminal witnesses supplied by inherited project admissions. -/
structure RegisteredClosureNetwork : Prop where
  arithmetic : ClosureChain canonicalReadout
  project : ProjectClosureChain principalCharacter
  weil : WeilClosureChain
  project_weil : OrderedProjectClosure principalCharacter ↔ CofinalOrderedMargin
  ordered_weil : CofinalOrderedMargin
  weighted_exhaustion : WeightedTailExhaustion weilReadout
  joint_project : JointProjectCertificate weilReadout
    SoftATierExactPLSIMasterClosure.langlandsFamily
  tpc : TwinPrimeConjecture

theorem REGISTERED_PROJECT_AXIOM_CLOSURE_NETWORK : RegisteredClosureNetwork where
  arithmetic := CANONICAL_CLOSURE_CHAIN
  project := REGISTERED_ANCHOR_CLOSURE_CHAIN
  weil := REGISTERED_WEIL_CLOSURE_CHAIN
  project_weil := REGISTERED_PROJECT_IFF_ORDERED_WEIL
  ordered_weil := WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN
  weighted_exhaustion := REGISTERED_WEIL_WEIGHTED_EXHAUSTION
  joint_project := REGISTERED_WEIL_JOINT_PROJECT_CERTIFICATE
  tpc := REGISTERED_TPC_FROM_ORDERED_WEIL

#print axioms RECONSTRUCTION_FROM_ANCHOR_ANALYTICS
#print axioms REGISTERED_RECONSTRUCTION_CONJECTURE
#print axioms REGISTERED_ORDERED_PROJECT_CONJECTURE
#print axioms JOINT_CERTIFICATE_IFF_UNIFIED_AND_GRAND
#print axioms JOINT_CERTIFICATE_IFF_TPC_AND_GRAND
#print axioms REGISTERED_PRINCIPAL_STRIP_RH
#print axioms MASTER_EXHAUSTION_IFF_PLSI
#print axioms TPC_IFF_CANONICAL_MASTER_JOINT
#print axioms REGISTERED_PROJECT_IFF_ORDERED_WEIL
#print axioms REGISTERED_TPC_FROM_ORDERED_WEIL
#print axioms REGISTERED_WEIL_JOINT_PROJECT_CERTIFICATE
#print axioms REGISTERED_TPC_FROM_SHIFTED_EDGE_PROVIDER
#print axioms REGISTERED_STRONG_SIGNED_CLOSURE
#print axioms REGISTERED_PROJECT_AXIOM_CLOSURE_NETWORK

end AttackOnTPC.ConjecturalClosure.ProjectAxioms
