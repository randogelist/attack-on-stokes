import AttackOnTPC.ConjecturalHilbertProjection
import AttackOnTPC.ConjecturalProjectionProject
import AttackOnTPC.ConjecturalFiniteWitness

set_option autoImplicit false
noncomputable section

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.SignedMinorArc
open AttackOnTPC.WeilKernel
open AttackOnTPC.WeilShifted
open AttackOnTPC.ConjecturalClosure.ProjectAxioms

namespace AttackOnTPC.ConjecturalClosure.ProjectionAdmitted

/-!
Registered concrete Fourier-projection and rational-certificate closure chain.

The one new admission is classical weighted-L2 realization: actual Fourier
mode membership, the finite-polynomial norm formula, and circle partition.
Its type contains no twin-prime growth or positive shifted-margin field.

The equivalence receivers use the existing principal RH/Abel/circle inputs.
Only the final witness receiver consumes the existing cofinal Weil-margin
admission. Imported project axioms remain conditional research assumptions.
This module is a native worker work target, not a final certification.
-/

axiom AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION : PositiveCosineL2Realization

/-- Exactness from the classical arc provider, without its shifted-growth provider. -/
theorem REGISTERED_PROJECTION_READOUT_EXACT : ExactRatioReadout actualReadout :=
  actualReadout_exact
    (SignedMinorArc.Admitted.AX_CLASSICAL_MINOR_ARC_PLUMBING.abel_of_RH
      REGISTERED_PRINCIPAL_STRIP_RH)

theorem REGISTERED_PROJECTION_CIRCLE_IDENTITY : CircleCoefficientIdentity actualReadout :=
  SignedMinorArc.Admitted.AX_CLASSICAL_MINOR_ARC_PLUMBING.circle_identity

def registeredL2Projection : ℕ → ℕ → ℝ :=
  concreteProjectedResidual AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION actualReadout

def HilbertProjectionClosure : Prop :=
  CofinalProjectionExcess actualReadout registeredL2Projection

def FullBudgetProjectionClosure : Prop :=
  ∀ R : ℕ, ∃ N : ℕ, prefixBound actualReadout R < registeredL2Projection N N

def ProjectionCaptureClosure : Prop :=
  ∃ cutoff budget : ℕ → ℕ,
    ScheduledErrorCapture actualReadout registeredL2Projection cutoff budget

theorem REGISTERED_L2_PROJECTION_LOWER_BOUND :
    ProjectionLowerBound actualReadout registeredL2Projection :=
  HILBERT_PROJECTION_LOWER_BOUND
    (concreteFourierDictionary AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION.modes)
    actualReadout REGISTERED_PROJECTION_CIRCLE_IDENTITY
    (AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION.partition actualReadout)
    AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION.norm_identity

theorem REGISTERED_L2_CAPTURE_OF_BUDGET (N k : ℕ) (hNk : N ≤ k) :
    registeredL2Projection N k = weightedCorrelation actualReadout N :=
  CONCRETE_L2_CAPTURE_OF_BUDGET AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION
    actualReadout REGISTERED_PROJECTION_CIRCLE_IDENTITY N k hNk

theorem REGISTERED_L2_DIAGONAL_CAPTURE (N : ℕ) :
    registeredL2Projection N N = weightedCorrelation actualReadout N :=
  REGISTERED_L2_CAPTURE_OF_BUDGET N N le_rfl

theorem REGISTERED_L2_FINITE_CAPTURE :
    FiniteExactProjectionCapture actualReadout registeredL2Projection :=
  fun N => ⟨N, REGISTERED_L2_DIAGONAL_CAPTURE N⟩

theorem REGISTERED_L2_POINTWISE_CAPTURE :
    PointwiseProjectionCapture actualReadout registeredL2Projection :=
  POINTWISE_CAPTURE_OF_FINITE_CAPTURE actualReadout registeredL2Projection
    REGISTERED_L2_FINITE_CAPTURE

theorem TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION :
    TwinPrimeConjecture ↔ HilbertProjectionClosure :=
  TPC_IFF_CONCRETE_L2_PROJECTION AX_CLASSICAL_POSITIVE_COSINE_L2_REALIZATION
    actualReadout REGISTERED_PROJECTION_READOUT_EXACT REGISTERED_PROJECTION_CIRCLE_IDENTITY

theorem TPC_IFF_REGISTERED_FULL_BUDGET :
    TwinPrimeConjecture ↔ FullBudgetProjectionClosure := by
  rw [TPC_IFF_WEIGHTED_TAIL_EXHAUSTION actualReadout REGISTERED_PROJECTION_READOUT_EXACT]
  constructor
  · intro h R
    obtain ⟨N, hN⟩ := h R
    exact ⟨N, (REGISTERED_L2_DIAGONAL_CAPTURE N).symm ▸ hN⟩
  · intro h R
    obtain ⟨N, hN⟩ := h R
    exact ⟨N, REGISTERED_L2_DIAGONAL_CAPTURE N ▸ hN⟩

theorem HILBERT_PROJECTION_IFF_FULL_BUDGET :
    HilbertProjectionClosure ↔ FullBudgetProjectionClosure :=
  TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION.symm.trans TPC_IFF_REGISTERED_FULL_BUDGET

theorem HILBERT_PROJECTION_IFF_CAPTURE_SCHEDULE :
    HilbertProjectionClosure ↔ ProjectionCaptureClosure :=
  TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION.symm.trans
    (TPC_IFF_EXISTS_CAPTURE_SCHEDULE actualReadout REGISTERED_PROJECTION_READOUT_EXACT
      registeredL2Projection REGISTERED_L2_PROJECTION_LOWER_BOUND REGISTERED_L2_POINTWISE_CAPTURE)

theorem HILBERT_PROJECTION_IFF_MASTER_JOINT :
    HilbertProjectionClosure ↔ JointProjectCertificate actualReadout masterFamily :=
  PROJECTION_EXCESS_IFF_MASTER_JOINT actualReadout REGISTERED_PROJECTION_READOUT_EXACT
    registeredL2Projection REGISTERED_L2_PROJECTION_LOWER_BOUND REGISTERED_L2_POINTWISE_CAPTURE

theorem HILBERT_PROJECTION_IFF_ORDERED_WEIL_MARGIN :
    HilbertProjectionClosure ↔ CofinalOrderedMargin :=
  TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION.symm.trans
    (AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE ahvrpntUnconditional
      WeilShifted.Admitted.AX_WEIL_ZERO_KERNEL_SUMMABILITY
      WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA REGISTERED_PRINCIPAL_STRIP_RH)

theorem HILBERT_PROJECTION_IFF_RATIONAL_CERTIFICATES :
    HilbertProjectionClosure ↔ CofinalRationalMarginCertificates :=
  TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION.symm.trans
    TPC_IFF_COFINAL_RATIONAL_MARGIN_CERTIFICATES

/-- The rational certificates are the actual finite Weil margins under the
registered exact reconstruction, rather than a new independent moment model. -/
theorem REGISTERED_RATIONAL_IFF_WEIL_FINITE_MARGIN :
    CofinalRationalMarginCertificates ↔ CofinalFiniteMargin weilReadout :=
  COFINAL_RATIONAL_IFF_FINITE_MARGIN weilReadout REGISTERED_WEIL_READOUT_EXACT

structure RegisteredProjectionClosureNetwork : Prop where
  hilbert : HilbertProjectionClosure
  full_budget : FullBudgetProjectionClosure
  capture_schedule : ProjectionCaptureClosure
  rational_certificates : CofinalRationalMarginCertificates
  master_joint : JointProjectCertificate actualReadout masterFamily
  ordered_weil_margin : CofinalOrderedMargin
  twin_primes : TwinPrimeConjecture

theorem PROJECTION_NETWORK_IFF_HILBERT :
    RegisteredProjectionClosureNetwork ↔ HilbertProjectionClosure := by
  constructor
  · exact fun h => h.hilbert
  · intro h
    exact ⟨h, HILBERT_PROJECTION_IFF_FULL_BUDGET.mp h,
      HILBERT_PROJECTION_IFF_CAPTURE_SCHEDULE.mp h,
      HILBERT_PROJECTION_IFF_RATIONAL_CERTIFICATES.mp h,
      HILBERT_PROJECTION_IFF_MASTER_JOINT.mp h,
      HILBERT_PROJECTION_IFF_ORDERED_WEIL_MARGIN.mp h,
      TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION.mpr h⟩

theorem TPC_IFF_REGISTERED_PROJECTION_NETWORK :
    TwinPrimeConjecture ↔ RegisteredProjectionClosureNetwork :=
  TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION.trans PROJECTION_NETWORK_IFF_HILBERT.symm

/-- This is the first assertion of a growth node in this module. It explicitly
reuses the existing cofinal shifted-margin research admission. -/
theorem REGISTERED_L2_HILBERT_PROJECTION_WITNESS : HilbertProjectionClosure :=
  HILBERT_PROJECTION_IFF_ORDERED_WEIL_MARGIN.mpr
    WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN

theorem REGISTERED_PROJECTION_CLOSURE_NETWORK : RegisteredProjectionClosureNetwork :=
  PROJECTION_NETWORK_IFF_HILBERT.mpr REGISTERED_L2_HILBERT_PROJECTION_WITNESS

#print axioms TPC_IFF_PROJECTION_EXCESS
#print axioms HILBERT_FOURIER_PYTHAGORAS
#print axioms FINITE_MARGIN_IFF_TWIN_IN_WINDOW
#print axioms RATIONAL_FINITE_MARGIN_CAST
#print axioms TPC_IFF_COFINAL_RATIONAL_MARGIN_CERTIFICATES
#print axioms TPC_IFF_REGISTERED_L2_HILBERT_PROJECTION
#print axioms HILBERT_PROJECTION_IFF_MASTER_JOINT
#print axioms TPC_IFF_REGISTERED_PROJECTION_NETWORK
#print axioms REGISTERED_PROJECTION_CLOSURE_NETWORK

end AttackOnTPC.ConjecturalClosure.ProjectionAdmitted
