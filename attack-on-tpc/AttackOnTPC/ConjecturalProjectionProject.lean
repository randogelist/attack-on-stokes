import AttackOnTPC.ConjecturalProjectionCore
import AttackOnTPC.ConjecturalClosureProjectAxioms

set_option autoImplicit false
noncomputable section

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.WeilKernel
open AttackOnTPC.WeilShifted
open AttackOnTPC.ConjecturalClosure.ProjectAxioms

namespace AttackOnTPC.ConjecturalClosure

/-!
Attach actual lower projections and prefix-relative capture schedules to
the previously registered project closure network. Every approximation
assumption is explicit. No arbitrary projection is declared to capture the
twin correlation, and no new axiom is introduced here.
-/

theorem PROJECTION_EXCESS_IFF_MASTER_JOINT
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hCapture : PointwiseProjectionCapture A P) :
    CofinalProjectionExcess A P ↔ JointProjectCertificate A masterFamily :=
  (TPC_IFF_PROJECTION_EXCESS A hA P hLower hCapture).symm.trans
    (TPC_IFF_REGISTERED_MASTER_JOINT A hA)

theorem CAPTURE_SCHEDULE_IFF_MASTER_JOINT
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hCapture : PointwiseProjectionCapture A P) :
    (∃ cutoff budget : ℕ → ℕ, ScheduledErrorCapture A P cutoff budget) ↔
      JointProjectCertificate A masterFamily :=
  (TPC_IFF_EXISTS_CAPTURE_SCHEDULE A hA P hLower hCapture).symm.trans
    (TPC_IFF_REGISTERED_MASTER_JOINT A hA)

/-- The project side of the numerical certificate can be replaced by any
same-family master endpoint, retaining the actual projected closure. -/
theorem PROJECTION_EXCESS_IFF_TPC_AND_MASTER_NODE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound A P)
    (hCapture : PointwiseProjectionCapture A P) (Q : Prop)
    (hQ : LanglandsAssembly.GRAND_RH_PLUS masterFamily ↔ Q) :
    CofinalProjectionExcess A P ↔ TwinPrimeConjecture ∧ Q :=
  (PROJECTION_EXCESS_IFF_MASTER_JOINT A hA P hLower hCapture).trans
    (JOINT_CERTIFICATE_IFF_TPC_AND_MASTER_NODE A hA Q hQ)

theorem REGISTERED_WEIL_PROJECTION_IFF_ORDERED_MARGIN
    (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound weilReadout P)
    (hCapture : PointwiseProjectionCapture weilReadout P) :
    CofinalProjectionExcess weilReadout P ↔ CofinalOrderedMargin :=
  (TPC_IFF_PROJECTION_EXCESS weilReadout REGISTERED_WEIL_READOUT_EXACT
    P hLower hCapture).symm.trans
      (AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE ahvrpntUnconditional
        WeilShifted.Admitted.AX_WEIL_ZERO_KERNEL_SUMMABILITY
        WeilShifted.Admitted.AX_WEIL_BAND_EXPLICIT_FORMULA
        REGISTERED_PRINCIPAL_STRIP_RH)

theorem REGISTERED_WEIL_PROJECTION_IFF_MASTER_JOINT
    (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound weilReadout P)
    (hCapture : PointwiseProjectionCapture weilReadout P) :
    CofinalProjectionExcess weilReadout P ↔
      JointProjectCertificate weilReadout masterFamily :=
  PROJECTION_EXCESS_IFF_MASTER_JOINT weilReadout REGISTERED_WEIL_READOUT_EXACT
    P hLower hCapture

/-- Only this witness receiver consumes the inherited shifted margin.
The preceding equivalences do not assert any closure node. -/
theorem REGISTERED_WEIL_PROJECTION_WITNESS
    (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound weilReadout P)
    (hCapture : PointwiseProjectionCapture weilReadout P) :
    CofinalProjectionExcess weilReadout P :=
  (REGISTERED_WEIL_PROJECTION_IFF_ORDERED_MARGIN P hLower hCapture).mpr
    WeilShifted.Admitted.AX_WEIL_COFINAL_SHIFTED_MARGIN

theorem REGISTERED_ACTUAL_PROJECTION_WITNESS
    (P : ℕ → ℕ → ℝ)
    (hLower : ProjectionLowerBound actualReadout P)
    (hCapture : PointwiseProjectionCapture actualReadout P) :
    CofinalProjectionExcess actualReadout P :=
  (TPC_IFF_PROJECTION_EXCESS actualReadout REGISTERED_ACTUAL_READOUT_EXACT
    P hLower hCapture).mp REGISTERED_TPC_FROM_SHIFTED_EDGE_PROVIDER

end AttackOnTPC.ConjecturalClosure
