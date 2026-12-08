import MasterPackage.OnePointSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.IndependentDenseOnePointEdges

open LanglandsAssembly
open AHVRPNTATierToSharp
open OnePointSectorGPRib
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineCorrelationSectorGPRib
open ZeroLineSectorGPRib
open ZeroLineArithmeticGPRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom or admitted proof.
Replace the countable *exact* presentation by eventual approximation of
literal statistics. The approximation provider is explicit; its existence
still requires a genuine local-density/equicontinuity construction.
-/

/-- The literal reconstruction supplies the principal contract character-wise.
Positivity of the zero readout is simply positivity of multiplicities. -/
def endpointOfSharp
    (h : AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL) :
    CharacterwiseSharpAHVRPNTEndpoint where
  endpoint q χ hp := {
    primeStatistic := AHVRPNTSharpCutoff.primeStatistic χ
    zeroStatistic := AHVRPNTSharpCutoff.zeroStatistic χ
    reconstruction := h q χ hp
    positiveZeroStatistic := by
      intro f hf
      unfold AHVRPNTSharpCutoff.zeroStatistic
      exact tsum_nonneg (fun t => mul_nonneg (Nat.cast_nonneg _) (hf t))
  }
  prime_identification := by intros; rfl
  zero_identification := by intros; rfl

theorem SHARP_LIFT_IFF_LITERAL_AHVRPNT :
    SharpLiftConditions ↔ AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  ⟨AHVRPNT_SHARP_OF_A_TIER_LIFT_CONDITIONS,
    fun h => ⟨endpointOfSharp h⟩⟩

/-- Countable statistical approximation, rather than impossible exact
enumeration of all real scalar multiples of all test functions.
Only eventual uniformity in the cutoff is required. -/
structure ApproximateSharpPresentation where
  task : ℕ → PrimitiveSharpTask
  approximate :
    ∀ T : PrimitiveSharpTask, ∀ ε : ℝ, 0 < ε →
      ∃ j R : ℕ,
        (∀ X : ℕ, R ≤ X →
          dist (T.primeStatistic X) ((task j).primeStatistic X) < ε) ∧
        dist ((task j).zeroStatistic) T.zeroStatistic < ε

def CountableSharpConvergence (P : ApproximateSharpPresentation) : Prop :=
  ∀ j : ℕ, Tendsto (P.task j).primeStatistic atTop
    (𝓝 (P.task j).zeroStatistic)

/-- Actual epsilon argument, not an assumed implication to AHVRPNT. -/
theorem ALL_TASKS_OF_COUNTABLE_CONVERGENCE
    (P : ApproximateSharpPresentation)
    (h : CountableSharpConvergence P) (T : PrimitiveSharpTask) :
    Tendsto T.primeStatistic atTop (𝓝 T.zeroStatistic) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨j, R, hp, hz⟩ := P.approximate T (ε / 3) he
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (h j)) (ε / 3) he
  refine ⟨max R M, ?_⟩
  intro X hX
  have h1 := hp X ((le_max_left R M).trans hX)
  have h2 := hM X ((le_max_right R M).trans hX)
  have t1 := dist_triangle (T.primeStatistic X)
    ((P.task j).primeStatistic X) T.zeroStatistic
  have t2 := dist_triangle ((P.task j).primeStatistic X)
    ((P.task j).zeroStatistic) T.zeroStatistic
  linarith

theorem SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE
    (P : ApproximateSharpPresentation) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL ↔
      CountableSharpConvergence P := by
  constructor
  · intro h j
    exact (P.task j).reconstruction (endpointOfSharp h)
  · intro h q _ χ hp f
    let T : PrimitiveSharpTask :=
      ⟨q, NeZero.ne q, χ, hp, f⟩
    have ht := ALL_TASKS_OF_COUNTABLE_CONVERGENCE P h T
    simpa [T, PrimitiveSharpTask.primeStatistic,
      PrimitiveSharpTask.zeroStatistic, sharpPrimeStatistic,
      sharpZeroStatistic] using ht

/-- The remaining five sector overrides are retained literally. No
character-wise sharp endpoint is required to *define* this carrier. -/
def countableOnePointBackground (P : ApproximateSharpPresentation) :
    HausdorffMomentData where
  moment := fun sector X m =>
    match sector with
    | .onePoint => (P.task m).primeStatistic X
    | _ => 0
  targetMoment := fun sector m =>
    match sector with
    | .onePoint => (P.task m).zeroStatistic
    | _ => 0

def repairedTower (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation) :
    HausdorffMomentData :=
  hausdorffWithZeroLineAndArithmeticTraces AX.AX_CAYLEY_STRUCTURAL U P0
    (countableOnePointBackground P)

theorem REPAIRED_ONE_POINT_IFF_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation) :
    AHVRSectorStatementMinimal U AX .onePoint ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P))
        .onePoint := by
  change SharpLiftConditions ↔ CountableSharpConvergence P
  exact SHARP_LIFT_IFF_LITERAL_AHVRPNT.trans
    (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P)

/-- The corrected full atlas does not contain an assumed sharp reconstruction
endpoint, nor an exact countable enumeration of arbitrary real tests. -/
theorem REPAIRED_ALL_SECTOR_AHVR_IFF_GP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U) (P : ApproximateSharpPresentation)
    (hs : AffineSingularSeriesSector) :
    ∀ sector : MasterSector, AHVRSectorStatementMinimal U AX sector ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff (repairedTower U AX P0 P))
        sector := by
  intro sector
  cases sector with
  | zeroLine =>
    exact AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP_FOR_AX U AX P0 _
  | onePoint => exact REPAIRED_ONE_POINT_IFF_GP U AX P0 P
  | affineCorrelation =>
    exact AHVR_AFFINE_CORRELATION_IFF_PRESENTED_CANONICAL_GP U AX P0 _ hs
  | affineTail =>
    exact AHVR_AFFINE_TAIL_IFF_PRESENTED_CANONICAL_GP U AX P0 _
  | twinPair => exact AHVR_TWIN_IFF_PRESENTED_CANONICAL_GP U AX P0 _
  | goldbachReflection =>
    exact AHVR_GOLDBACH_IFF_PRESENTED_CANONICAL_GP U AX P0 _

#print axioms SHARP_LIFT_IFF_LITERAL_AHVRPNT
#print axioms ALL_TASKS_OF_COUNTABLE_CONVERGENCE
#print axioms SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE
#print axioms REPAIRED_ALL_SECTOR_AHVR_IFF_GP

end MasterPackage.IndependentDenseOnePointEdges
