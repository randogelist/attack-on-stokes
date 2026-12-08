import MasterPackage.CanonicalGPHVRRib
import MasterPackage.SectorIdentityMinimal

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.TwinSectorGPRib

open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib

/-!
# Theoremic twin-sector AHVR/GP rib

The common V21 frontier still accepts every AHVR/canonical-GP sector
identification as one logical input.  The twin sector already has a literal GP
meaning: cofinally many positive binary GP diagonal coordinates.

This module gives that statement a genuine convergence realization.  At cutoff
`R`, `twinTailIndicator R` records whether a twin pair occurs at or beyond `R`.
The indicator converges to one exactly when twin pairs occur cofinally.  Hence
the project-native `GPTailFloor` is equivalent to one explicit GP trace-moment
law, without encoding an arbitrary proposition as an unrelated sequence.
-/

/-- A twin prime occurs at or beyond the requested lower cutoff. -/
def FutureTwin (R : ℕ) : Prop :=
  ∃ n : ℕ, R ≤ n ∧ AttackOnTPC.TwinAt n

/-- Binary future-twin readout at cutoff `R`. -/
noncomputable def twinTailIndicator (R : ℕ) : ℝ := by
  classical
  exact if FutureTwin R then 1 else 0

@[simp] theorem twinTailIndicator_eq_one_iff (R : ℕ) :
    twinTailIndicator R = 1 ↔ FutureTwin R := by
  classical
  unfold twinTailIndicator
  by_cases h : FutureTwin R <;> simp [h]

/-- GP trace data whose twin coordinate is the future-twin indicator. -/
noncomputable def twinTailTraceData : GPTraceMomentData where
  traceMoment := fun sector r _m =>
    match sector with
    | .twinPair => twinTailIndicator r
    | _ => 0
  targetTraceMoment := fun sector _m =>
    match sector with
    | .twinPair => 1
    | _ => 0

/-- Cofinal twin primes force every twin trace coordinate to converge to one. -/
theorem TWIN_PRIME_TO_TWIN_TRACE
    (h : AttackOnTPC.TwinPrimeConjecture) :
    GPTraceMomentAt twinTailTraceData .twinPair := by
  intro m
  have hseq :
      (fun r : ℕ =>
        twinTailTraceData.traceMoment .twinPair r m) =
        (fun _ : ℕ => (1 : ℝ)) := by
    funext r
    simp [twinTailTraceData, twinTailIndicator, FutureTwin, h r]
  rw [hseq]
  simpa [twinTailTraceData] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)))

/-- Convergence of the future-twin indicator to one forces a twin beyond every cutoff. -/
theorem TWIN_TRACE_TO_TWIN_PRIME
    (h : GPTraceMomentAt twinTailTraceData .twinPair) :
    AttackOnTPC.TwinPrimeConjecture := by
  intro R
  have hlim :
      Tendsto twinTailIndicator atTop (𝓝 (1 : ℝ)) := by
    simpa [twinTailTraceData] using h 0
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp hlim) (1 / 2 : ℝ) (by norm_num)
  let r : ℕ := max R N
  have hrN : N ≤ r := by
    dsimp [r]
    exact le_max_right _ _
  have hdist := hN r hrN
  have hex : FutureTwin r := by
    by_contra hnot
    have hzero : twinTailIndicator r = 0 := by
      simp [twinTailIndicator, hnot]
    have hfalse : dist (0 : ℝ) 1 < (1 / 2 : ℝ) := by
      simpa [hzero] using hdist
    norm_num [Real.dist_eq] at hfalse
  rcases hex with ⟨n, hrn, htwin⟩
  refine ⟨n, ?_, htwin⟩
  exact (le_max_left R N).trans hrn

/-- Twin primes are exactly convergence of the explicit future-tail GP trace. -/
theorem TWIN_PRIME_IFF_TWIN_TRACE :
    AttackOnTPC.TwinPrimeConjecture ↔
      GPTraceMomentAt twinTailTraceData .twinPair :=
  ⟨TWIN_PRIME_TO_TWIN_TRACE, TWIN_TRACE_TO_TWIN_PRIME⟩

/-- The project-native GP floor is exactly the explicit twin trace law. -/
theorem TWIN_GP_TAIL_IFF_TWIN_TRACE :
    ArithmeticSpecialisations.TwinGPTailSector ↔
      GPTraceMomentAt twinTailTraceData .twinPair := by
  change AttackOnTPC.GPTailFloor ↔
    GPTraceMomentAt twinTailTraceData .twinPair
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      TWIN_PRIME_IFF_TWIN_TRACE

/-- Exact identification of an arbitrary common Hausdorff tower with the twin trace. -/
structure TwinTailHausdorffIdentification
    (M : HausdorffMomentData) : Prop where
  moment_eq :
    ∀ r m,
      M.moment .twinPair r m = twinTailIndicator r
  target_eq :
    ∀ m,
      M.targetMoment .twinPair m = 1

/-- The explicit twin trace and an identified canonical GP carrier agree. -/
theorem TWIN_TRACE_IFF_CANONICAL_GP
    (M : HausdorffMomentData)
    (I : TwinTailHausdorffIdentification M) :
    GPTraceMomentAt twinTailTraceData .twinPair ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .twinPair := by
  constructor
  · intro h m
    have hm := h m
    simpa only [
      twinTailTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using hm
  · intro h m
    have hm := h m
    simpa only [
      twinTailTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using hm

/--
Replace only the twin coordinate of a common Hausdorff tower by the explicit
future-twin trace.  All five other sector coordinates are retained verbatim.
-/
noncomputable def hausdorffWithTwinTail
    (M : HausdorffMomentData) : HausdorffMomentData where
  moment := fun sector r m =>
    match sector with
    | .twinPair => twinTailIndicator r
    | _ => M.moment sector r m
  targetMoment := fun sector m =>
    match sector with
    | .twinPair => 1
    | _ => M.targetMoment sector m

/-- The overridden common tower has the required twin coordinates definitionally. -/
def hausdorffWithTwinTailIdentification
    (M : HausdorffMomentData) :
    TwinTailHausdorffIdentification (hausdorffWithTwinTail M) where
  moment_eq := by
    intro r m
    rfl
  target_eq := by
    intro m
    rfl

/-- The twin AHVR sector is theoremically the canonical GP twin coordinate. -/
theorem AHVR_TWIN_IFF_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData)
    (I : TwinTailHausdorffIdentification M) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .twinPair := by
  change ArithmeticSpecialisations.TwinGPTailSector ↔
    GPTraceMomentAt (gpTraceDataOfHausdorff M) .twinPair
  exact
    TWIN_GP_TAIL_IFF_TWIN_TRACE.trans
      (TWIN_TRACE_IFF_CANONICAL_GP M I)

/-- No bridge input remains at the canonical overridden twin coordinate. -/
theorem AHVR_TWIN_IFF_CANONICAL_GP_WITH_TWIN_TAIL
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinTail M))
        .twinPair :=
  AHVR_TWIN_IFF_CANONICAL_GP
    U AX (hausdorffWithTwinTail M)
    (hausdorffWithTwinTailIdentification M)

#print axioms MasterPackage.TwinSectorGPRib.TWIN_PRIME_IFF_TWIN_TRACE
#print axioms MasterPackage.TwinSectorGPRib.TWIN_GP_TAIL_IFF_TWIN_TRACE
#print axioms MasterPackage.TwinSectorGPRib.TWIN_TRACE_IFF_CANONICAL_GP
#print axioms MasterPackage.TwinSectorGPRib.AHVR_TWIN_IFF_CANONICAL_GP_WITH_TWIN_TAIL

end MasterPackage.TwinSectorGPRib
