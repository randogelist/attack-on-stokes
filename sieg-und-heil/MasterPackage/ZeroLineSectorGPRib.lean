import MasterPackage.AffineCorrelationSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ZeroLineSectorGPRib

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineCorrelationSectorGPRib

/-!
# Countably presented zero-line AHVR/GP rib

The universal zero-line law ranges over an abstract type of completed-L objects
and their complex zeros.  A natural-number GP moment index can represent that
law only after an explicit countable presentation of all nontrivial zeros.

Each task below carries an actual nontrivial zero.  Its GP coordinate is the
constant Cayley defect of that zero, with target zero.  Completeness of the task
presentation then makes convergence of all coordinates equivalent to universal
Cayley zero loss.
-/

/-- A countable presentation covering every nontrivial zero of the family. -/
structure ZeroLineTaskPresentation
    (U : UniversalCompletedLFamily) where
  object : ℕ → U.Object
  zero : ℕ → ℂ
  zero_mem :
    ∀ task : ℕ,
      U.nontrivialZero (object task) (zero task)
  complete :
    ∀ L : U.Object, ∀ ρ : ℂ,
      U.nontrivialZero L ρ →
        ∃ task : ℕ,
          object task = L ∧ zero task = ρ

/-- GP trace data carrying the Cayley defect of every presented zero. -/
noncomputable def zeroLineTraceData
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) : GPTraceMomentData where
  traceMoment := fun sector _cutoff task =>
    match sector with
    | .zeroLine => A.cayleyDefect (P.zero task).re
    | _ => 0
  targetTraceMoment := fun sector _task =>
    match sector with
    | .zeroLine => 0
    | _ => 0

/-- Universal zero loss makes every presented defect trace converge to zero. -/
theorem ZERO_LINE_SECTOR_TO_TRACE
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (h : UniversalCayleyZeroLoss A U) :
    GPTraceMomentAt (zeroLineTraceData A U P) .zeroLine := by
  intro task
  have hzero : A.cayleyDefect (P.zero task).re = 0 :=
    h (P.object task) (P.zero task) (P.zero_mem task)
  simpa [zeroLineTraceData, hzero] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))

/-- Convergence of all presented defect traces recovers universal zero loss. -/
theorem ZERO_LINE_TRACE_TO_SECTOR
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (h : GPTraceMomentAt (zeroLineTraceData A U P) .zeroLine) :
    UniversalCayleyZeroLoss A U := by
  intro L ρ hρ
  rcases P.complete L ρ hρ with ⟨task, _hObject, hZero⟩
  have htoZero :
      Tendsto
        (fun _ : ℕ => A.cayleyDefect (P.zero task).re)
        atTop
        (𝓝 (0 : ℝ)) := by
    simpa [zeroLineTraceData] using h task
  have htoSelf :
      Tendsto
        (fun _ : ℕ => A.cayleyDefect (P.zero task).re)
        atTop
        (𝓝 (A.cayleyDefect (P.zero task).re)) :=
    tendsto_const_nhds
  have heq : A.cayleyDefect (P.zero task).re = 0 :=
    tendsto_nhds_unique htoSelf htoZero
  simpa [hZero] using heq

/-- A complete zero presentation turns universal zero loss into an exact GP law. -/
theorem ZERO_LINE_SECTOR_IFF_TRACE
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) :
    UniversalCayleyZeroLoss A U ↔
      GPTraceMomentAt (zeroLineTraceData A U P) .zeroLine :=
  ⟨ZERO_LINE_SECTOR_TO_TRACE A U P,
    ZERO_LINE_TRACE_TO_SECTOR A U P⟩

/-- Exact identification of a common Hausdorff tower with the zero-line trace. -/
structure ZeroLineHausdorffIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) : Prop where
  moment_eq :
    ∀ cutoff task,
      M.moment .zeroLine cutoff task =
        A.cayleyDefect (P.zero task).re
  target_eq :
    ∀ task,
      M.targetMoment .zeroLine task = 0

/-- The presented zero trace and an identified canonical GP carrier agree. -/
theorem ZERO_LINE_TRACE_IFF_CANONICAL_GP
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData)
    (I : ZeroLineHausdorffIdentification A U P M) :
    GPTraceMomentAt (zeroLineTraceData A U P) .zeroLine ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .zeroLine := by
  constructor
  · intro h task
    have ht := h task
    simpa only [
      zeroLineTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht
  · intro h task
    have ht := h task
    simpa only [
      zeroLineTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht

/--
Override the zero-line coordinate in the all-arithmetic Hausdorff tower.  The
one-point coordinate remains inherited from `M`.
-/
noncomputable def hausdorffWithZeroLineAndArithmeticTraces
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) : HausdorffMomentData where
  moment := fun sector cutoff task =>
    match sector with
    | .zeroLine => A.cayleyDefect (P.zero task).re
    | _ => (hausdorffWithAllArithmeticTraces M).moment sector cutoff task
  targetMoment := fun sector task =>
    match sector with
    | .zeroLine => 0
    | _ => (hausdorffWithAllArithmeticTraces M).targetMoment sector task

/-- The overridden tower has the presented zero-line coordinates. -/
def zeroLinePresentationIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    ZeroLineHausdorffIdentification
      A U P (hausdorffWithZeroLineAndArithmeticTraces A U P M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The zero-line AHVR sector is theoremic after a complete zero presentation. -/
theorem AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U ⟨A⟩ .zeroLine ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces A U P M))
        .zeroLine := by
  change UniversalCayleyZeroLoss A U ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithZeroLineAndArithmeticTraces A U P M))
      .zeroLine
  exact
    (ZERO_LINE_SECTOR_IFF_TRACE A U P).trans
      (ZERO_LINE_TRACE_IFF_CANONICAL_GP
        A U P
        (hausdorffWithZeroLineAndArithmeticTraces A U P M)
        (zeroLinePresentationIdentification A U P M))

#print axioms MasterPackage.ZeroLineSectorGPRib.ZERO_LINE_SECTOR_IFF_TRACE
#print axioms MasterPackage.ZeroLineSectorGPRib.ZERO_LINE_TRACE_IFF_CANONICAL_GP
#print axioms MasterPackage.ZeroLineSectorGPRib.AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP

end MasterPackage.ZeroLineSectorGPRib
