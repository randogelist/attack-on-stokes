import MasterPackage.ZeroLineArithmeticGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.OnePointSectorGPRib

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineCorrelationSectorGPRib
open ZeroLineSectorGPRib
open ZeroLineArithmeticGPRib

/-!
# Explicit one-point AHVR/GP realization

The one-point sector is the existence of a character-wise sharp AHVRPNT
endpoint.  This content cannot be recovered from an unrelated binary trace.
Instead, this module makes the provider and its GP meaning explicit:

* one concrete `CharacterwiseSharpAHVRPNTEndpoint`;
* a countable presentation covering the literal primitive-character/test
  reconstruction tasks;
* GP coordinates equal to the literal sharp prime statistic, with the literal
  sharp zero statistic as target.

The endpoint reconstruction theorem proves every coordinate limit.  Thus an
opaque AHVR/GP equivalence field is replaced by the actual analytic provider
and task presentation it was hiding.
-/

/-- One literal primitive-character sharp-cutoff reconstruction task. -/
structure PrimitiveSharpTask where
  modulus : ℕ
  modulus_ne_zero : modulus ≠ 0
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive
  test : TestFunction

/-- Sharp prime statistic with its nonzero-modulus evidence carried explicitly. -/
def sharpPrimeStatistic
    (q : ℕ)
    (hq : q ≠ 0)
    (χ : DirichletCharacter ℂ q)
    (X : ℕ)
    (f : TestFunction) : ℝ := by
  letI : NeZero q := ⟨hq⟩
  exact AHVRPNTSharpCutoff.primeStatistic χ X f

/-- Sharp zero statistic with its nonzero-modulus evidence carried explicitly. -/
def sharpZeroStatistic
    (q : ℕ)
    (hq : q ≠ 0)
    (χ : DirichletCharacter ℂ q)
    (f : TestFunction) : ℝ := by
  letI : NeZero q := ⟨hq⟩
  exact AHVRPNTSharpCutoff.zeroStatistic χ f

/-- Literal prime sequence attached to one sharp task. -/
def PrimitiveSharpTask.primeStatistic
    (T : PrimitiveSharpTask) (X : ℕ) : ℝ :=
  sharpPrimeStatistic
    T.modulus T.modulus_ne_zero T.character X T.test

/-- Literal zero target attached to one sharp task. -/
def PrimitiveSharpTask.zeroStatistic
    (T : PrimitiveSharpTask) : ℝ :=
  sharpZeroStatistic
    T.modulus T.modulus_ne_zero T.character T.test

/-- The character-wise endpoint proves the literal reconstruction for each task. -/
theorem PrimitiveSharpTask.reconstruction
    (E : AHVRPNTATierToSharp.CharacterwiseSharpAHVRPNTEndpoint)
    (T : PrimitiveSharpTask) :
    Tendsto T.primeStatistic atTop (𝓝 T.zeroStatistic) := by
  letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
  change Tendsto (fun X : ℕ => T.primeStatistic X) atTop (𝓝 T.zeroStatistic)
  have h :=
    (E.endpoint T.modulus T.character T.primitive).reconstruction T.test
  simpa only [
    PrimitiveSharpTask.primeStatistic,
    PrimitiveSharpTask.zeroStatistic,
    sharpPrimeStatistic,
    sharpZeroStatistic,
    E.prime_identification T.modulus T.character T.primitive,
    E.zero_identification T.modulus T.character T.primitive
  ] using h

/-- A countable presentation of the literal sharp reconstruction tasks. -/
structure OnePointTaskPresentation where
  task : ℕ → PrimitiveSharpTask
  complete :
    ∀ (q : ℕ) (hq : q ≠ 0)
      (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive)
      (f : TestFunction),
      ∃ taskIndex : ℕ,
        (fun X : ℕ => (task taskIndex).primeStatistic X) =
          (fun X : ℕ => sharpPrimeStatistic q hq χ X f) ∧
        (task taskIndex).zeroStatistic =
          sharpZeroStatistic q hq χ f

/-- The actual one-point provider together with its countable GP task presentation. -/
structure OnePointGPRealization where
  endpoint : AHVRPNTATierToSharp.CharacterwiseSharpAHVRPNTEndpoint
  presentation : OnePointTaskPresentation

/-- GP trace data made from the literal sharp task statistics. -/
noncomputable def onePointTraceData
    (P : OnePointTaskPresentation) : GPTraceMomentData where
  traceMoment := fun sector X taskIndex =>
    match sector with
    | .onePoint => (P.task taskIndex).primeStatistic X
    | _ => 0
  targetTraceMoment := fun sector taskIndex =>
    match sector with
    | .onePoint => (P.task taskIndex).zeroStatistic
    | _ => 0

/-- The explicit character-wise endpoint proves every presented GP coordinate. -/
theorem ONE_POINT_REALIZATION_TO_TRACE
    (R : OnePointGPRealization) :
    GPTraceMomentAt
      (onePointTraceData R.presentation) .onePoint := by
  intro taskIndex
  simpa [onePointTraceData] using
    (R.presentation.task taskIndex).reconstruction R.endpoint

/-- The explicit realization supplies both the one-point sector and its GP trace. -/
theorem ONE_POINT_REALIZATION_CLOSES_SECTOR_AND_TRACE
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : OnePointGPRealization) :
    AHVRSectorStatementMinimal U AX .onePoint ∧
      GPTraceMomentAt
        (onePointTraceData R.presentation) .onePoint := by
  exact ⟨⟨R.endpoint⟩, ONE_POINT_REALIZATION_TO_TRACE R⟩

/-- Given the explicit provider, the one-point sector is exactly its GP trace law. -/
theorem ONE_POINT_SECTOR_IFF_TRACE_OF_REALIZATION
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : OnePointGPRealization) :
    AHVRSectorStatementMinimal U AX .onePoint ↔
      GPTraceMomentAt
        (onePointTraceData R.presentation) .onePoint := by
  constructor
  · intro _hSector
    exact ONE_POINT_REALIZATION_TO_TRACE R
  · intro _hTrace
    exact ⟨R.endpoint⟩

/-- Exact identification of a common Hausdorff tower with the one-point tasks. -/
structure OnePointHausdorffIdentification
    (P : OnePointTaskPresentation)
    (M : HausdorffMomentData) : Prop where
  moment_eq :
    ∀ X taskIndex,
      M.moment .onePoint X taskIndex =
        (P.task taskIndex).primeStatistic X
  target_eq :
    ∀ taskIndex,
      M.targetMoment .onePoint taskIndex =
        (P.task taskIndex).zeroStatistic

/-- The literal one-point trace and an identified canonical GP carrier agree. -/
theorem ONE_POINT_TRACE_IFF_CANONICAL_GP
    (P : OnePointTaskPresentation)
    (M : HausdorffMomentData)
    (I : OnePointHausdorffIdentification P M) :
    GPTraceMomentAt (onePointTraceData P) .onePoint ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .onePoint := by
  constructor
  · intro h taskIndex
    have ht := h taskIndex
    simpa only [
      onePointTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht
  · intro h taskIndex
    have ht := h taskIndex
    simpa only [
      onePointTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht

/--
Override the final one-point coordinate.  Every sector of the common Hausdorff
tower now has an explicit GP meaning.
-/
noncomputable def hausdorffWithAllSectorTraces
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) : HausdorffMomentData where
  moment := fun sector X taskIndex =>
    match sector with
    | .onePoint => (P1.task taskIndex).primeStatistic X
    | _ =>
        (hausdorffWithZeroLineAndArithmeticTraces A U P0 M).moment
          sector X taskIndex
  targetMoment := fun sector taskIndex =>
    match sector with
    | .onePoint => (P1.task taskIndex).zeroStatistic
    | _ =>
        (hausdorffWithZeroLineAndArithmeticTraces A U P0 M).targetMoment
          sector taskIndex

/-- The all-sector tower has the literal one-point task coordinates. -/
def allSectorOnePointIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    OnePointHausdorffIdentification P1
      (hausdorffWithAllSectorTraces A U P0 P1 M) where
  moment_eq := by
    intro X taskIndex
    rfl
  target_eq := by
    intro taskIndex
    rfl

/-- The realization makes one-point theoremic in the all-sector canonical tower. -/
theorem AHVR_ONE_POINT_IFF_ALL_SECTOR_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (R : OnePointGPRealization)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .onePoint ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithAllSectorTraces
            AX.AX_CAYLEY_STRUCTURAL U P0 R.presentation M))
        .onePoint :=
  (ONE_POINT_SECTOR_IFF_TRACE_OF_REALIZATION U AX R).trans
    (ONE_POINT_TRACE_IFF_CANONICAL_GP
      R.presentation
      (hausdorffWithAllSectorTraces
        AX.AX_CAYLEY_STRUCTURAL U P0 R.presentation M)
      (allSectorOnePointIdentification
        AX.AX_CAYLEY_STRUCTURAL U P0 R.presentation M))

#print axioms MasterPackage.OnePointSectorGPRib.PrimitiveSharpTask.reconstruction
#print axioms MasterPackage.OnePointSectorGPRib.ONE_POINT_REALIZATION_TO_TRACE
#print axioms MasterPackage.OnePointSectorGPRib.ONE_POINT_SECTOR_IFF_TRACE_OF_REALIZATION
#print axioms MasterPackage.OnePointSectorGPRib.ONE_POINT_TRACE_IFF_CANONICAL_GP
#print axioms MasterPackage.OnePointSectorGPRib.AHVR_ONE_POINT_IFF_ALL_SECTOR_CANONICAL_GP

end MasterPackage.OnePointSectorGPRib
