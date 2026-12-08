import MasterPackage.AffineTailSectorGPRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffineCorrelationSectorGPRib

open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open ChallengerDefinitions
open AffineTailSectorGPRib

/-!
# Affine-correlation AHVR/GP rib

The quantitative affine Hardy--Littlewood sector contains two mathematically
distinct assertions for every eligible finite affine system:

* convergence of its Euler-product singular series;
* convergence of its normalized von-Mangoldt correlation to that series.

The second assertion is literally a GP trace-moment law.  This module makes
that law theoremic and leaves only singular-series multiplicability as the
explicit non-GP input.
-/

/-- The Euler-product part of the affine Hardy--Littlewood sector. -/
def AffineSingularSeriesSector : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    S.SingularSeriesConverges

/-- The normalized correlation part of the affine Hardy--Littlewood sector. -/
def AffineNormalizedCorrelationSector : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    Tendsto
      (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop
      (𝓝 S.singularSeries)

/-- Exact logical split of the quantitative affine sector. -/
theorem AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION :
    ArithmeticSpecialisations.AffineSector ↔
      AffineSingularSeriesSector ∧
        AffineNormalizedCorrelationSector := by
  constructor
  · intro h
    constructor
    · intro S hEligible
      exact (h S hEligible).1
    · intro S hEligible
      exact (h S hEligible).2
  · rintro ⟨hSingular, hCorrelation⟩ S hEligible
    exact ⟨hSingular S hEligible, hCorrelation S hEligible⟩

/-- Encode one finite affine system as a GP moment index. -/
def affineCorrelationTaskCode
    (S : FiniteAffineSystem) : ℕ :=
  Encodable.encode S

/-- Decode one GP moment index as a finite affine system. -/
def decodedCorrelationSystem
    (task : ℕ) : Option FiniteAffineSystem :=
  Encodable.decode task

@[simp] theorem decodedCorrelationSystem_taskCode
    (S : FiniteAffineSystem) :
    decodedCorrelationSystem (affineCorrelationTaskCode S) = some S := by
  simp [decodedCorrelationSystem, affineCorrelationTaskCode]

/-- Normalized correlation value at one encoded task and cutoff. -/
noncomputable def affineCorrelationTraceValue
    (task X : ℕ) : ℝ := by
  classical
  exact match decodedCorrelationSystem task with
  | none => 0
  | some S =>
      if S.Eligible then
        S.weightedCorrelation X / (X : ℝ)
      else
        0

/-- Target singular series at one encoded task. -/
noncomputable def affineCorrelationTraceTarget
    (task : ℕ) : ℝ := by
  classical
  exact match decodedCorrelationSystem task with
  | none => 0
  | some S =>
      if S.Eligible then S.singularSeries else 0

/-- GP trace data carrying every eligible normalized affine correlation. -/
noncomputable def affineCorrelationTraceData : GPTraceMomentData where
  traceMoment := fun sector X task =>
    match sector with
    | .affineCorrelation => affineCorrelationTraceValue task X
    | _ => 0
  targetTraceMoment := fun sector task =>
    match sector with
    | .affineCorrelation => affineCorrelationTraceTarget task
    | _ => 0

/-- Every normalized affine correlation law supplies the GP trace. -/
theorem AFFINE_CORRELATION_SECTOR_TO_TRACE
    (h : AffineNormalizedCorrelationSector) :
    GPTraceMomentAt affineCorrelationTraceData .affineCorrelation := by
  classical
  intro task
  change
    Tendsto (fun X : ℕ => affineCorrelationTraceValue task X)
      atTop (𝓝 (affineCorrelationTraceTarget task))
  cases hdecode : decodedCorrelationSystem task with
  | none =>
      simpa [
        affineCorrelationTraceValue,
        affineCorrelationTraceTarget,
        hdecode
      ] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
  | some S =>
      by_cases hEligible : S.Eligible
      · simpa [
          affineCorrelationTraceValue,
          affineCorrelationTraceTarget,
          hdecode,
          hEligible
        ] using h S hEligible
      · simpa [
          affineCorrelationTraceValue,
          affineCorrelationTraceTarget,
          hdecode,
          hEligible
        ] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))

/-- The encoded GP trace recovers every eligible normalized correlation law. -/
theorem AFFINE_CORRELATION_TRACE_TO_SECTOR
    (h : GPTraceMomentAt affineCorrelationTraceData .affineCorrelation) :
    AffineNormalizedCorrelationSector := by
  intro S hEligible
  have ht := h (affineCorrelationTaskCode S)
  simpa [
    affineCorrelationTraceData,
    affineCorrelationTraceValue,
    affineCorrelationTraceTarget,
    hEligible
  ] using ht

/-- The normalized correlation sector is exactly its explicit GP trace law. -/
theorem AFFINE_CORRELATION_SECTOR_IFF_TRACE :
    AffineNormalizedCorrelationSector ↔
      GPTraceMomentAt affineCorrelationTraceData .affineCorrelation :=
  ⟨AFFINE_CORRELATION_SECTOR_TO_TRACE,
    AFFINE_CORRELATION_TRACE_TO_SECTOR⟩

/-- Exact identification of a common Hausdorff tower with the affine trace. -/
structure AffineCorrelationHausdorffIdentification
    (M : HausdorffMomentData) : Prop where
  moment_eq :
    ∀ X task,
      M.moment .affineCorrelation X task =
        affineCorrelationTraceValue task X
  target_eq :
    ∀ task,
      M.targetMoment .affineCorrelation task =
        affineCorrelationTraceTarget task

/-- The explicit affine trace and an identified canonical GP carrier agree. -/
theorem AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
    (M : HausdorffMomentData)
    (I : AffineCorrelationHausdorffIdentification M) :
    GPTraceMomentAt affineCorrelationTraceData .affineCorrelation ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) .affineCorrelation := by
  constructor
  · intro h task
    have ht := h task
    simpa only [
      affineCorrelationTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht
  · intro h task
    have ht := h task
    simpa only [
      affineCorrelationTraceData,
      gpTraceDataOfHausdorff,
      I.moment_eq,
      I.target_eq
    ] using ht

/--
Override all four arithmetic sector coordinates in the common Hausdorff tower.
Only zero-line and one-point coordinates remain inherited from `M`.
-/
noncomputable def hausdorffWithAllArithmeticTraces
    (M : HausdorffMomentData) : HausdorffMomentData where
  moment := fun sector X task =>
    match sector with
    | .affineCorrelation => affineCorrelationTraceValue task X
    | _ => (hausdorffWithArithmeticTraces M).moment sector X task
  targetMoment := fun sector task =>
    match sector with
    | .affineCorrelation => affineCorrelationTraceTarget task
    | _ => (hausdorffWithArithmeticTraces M).targetMoment sector task

/-- The fully overridden tower has the explicit affine-correlation coordinates. -/
def allArithmeticCorrelationIdentification
    (M : HausdorffMomentData) :
    AffineCorrelationHausdorffIdentification
      (hausdorffWithAllArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/-- The fully overridden tower retains the affine-tail coordinates. -/
def allArithmeticTailIdentification
    (M : HausdorffMomentData) :
    AffineTailHausdorffIdentification
      (hausdorffWithAllArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/-- The fully overridden tower retains the future-twin coordinates. -/
def allArithmeticTwinIdentification
    (M : HausdorffMomentData) :
    TwinSectorGPRib.TwinTailHausdorffIdentification
      (hausdorffWithAllArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/-- The fully overridden tower retains the Goldbach coordinates. -/
def allArithmeticGoldbachIdentification
    (M : HausdorffMomentData) :
    GoldbachSectorGPRib.GoldbachPrefixHausdorffIdentification
      (hausdorffWithAllArithmeticTraces M) where
  moment_eq := by
    intro X task
    rfl
  target_eq := by
    intro task
    rfl

/--
With singular-series multiplicability supplied explicitly, the full affine
sector is theoremically equivalent to the canonical GP correlation coordinate.
-/
theorem AHVR_AFFINE_CORRELATION_IFF_ALL_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData)
    (hSingular : AffineSingularSeriesSector) :
    AHVRSectorStatementMinimal U AX .affineCorrelation ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
        .affineCorrelation := by
  change ArithmeticSpecialisations.AffineSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
      .affineCorrelation
  constructor
  · intro hAffine
    have hCorrelation : AffineNormalizedCorrelationSector :=
      (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp hAffine).2
    exact
      (AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllArithmeticTraces M)
        (allArithmeticCorrelationIdentification M)).mp
        (AFFINE_CORRELATION_SECTOR_TO_TRACE hCorrelation)
  · intro hGP
    apply AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
    refine ⟨hSingular, ?_⟩
    apply AFFINE_CORRELATION_TRACE_TO_SECTOR
    exact
      (AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllArithmeticTraces M)
        (allArithmeticCorrelationIdentification M)).mpr hGP

/-- The affine-tail sector remains theoremic in the all-arithmetic tower. -/
theorem AHVR_AFFINE_TAIL_IFF_ALL_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .affineTail ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
        .affineTail := by
  change ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
      .affineTail
  exact
    AFFINE_TAIL_SECTOR_IFF_TRACE.trans
      (AFFINE_TAIL_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllArithmeticTraces M)
        (allArithmeticTailIdentification M))

/-- The twin sector remains theoremic in the all-arithmetic tower. -/
theorem AHVR_TWIN_IFF_ALL_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
        .twinPair :=
  TwinSectorGPRib.AHVR_TWIN_IFF_CANONICAL_GP
    U AX (hausdorffWithAllArithmeticTraces M)
    (allArithmeticTwinIdentification M)

/-- The Goldbach sector remains theoremic in the all-arithmetic tower. -/
theorem AHVR_GOLDBACH_IFF_ALL_ARITHMETIC_CANONICAL_GP
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
        .goldbachReflection := by
  change ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (hausdorffWithAllArithmeticTraces M))
      .goldbachReflection
  exact
    GoldbachSectorGPRib.GOLDBACH_SECTOR_IFF_PREFIX_TRACE.trans
      (GoldbachSectorGPRib.GOLDBACH_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllArithmeticTraces M)
        (allArithmeticGoldbachIdentification M))

#print axioms MasterPackage.AffineCorrelationSectorGPRib.AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION
#print axioms MasterPackage.AffineCorrelationSectorGPRib.AFFINE_CORRELATION_SECTOR_IFF_TRACE
#print axioms MasterPackage.AffineCorrelationSectorGPRib.AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
#print axioms MasterPackage.AffineCorrelationSectorGPRib.AHVR_AFFINE_CORRELATION_IFF_ALL_ARITHMETIC_CANONICAL_GP

end MasterPackage.AffineCorrelationSectorGPRib
