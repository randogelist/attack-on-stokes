import MasterPackage.OnePointSectorGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AllSectorTraceGPRib

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineTailSectorGPRib
open AffineCorrelationSectorGPRib
open ZeroLineSectorGPRib
open ZeroLineArithmeticGPRib
open OnePointSectorGPRib

/-!
# All six AHVR sectors as explicit GP coordinates

The one-point override changes exactly the last previously inherited sector.
This module records that zero-line and all four arithmetic trace
identifications remain definitional.  Given the explicit zero presentation,
one-point endpoint realization, and singular-series multiplicability, the full
AHVR/canonical-GP atlas is theoremic.
-/

/-- The all-sector tower retains the presented zero-line coordinates. -/
def allSectorZeroIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    ZeroLineHausdorffIdentification A U P0
      (hausdorffWithAllSectorTraces A U P0 P1 M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The all-sector tower retains normalized affine-correlation coordinates. -/
def allSectorCorrelationIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    AffineCorrelationHausdorffIdentification
      (hausdorffWithAllSectorTraces A U P0 P1 M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The all-sector tower retains affine-tail coordinates. -/
def allSectorAffineTailIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    AffineTailHausdorffIdentification
      (hausdorffWithAllSectorTraces A U P0 P1 M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The all-sector tower retains future-twin coordinates. -/
def allSectorTwinIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    TwinSectorGPRib.TwinTailHausdorffIdentification
      (hausdorffWithAllSectorTraces A U P0 P1 M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The all-sector tower retains Goldbach-prefix coordinates. -/
def allSectorGoldbachIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    GoldbachSectorGPRib.GoldbachPrefixHausdorffIdentification
      (hausdorffWithAllSectorTraces A U P0 P1 M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- Zero-line is theoremic in the all-sector tower. -/
theorem AHVR_ZERO_LINE_IFF_ALL_SECTOR_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .zeroLine ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithAllSectorTraces
            AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
        .zeroLine := by
  change UniversalCayleyZeroLoss AX.AX_CAYLEY_STRUCTURAL U ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
      .zeroLine
  exact
    (ZERO_LINE_SECTOR_IFF_TRACE AX.AX_CAYLEY_STRUCTURAL U P0).trans
      (ZERO_LINE_TRACE_IFF_CANONICAL_GP
        AX.AX_CAYLEY_STRUCTURAL U P0
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)
        (allSectorZeroIdentification
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))

/-- Affine correlation is theoremic modulo singular-product multiplicability. -/
theorem AHVR_AFFINE_CORRELATION_IFF_ALL_SECTOR_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData)
    (hSingular : AffineSingularSeriesSector) :
    AHVRSectorStatementMinimal U AX .affineCorrelation ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithAllSectorTraces
            AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
        .affineCorrelation := by
  change ArithmeticSpecialisations.AffineSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
      .affineCorrelation
  constructor
  · intro hAffine
    have hCorrelation : AffineNormalizedCorrelationSector :=
      (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp hAffine).2
    exact
      (AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)
        (allSectorCorrelationIdentification
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)).mp
        (AFFINE_CORRELATION_SECTOR_TO_TRACE hCorrelation)
  · intro hGP
    apply AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
    refine ⟨hSingular, ?_⟩
    apply AFFINE_CORRELATION_TRACE_TO_SECTOR
    exact
      (AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)
        (allSectorCorrelationIdentification
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)).mpr hGP

/-- Affine-tail is theoremic in the all-sector tower. -/
theorem AHVR_AFFINE_TAIL_IFF_ALL_SECTOR_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .affineTail ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithAllSectorTraces
            AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
        .affineTail := by
  change ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
      .affineTail
  exact
    AffineTailSectorGPRib.AFFINE_TAIL_SECTOR_IFF_TRACE.trans
      (AffineTailSectorGPRib.AFFINE_TAIL_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)
        (allSectorAffineTailIdentification
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))

/-- Twin is theoremic in the all-sector tower. -/
theorem AHVR_TWIN_IFF_ALL_SECTOR_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithAllSectorTraces
            AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
        .twinPair :=
  TwinSectorGPRib.AHVR_TWIN_IFF_CANONICAL_GP
    U AX
    (hausdorffWithAllSectorTraces
      AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)
    (allSectorTwinIdentification AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)

/-- Goldbach is theoremic in the all-sector tower. -/
theorem AHVR_GOLDBACH_IFF_ALL_SECTOR_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (P1 : OnePointTaskPresentation)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithAllSectorTraces
            AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
        .goldbachReflection := by
  change ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))
      .goldbachReflection
  exact
    GoldbachSectorGPRib.GOLDBACH_SECTOR_IFF_PREFIX_TRACE.trans
      (GoldbachSectorGPRib.GOLDBACH_TRACE_IFF_CANONICAL_GP
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M)
        (allSectorGoldbachIdentification
          AX.AX_CAYLEY_STRUCTURAL U P0 P1 M))

/-- All six sector equivalences from explicit providers and singular products. -/
theorem ALL_SECTOR_AHVR_IFF_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P0 : ZeroLineTaskPresentation U)
    (R1 : OnePointGPRealization)
    (M : HausdorffMomentData)
    (hSingular : AffineSingularSeriesSector) :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt
          (gpTraceDataOfHausdorff
            (hausdorffWithAllSectorTraces
              AX.AX_CAYLEY_STRUCTURAL U P0 R1.presentation M))
          sector := by
  intro sector
  cases sector with
  | zeroLine =>
      exact
        AHVR_ZERO_LINE_IFF_ALL_SECTOR_CANONICAL_GP
          U AX P0 R1.presentation M
  | onePoint =>
      exact AHVR_ONE_POINT_IFF_ALL_SECTOR_CANONICAL_GP U AX P0 R1 M
  | affineCorrelation =>
      exact
        AHVR_AFFINE_CORRELATION_IFF_ALL_SECTOR_CANONICAL_GP
          U AX P0 R1.presentation M hSingular
  | affineTail =>
      exact
        AHVR_AFFINE_TAIL_IFF_ALL_SECTOR_CANONICAL_GP
          U AX P0 R1.presentation M
  | twinPair =>
      exact
        AHVR_TWIN_IFF_ALL_SECTOR_CANONICAL_GP
          U AX P0 R1.presentation M
  | goldbachReflection =>
      exact
        AHVR_GOLDBACH_IFF_ALL_SECTOR_CANONICAL_GP
          U AX P0 R1.presentation M

#print axioms MasterPackage.AllSectorTraceGPRib.AHVR_ZERO_LINE_IFF_ALL_SECTOR_CANONICAL_GP
#print axioms MasterPackage.AllSectorTraceGPRib.AHVR_AFFINE_CORRELATION_IFF_ALL_SECTOR_CANONICAL_GP
#print axioms MasterPackage.AllSectorTraceGPRib.ALL_SECTOR_AHVR_IFF_CANONICAL_GP

end MasterPackage.AllSectorTraceGPRib
