import MasterPackage.ZeroLineSectorGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ZeroLineArithmeticGPRib

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineTailSectorGPRib
open AffineCorrelationSectorGPRib
open ZeroLineSectorGPRib

/-!
# Zero-line presentation over the all-arithmetic moment tower

The zero-line override changes exactly one sector coordinate.  This module
records that all four arithmetic trace identifications remain definitional and
lifts their theoremic AHVR/GP equivalences to the zero-presented common tower.
-/

/-- The zero-presented tower retains normalized affine-correlation coordinates. -/
def presentedCorrelationIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AffineCorrelationHausdorffIdentification
      (hausdorffWithZeroLineAndArithmeticTraces A U P M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The zero-presented tower retains affine-tail coordinates. -/
def presentedAffineTailIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AffineTailHausdorffIdentification
      (hausdorffWithZeroLineAndArithmeticTraces A U P M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The zero-presented tower retains future-twin coordinates. -/
def presentedTwinIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    TwinSectorGPRib.TwinTailHausdorffIdentification
      (hausdorffWithZeroLineAndArithmeticTraces A U P M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The zero-presented tower retains Goldbach-prefix coordinates. -/
def presentedGoldbachIdentification
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    GoldbachSectorGPRib.GoldbachPrefixHausdorffIdentification
      (hausdorffWithZeroLineAndArithmeticTraces A U P M) where
  moment_eq := by
    intro cutoff task
    rfl
  target_eq := by
    intro task
    rfl

/-- The zero-line theorem works over any minimal AX structure with that field. -/
theorem AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP_FOR_AX
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .zeroLine ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .zeroLine := by
  change UniversalCayleyZeroLoss AX.AX_CAYLEY_STRUCTURAL U ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M))
      .zeroLine
  exact
    (ZERO_LINE_SECTOR_IFF_TRACE AX.AX_CAYLEY_STRUCTURAL U P).trans
      (ZERO_LINE_TRACE_IFF_CANONICAL_GP
        AX.AX_CAYLEY_STRUCTURAL U P
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M)
        (zeroLinePresentationIdentification
          AX.AX_CAYLEY_STRUCTURAL U P M))

/-- The affine-correlation sector remains theoremic modulo singular products. -/
theorem AHVR_AFFINE_CORRELATION_IFF_PRESENTED_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData)
    (hSingular : AffineSingularSeriesSector) :
    AHVRSectorStatementMinimal U AX .affineCorrelation ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .affineCorrelation := by
  change ArithmeticSpecialisations.AffineSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M))
      .affineCorrelation
  constructor
  · intro hAffine
    have hCorrelation : AffineNormalizedCorrelationSector :=
      (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp hAffine).2
    exact
      (AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M)
        (presentedCorrelationIdentification
          AX.AX_CAYLEY_STRUCTURAL U P M)).mp
        (AFFINE_CORRELATION_SECTOR_TO_TRACE hCorrelation)
  · intro hGP
    apply AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
    refine ⟨hSingular, ?_⟩
    apply AFFINE_CORRELATION_TRACE_TO_SECTOR
    exact
      (AFFINE_CORRELATION_TRACE_IFF_CANONICAL_GP
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M)
        (presentedCorrelationIdentification
          AX.AX_CAYLEY_STRUCTURAL U P M)).mpr hGP

/-- The affine-tail sector remains theoremic in the zero-presented tower. -/
theorem AHVR_AFFINE_TAIL_IFF_PRESENTED_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .affineTail ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .affineTail := by
  change ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M))
      .affineTail
  exact
    AffineTailSectorGPRib.AFFINE_TAIL_SECTOR_IFF_TRACE.trans
      (AffineTailSectorGPRib.AFFINE_TAIL_TRACE_IFF_CANONICAL_GP
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M)
        (presentedAffineTailIdentification
          AX.AX_CAYLEY_STRUCTURAL U P M))

/-- The twin sector remains theoremic in the zero-presented tower. -/
theorem AHVR_TWIN_IFF_PRESENTED_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .twinPair :=
  TwinSectorGPRib.AHVR_TWIN_IFF_CANONICAL_GP
    U AX
    (hausdorffWithZeroLineAndArithmeticTraces
      AX.AX_CAYLEY_STRUCTURAL U P M)
    (presentedTwinIdentification AX.AX_CAYLEY_STRUCTURAL U P M)

/-- The Goldbach sector remains theoremic in the zero-presented tower. -/
theorem AHVR_GOLDBACH_IFF_PRESENTED_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData) :
    AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .goldbachReflection := by
  change ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M))
      .goldbachReflection
  exact
    GoldbachSectorGPRib.GOLDBACH_SECTOR_IFF_PREFIX_TRACE.trans
      (GoldbachSectorGPRib.GOLDBACH_TRACE_IFF_CANONICAL_GP
        (hausdorffWithZeroLineAndArithmeticTraces
          AX.AX_CAYLEY_STRUCTURAL U P M)
        (presentedGoldbachIdentification
          AX.AX_CAYLEY_STRUCTURAL U P M))

#print axioms MasterPackage.ZeroLineArithmeticGPRib.AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP_FOR_AX
#print axioms MasterPackage.ZeroLineArithmeticGPRib.AHVR_AFFINE_CORRELATION_IFF_PRESENTED_CANONICAL_GP
#print axioms MasterPackage.ZeroLineArithmeticGPRib.AHVR_AFFINE_TAIL_IFF_PRESENTED_CANONICAL_GP
#print axioms MasterPackage.ZeroLineArithmeticGPRib.AHVR_TWIN_IFF_PRESENTED_CANONICAL_GP
#print axioms MasterPackage.ZeroLineArithmeticGPRib.AHVR_GOLDBACH_IFF_PRESENTED_CANONICAL_GP

end MasterPackage.ZeroLineArithmeticGPRib
