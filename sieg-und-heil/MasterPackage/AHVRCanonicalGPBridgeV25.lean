import MasterPackage.ZeroLineArithmeticGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AHVRCanonicalGPBridgeV25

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
# One-sector AHVR/canonical-GP bridge packet

A complete countable presentation of the universal zeros makes zero-line
Cayley loss an explicit GP trace law.  Together with the four arithmetic trace
ribs, only the one-point AHVR/canonical-GP equivalence remains as a sectorwise
bridge.  Singular-series multiplicability remains a separate arithmetic input.
-/

structure OnePointZeroPresentationAndSingularSeriesBridges
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) : Prop where
  ZERO_LINE_PRESENTATION :
    ZeroLineTaskPresentation U
  ONE_POINT :
    AHVRSectorStatementMinimal U AX .onePoint ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U ZERO_LINE_PRESENTATION M))
        .onePoint
  AFFINE_SINGULAR_SERIES :
    AffineSingularSeriesSector

/-- Assemble the full pointwise atlas from one bridge and two explicit inputs. -/
theorem OnePointZeroPresentationAndSingularSeriesBridges.toPointwise
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    {M : HausdorffMomentData}
    (B : OnePointZeroPresentationAndSingularSeriesBridges U AX M) :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt
          (gpTraceDataOfHausdorff
            (hausdorffWithZeroLineAndArithmeticTraces
              AX.AX_CAYLEY_STRUCTURAL U B.ZERO_LINE_PRESENTATION M))
          sector := by
  intro sector
  cases sector with
  | zeroLine =>
      exact
        AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP_FOR_AX
          U AX B.ZERO_LINE_PRESENTATION M
  | onePoint => exact B.ONE_POINT
  | affineCorrelation =>
      exact
        AHVR_AFFINE_CORRELATION_IFF_PRESENTED_CANONICAL_GP
          U AX B.ZERO_LINE_PRESENTATION M B.AFFINE_SINGULAR_SERIES
  | affineTail =>
      exact
        AHVR_AFFINE_TAIL_IFF_PRESENTED_CANONICAL_GP
          U AX B.ZERO_LINE_PRESENTATION M
  | twinPair =>
      exact
        AHVR_TWIN_IFF_PRESENTED_CANONICAL_GP
          U AX B.ZERO_LINE_PRESENTATION M
  | goldbachReflection =>
      exact
        AHVR_GOLDBACH_IFF_PRESENTED_CANONICAL_GP
          U AX B.ZERO_LINE_PRESENTATION M

/-- The non-one-point representation boundary is now explicit data, not a WX equivalence. -/
theorem ALL_BUT_ONE_POINT_ARE_THEOREMIC
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ZeroLineTaskPresentation U)
    (M : HausdorffMomentData)
    (hSingular : AffineSingularSeriesSector) :
    (AHVRSectorStatementMinimal U AX .zeroLine ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .zeroLine) ∧
    (AHVRSectorStatementMinimal U AX .affineCorrelation ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .affineCorrelation) ∧
    (AHVRSectorStatementMinimal U AX .affineTail ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .affineTail) ∧
    (AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .twinPair) ∧
    (AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff
          (hausdorffWithZeroLineAndArithmeticTraces
            AX.AX_CAYLEY_STRUCTURAL U P M))
        .goldbachReflection) :=
  ⟨AHVR_ZERO_LINE_IFF_PRESENTED_CANONICAL_GP_FOR_AX U AX P M,
    AHVR_AFFINE_CORRELATION_IFF_PRESENTED_CANONICAL_GP
      U AX P M hSingular,
    AHVR_AFFINE_TAIL_IFF_PRESENTED_CANONICAL_GP U AX P M,
    AHVR_TWIN_IFF_PRESENTED_CANONICAL_GP U AX P M,
    AHVR_GOLDBACH_IFF_PRESENTED_CANONICAL_GP U AX P M⟩

#print axioms MasterPackage.AHVRCanonicalGPBridgeV25.OnePointZeroPresentationAndSingularSeriesBridges.toPointwise
#print axioms MasterPackage.AHVRCanonicalGPBridgeV25.ALL_BUT_ONE_POINT_ARE_THEOREMIC

end MasterPackage.AHVRCanonicalGPBridgeV25
