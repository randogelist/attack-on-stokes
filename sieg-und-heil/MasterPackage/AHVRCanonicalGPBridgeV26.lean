import MasterPackage.AllSectorTraceGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AHVRCanonicalGPBridgeV26

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open AffineCorrelationSectorGPRib
open ZeroLineSectorGPRib
open OnePointSectorGPRib
open AllSectorTraceGPRib

/-!
# Provider-level AHVR/canonical-GP packet

No sectorwise logical equivalence remains as an input.  The full atlas is
constructed from the exact mathematical providers:

* a complete countable presentation of all universal nontrivial zeros;
* one character-wise sharp AHVRPNT endpoint with complete reconstruction-task
  presentation;
* Euler-product multiplicability for every eligible affine singular series.

This carrier lives in `Type`, not `Prop`, because the first two fields are
actual provider data used to define the canonical moment tower.
-/

structure ExplicitAHVRGPProviders
    (U : UniversalCompletedLFamily) where
  ZERO_LINE_PRESENTATION :
    ZeroLineTaskPresentation U
  ONE_POINT_REALIZATION :
    OnePointGPRealization
  AFFINE_SINGULAR_SERIES :
    AffineSingularSeriesSector

/-- The provider packet theoremically generates the full six-sector atlas. -/
theorem ExplicitAHVRGPProviders.toPointwise
    {U : UniversalCompletedLFamily}
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData)
    (P : ExplicitAHVRGPProviders U) :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt
          (gpTraceDataOfHausdorff
            (hausdorffWithAllSectorTraces
              AX.AX_CAYLEY_STRUCTURAL U
              P.ZERO_LINE_PRESENTATION
              P.ONE_POINT_REALIZATION.presentation
              M))
          sector :=
  ALL_SECTOR_AHVR_IFF_CANONICAL_GP
    U AX
    P.ZERO_LINE_PRESENTATION
    P.ONE_POINT_REALIZATION
    M
    P.AFFINE_SINGULAR_SERIES

#print axioms MasterPackage.AHVRCanonicalGPBridgeV26.ExplicitAHVRGPProviders.toPointwise

end MasterPackage.AHVRCanonicalGPBridgeV26
