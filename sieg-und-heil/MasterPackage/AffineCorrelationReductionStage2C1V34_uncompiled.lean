import MasterPackage.AffineNativeProvidersStage2C0V34_uncompiled
import MasterPackage.AffineCorrelationSectorGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineNativeStrippingStage2CV34

open ChallengerDefinitions
open AffineCorrelationSectorGPRib
open AffinePrimePowerStrippingV31

/-!
# V34 Stage 2C1: normalized correlation reduction — UNCOMPILED

This micro-rib uses the theoremic providers from Stage 2C0 to reconstruct the
literal affine-tail law and to remove the independent singular-series field
from the affine Hardy--Littlewood sector.

It imports V32 only through Stage 2C0 and does not import V33.  No native
work-pass, certification, database-admission, or binary-publication claim is
attached.
-/

/-- Normalized affine correlation reconstructs the literal affine-tail law. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
    (h : AffineNormalizedCorrelationSector) :
    AffineTailPrimeCountPositiveSector :=
  AFFINE_CORRELATION_AND_STRIPPING_TO_AFFINE_TAIL
    h NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

/-- The affine sector's only remaining conjectural content is correlation. -/
theorem AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION :
    AffineSector ↔ AffineNormalizedCorrelationSector :=
  ⟨fun h => (AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mp h).2,
    fun h => AFFINE_SECTOR_IFF_SINGULAR_AND_CORRELATION.mpr
      ⟨NATIVE_AFFINE_SINGULAR_SERIES_SECTOR, h⟩⟩

#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION

end MasterPackage.AffineNativeStrippingStage2CV34
