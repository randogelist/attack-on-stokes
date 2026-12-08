import MasterPackage.AffineSingularSeriesConvergenceStage2BV34_uncompiled
import MasterPackage.AffinePrimePowerNativeBoundV32
import MasterPackage.AffineCorrelationSectorGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineNativeStrippingStage2CV34

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineTailTwinReductionV30
open AffineSingularSeriesConvergenceStage2BV34

/-!
# V34 Stage 2C: theoremic affine providers — UNCOMPILED

Stage 2B supplies genuine convergence and positivity for every eligible affine
singular series.  Combining that result with V32's prime-power contamination
estimate constructs the former singular-series and stripping providers.

This is the first V34 micro-stage that intentionally imports V32.  Stages 1A,
1B, 1C, 2A and 2B remain independent of V32 and V33.
-/

/-- The formerly explicit affine singular-series provider is theoremic. -/
theorem NATIVE_AFFINE_SINGULAR_SERIES_SECTOR :
    AffineSingularSeriesSector :=
  ELIGIBLE_SINGULAR_SERIES_CONVERGES

/-- Genuine convergence and positivity construct V31's stripping provider. -/
theorem NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE :
    AffinePrimePowerStrippingProvider :=
  NATIVE_STRIPPING_OF_POSITIVE_SINGULAR_SERIES
    ELIGIBLE_SINGULAR_SERIES_POSITIVE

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

/-- Normalized affine correlation implies literal Dickson. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
    (h : AffineNormalizedCorrelationSector) :
    FiniteAffineSystem.DicksonConjecture :=
  AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
    (NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h)

/-- Normalized affine correlation implies literal Twin Prime. -/
theorem NORMALIZED_AFFINE_CORRELATION_TO_TPC
    (h : AffineNormalizedCorrelationSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  AFFINE_TAIL_TO_TWIN_PRIME
    (NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL h)

#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_AFFINE_TAIL
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.AFFINE_HARDY_LITTLEWOOD_IFF_NORMALIZED_CORRELATION
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_DICKSON
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NORMALIZED_AFFINE_CORRELATION_TO_TPC

end MasterPackage.AffineNativeStrippingStage2CV34
