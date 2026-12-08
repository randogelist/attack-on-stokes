import MasterPackage.AffineSingularSeriesConvergenceStage2BV34_uncompiled
import MasterPackage.AffinePrimePowerNativeBoundV32

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineNativeStrippingStage2CV34

open ChallengerDefinitions
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesConvergenceStage2BV34

/-!
# V34 Stage 2C0: theoremic affine providers — UNCOMPILED

This micro-rib constructs only the two providers that used to be explicit
frontier fields:

* genuine convergence of every eligible affine singular series;
* the prime-power stripping provider obtained from genuine convergence and
  positivity.

This is the first staged V34 source that intentionally imports V32.  It does
not import V33.  No native work-pass, certification, database-admission, or
binary-publication claim is attached.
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

#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NATIVE_AFFINE_SINGULAR_SERIES_SECTOR
#print axioms MasterPackage.AffineNativeStrippingStage2CV34.NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE

end MasterPackage.AffineNativeStrippingStage2CV34
