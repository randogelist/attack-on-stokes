import MasterPackage.AffineNativeProviderStage3V34_uncompiled
import MasterPackage.SeriesFreeAtomicMasterV35_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.NativeAtomicReducedProviderV36

open LanglandsAssembly
open SectorIdentityMinimal
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV31
open NativeCayleyMinimalAX
open AffineSingularSeriesConvergenceStage2V34
open AffineNativeProviderStage3V34
open SeriesFreeAtomicMasterV35

/-!
# V36 atomic master with reduced provider data — UNCOMPILED

This composition removes both historical auxiliary fields:

* no global BKQR/Herglotz interpolating-series object;
* no affine singular-series provider field.

The provider data are only a complete zero-line presentation and the explicit
one-point realization.  The remaining proposition is the three-coordinate GP
root: zero-line, affine correlation, and Goldbach.

The source depends on the staged V34 arithmetic and normalized atomic Herglotz
candidates.  It carries no native work-pass or certification claim.
-/

/-- Native-Cayley closure from reduced provider data and the three GP limits. -/
theorem NATIVE_CAYLEY_ATOMIC_REDUCED_PROVIDER_CLOSURE_V36
    (U : UniversalCompletedLFamily)
    (P : NativeAHVRGPProvidersV34 U)
    (GP_MASTER_THREE :
      MASTER_FORMULATION_GP_THREE_SECTOR
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.toExplicit) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
        (atomicCanonicalRepresentations
          U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.toExplicit) ∧
      CHALLENGERS U :=
  MASTER_PACKAGE_ATOMIC_SERIES_FREE_CONDITIONAL_CLOSURE_V35
    U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.toExplicit
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
    GP_MASTER_THREE

/-- Final prepared V36 frontier: two data fields plus one three-coordinate law. -/
structure NATIVE_ATOMIC_REDUCED_PROVIDER_FRONTIER_V36
    (U : UniversalCompletedLFamily) where
  PROVIDERS : NativeAHVRGPProvidersV34 U
  GP_MASTER_THREE :
    MASTER_FORMULATION_GP_THREE_SECTOR
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS.toExplicit

/-- The reduced V36 frontier closes all five formulations and all Challengers. -/
theorem NATIVE_ATOMIC_REDUCED_PROVIDER_FRONTIER_V36_CLOSES
    (U : UniversalCompletedLFamily)
    (F : NATIVE_ATOMIC_REDUCED_PROVIDER_FRONTIER_V36 U) :
    MASTER_PACKAGE_MINIMAL_AX U NATIVE_CAYLEY_MINIMAL_AX_INPUTS
        (atomicCanonicalRepresentations
          U NATIVE_CAYLEY_MINIMAL_AX_INPUTS F.PROVIDERS.toExplicit) ∧
      CHALLENGERS U :=
  NATIVE_CAYLEY_ATOMIC_REDUCED_PROVIDER_CLOSURE_V36
    U F.PROVIDERS F.GP_MASTER_THREE

#print axioms MasterPackage.NativeAtomicReducedProviderV36.NATIVE_CAYLEY_ATOMIC_REDUCED_PROVIDER_CLOSURE_V36
#print axioms MasterPackage.NativeAtomicReducedProviderV36.NATIVE_ATOMIC_REDUCED_PROVIDER_FRONTIER_V36_CLOSES

end MasterPackage.NativeAtomicReducedProviderV36
