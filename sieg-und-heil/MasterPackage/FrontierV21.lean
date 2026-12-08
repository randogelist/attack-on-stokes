import MasterPackage.PublicFrontdoorV29

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV21

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV29
open PublicFrontdoorV21
open PublicFrontdoorV29
open NativeCayleyMinimalAX

/-!
# Reduced canonical GP MASTER_PACKAGE frontier V21

The one-point GP limit is theoremic from the explicit one-point realization.
The active common-GP root therefore contains only the other five sector limits.
-/

structure MASTER_FRONTIER_V21
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  AHVR_GP_PROVIDERS :
    ExplicitAHVRGPProviders U
  GP_MASTER_REDUCED :
    MASTER_FORMULATION_GP_REDUCED U AX AHVR_GP_PROVIDERS
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData U AX AHVR_GP_PROVIDERS))
      D.toHerglotzData

/-- Generic V21 frontier closes the generic V29 result. -/
theorem MASTER_FRONTIER_V21_CLOSES_V29
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V21 U D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (canonicalAllSectorHausdorffData U AX F.AHVR_GP_PROVIDERS)
      D
      AX
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_REDUCED_CANONICAL_GP_PUBLIC_CONDITIONAL_CLOSURE_V29
    U D AX
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER_REDUCED
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Current native-Cayley V21 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V21
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V21 U D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V21 frontier closes the current V29 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V21_CLOSES_V29
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V21 U D) :
    NativeCayleyReducedCanonicalGPPublicClosureResultV29
      U D
      F.AHVR_GP_PROVIDERS
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_REDUCED_CANONICAL_GP_PUBLIC_CONDITIONAL_CLOSURE_V29
    U D
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER_REDUCED
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.FrontierV21.MASTER_FRONTIER_V21_CLOSES_V29
#print axioms MasterPackage.FrontierV21.NATIVE_CAYLEY_MASTER_FRONTIER_V21_CLOSES_V29

end MasterPackage.FrontierV21
