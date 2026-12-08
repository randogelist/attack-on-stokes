import MasterPackage.PublicFrontdoorV28

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV20

open LanglandsAssembly
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open PublicFrontdoorV21
open PublicFrontdoorV28
open NativeCayleyMinimalAX

/-!
# Canonical all-sector GP MASTER_PACKAGE frontier V20

The arbitrary background Hausdorff tower has disappeared.  The frontier now
contains only the explicit analytic/arithmetic provider packet, its one common
canonical GP law, and one genuine interpolating BKQR/Herglotz series.
-/

structure MASTER_FRONTIER_V20
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  AHVR_GP_PROVIDERS :
    ExplicitAHVRGPProviders U
  GP_MASTER :
    MASTER_FORMULATION_GP_CANONICAL U AX AHVR_GP_PROVIDERS
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData U AX AHVR_GP_PROVIDERS))
      D.toHerglotzData

/-- Generic V20 frontier closes the generic V28 result. -/
theorem MASTER_FRONTIER_V20_CLOSES_V28
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V20 U D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (canonicalAllSectorHausdorffData U AX F.AHVR_GP_PROVIDERS)
      D
      AX
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_CANONICAL_ALL_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V28
    U D AX
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Current native-Cayley V20 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V20
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V20 U D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V20 frontier closes the current V28 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V20_CLOSES_V28
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V20 U D) :
    NativeCayleyCanonicalAllSectorGPPublicClosureResultV28
      U D
      F.AHVR_GP_PROVIDERS
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_CANONICAL_ALL_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V28
    U D
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.FrontierV20.MASTER_FRONTIER_V20_CLOSES_V28
#print axioms MasterPackage.FrontierV20.NATIVE_CAYLEY_MASTER_FRONTIER_V20_CLOSES_V28

end MasterPackage.FrontierV20
