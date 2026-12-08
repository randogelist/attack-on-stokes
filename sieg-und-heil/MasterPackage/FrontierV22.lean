import MasterPackage.PublicFrontdoorV30

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV22

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV30
open PublicFrontdoorV21
open PublicFrontdoorV30
open NativeCayleyMinimalAX

/-!
# Four-coordinate canonical GP MASTER_PACKAGE frontier V22

The one-point coordinate is supplied by its explicit endpoint realization.  The
twin coordinate is supplied by the stronger affine-tail coordinate.  The
remaining common-GP root therefore contains four limits.
-/

structure MASTER_FRONTIER_V22
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  AHVR_GP_PROVIDERS :
    ExplicitAHVRGPProviders U
  GP_MASTER_FOUR :
    MASTER_FORMULATION_GP_FOUR_SECTOR
      U AX AHVR_GP_PROVIDERS
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData U AX AHVR_GP_PROVIDERS))
      D.toHerglotzData

/-- Generic V22 frontier closes the generic V30 result. -/
theorem MASTER_FRONTIER_V22_CLOSES_V30
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V22 U D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (canonicalAllSectorHausdorffData U AX F.AHVR_GP_PROVIDERS)
      D
      AX
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
    U D AX
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER_FOUR
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Current native-Cayley V22 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V22
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V22 U D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V22 frontier closes the current V30 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V22_CLOSES_V30
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V22 U D) :
    NativeCayleyFourSectorGPPublicClosureResultV30
      U D
      F.AHVR_GP_PROVIDERS
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
    U D
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER_FOUR
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.FrontierV22.MASTER_FRONTIER_V22_CLOSES_V30
#print axioms MasterPackage.FrontierV22.NATIVE_CAYLEY_MASTER_FRONTIER_V22_CLOSES_V30

end MasterPackage.FrontierV22
