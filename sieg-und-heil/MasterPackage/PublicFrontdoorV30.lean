import MasterPackage.PublicFrontdoorV29
import MasterPackage.ReducedCanonicalGPMasterV30

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV30

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV29
open ReducedCanonicalGPMasterV30
open PublicFrontdoorV21
open PublicFrontdoorV29
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE four-coordinate GP public front door V30

The affine-tail coordinate reconstructs the canonical twin coordinate, so V30
accepts only four remaining GP limits and delegates to the passed V29-style
assembly after rebuilding the five-coordinate reduced root.
-/

/-- Generic V30 closure from the four-coordinate canonical GP root. -/
theorem MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (GP_MASTER_FOUR :
      MASTER_FORMULATION_GP_FOUR_SECTOR U AX PROVIDERS)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData
          (canonicalAllSectorHausdorffData U AX PROVIDERS))
        D.toHerglotzData) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (canonicalAllSectorHausdorffData U AX PROVIDERS)
      D
      AX
      BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_REDUCED_CANONICAL_GP_PUBLIC_CONDITIONAL_CLOSURE_V29
    U D AX
    PROVIDERS
    (REDUCED_GP_OF_FOUR_SECTOR_GP
      U AX PROVIDERS GP_MASTER_FOUR)
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Native-Cayley V30 result type. -/
abbrev NativeCayleyFourSectorGPPublicClosureResultV30
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (P : ExplicitAHVRGPProviders U)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData
          U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P))
      D.toHerglotzData) : Prop :=
  NativeCayleyReducedCanonicalGPPublicClosureResultV29
    U D P S

/-- Current native-Cayley four-coordinate capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (GP_MASTER_FOUR :
      MASTER_FORMULATION_GP_FOUR_SECTOR
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData
          (canonicalAllSectorHausdorffData
            U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS))
        D.toHerglotzData) :
    NativeCayleyFourSectorGPPublicClosureResultV30
      U D PROVIDERS BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
    U D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    PROVIDERS
    GP_MASTER_FOUR
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.PublicFrontdoorV30.MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
#print axioms MasterPackage.PublicFrontdoorV30.NATIVE_CAYLEY_MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30

end MasterPackage.PublicFrontdoorV30
