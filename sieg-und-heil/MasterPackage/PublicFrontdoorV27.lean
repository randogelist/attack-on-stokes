import MasterPackage.PublicFrontdoorV26
import MasterPackage.GPMasterInputV27

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV27

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open OnePointSectorGPRib
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open PublicFrontdoorV21
open PublicFrontdoorV26
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE one-GP-master public front door V27

V27 removes the six-sector packet as an independent public input.  Under the
explicit zero, one-point, and singular-series providers, one common GP
formulation is exactly equivalent to the six AHVR sectors and therefore closes
the V26 package.
-/

/-- Generic V27 closure from one common GP formulation. -/
theorem MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (GP_MASTER : MASTER_FORMULATION_GP_EXPLICIT U AX M PROVIDERS)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData (allSectorHausdorffData U AX M PROVIDERS))
        D.toHerglotzData) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (allSectorHausdorffData U AX M PROVIDERS)
      D
      AX
      BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_EXPLICIT_PROVIDER_PUBLIC_CONDITIONAL_CLOSURE_V26
    U M D AX
    (sixSectorObligationsOfExplicitGP U AX M PROVIDERS GP_MASTER)
    PROVIDERS
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Native-Cayley V27 result type. -/
abbrev NativeCayleyOneGPMasterPublicClosureResultV27
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (P : ExplicitAHVRGPProviders U)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (allSectorHausdorffData U NATIVE_CAYLEY_MINIMAL_AX_INPUTS M P))
      D.toHerglotzData) : Prop :=
  GenuineInterpolatingSeriesPublicClosureResultV21
    U
    (allSectorHausdorffData U NATIVE_CAYLEY_MINIMAL_AX_INPUTS M P)
    D
    NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    S

/-- Current native-Cayley one-GP-master capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (GP_MASTER :
      MASTER_FORMULATION_GP_EXPLICIT
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS M PROVIDERS)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData
          (allSectorHausdorffData
            U NATIVE_CAYLEY_MINIMAL_AX_INPUTS M PROVIDERS))
        D.toHerglotzData) :
    NativeCayleyOneGPMasterPublicClosureResultV27
      U M D PROVIDERS BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    PROVIDERS
    GP_MASTER
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.PublicFrontdoorV27.MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
#print axioms MasterPackage.PublicFrontdoorV27.NATIVE_CAYLEY_MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27

end MasterPackage.PublicFrontdoorV27