import MasterPackage.PublicFrontdoorV27

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV19

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open PublicFrontdoorV21
open PublicFrontdoorV27
open NativeCayleyMinimalAX

/-!
# One-GP-master MASTER_PACKAGE frontier V19

The six named AHVR sector fields are replaced by one common GP formulation.
All AHVR/canonical-GP ribs are generated from the explicit provider packet.
-/

structure MASTER_FRONTIER_V19
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  AHVR_GP_PROVIDERS :
    ExplicitAHVRGPProviders U
  GP_MASTER :
    MASTER_FORMULATION_GP_EXPLICIT U AX M AHVR_GP_PROVIDERS
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (allSectorHausdorffData U AX M AHVR_GP_PROVIDERS))
      D.toHerglotzData

/-- Generic V19 frontier closes the generic V27 result. -/
theorem MASTER_FRONTIER_V19_CLOSES_V27
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V19 U M D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (allSectorHausdorffData U AX M F.AHVR_GP_PROVIDERS)
      D
      AX
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
    U M D AX
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Current native-Cayley V19 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V19
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V19 U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V19 frontier closes the current V27 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V19_CLOSES_V27
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V19 U M D) :
    NativeCayleyOneGPMasterPublicClosureResultV27
      U M D
      F.AHVR_GP_PROVIDERS
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_ONE_GP_MASTER_PUBLIC_CONDITIONAL_CLOSURE_V27
    U M D
    F.AHVR_GP_PROVIDERS
    F.GP_MASTER
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.FrontierV19.MASTER_FRONTIER_V19_CLOSES_V27
#print axioms MasterPackage.FrontierV19.NATIVE_CAYLEY_MASTER_FRONTIER_V19_CLOSES_V27

end MasterPackage.FrontierV19
