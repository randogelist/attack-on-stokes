import MasterPackage.FrontierV5
import MasterPackage.PublicFrontdoorV14

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV6

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open MasterObligationsV5
open FrontierV5
open PublicFrontdoorV14
open NativeCayleyMinimalAX

/-!
# Native-Cayley MASTER_PACKAGE frontier V6

V6 is the current project-specific frontier.  It is exactly the generic V5
frontier instantiated with the native Cayley identity package, not the visible
registered structural axiom endpoint.
-/

abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V6
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop :=
  MASTER_FRONTIER_V5
    U G M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- The native-Cayley frontier closes the V14 public result. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V6_CLOSES_V14
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V6 U G M HERGLOTZ) :
    NativeCayleySampledHerglotzPublicClosureResultV14
      U G M HERGLOTZ :=
  NATIVE_CAYLEY_MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V14
    U G M HERGLOTZ
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.GP_HVR_IDENTIFICATION
    F.BKQR_HERGLOTZ_SAMPLING
    F.WX_BKQR_TO_HERGLOTZ

#print axioms MasterPackage.FrontierV6.NATIVE_CAYLEY_MASTER_FRONTIER_V6_CLOSES_V14

end MasterPackage.FrontierV6
