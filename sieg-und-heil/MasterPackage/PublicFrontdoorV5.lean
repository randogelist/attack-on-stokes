import MasterPackage.PublicFrontdoorV4
import MasterPackage.MasterObligations

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV5

open LanglandsAssembly
open SectorIdentity
open FiveFormulations
open MomentBKQRRib
open FiveFormulationsV2
open RegisteredTwinRibs
open PublicFrontdoorV4
open MasterObligations

/-!
# MASTER_PACKAGE public conditional front door V5

V5 removes the opaque master-completion packet from the public theorem type.

Instead, the one AHVR master identity is supplied through its exact six-sector
normal form:

* ZERO_LINE
* ONE_POINT
* AFFINE_CORRELATION
* AFFINE_TAIL
* TWIN_PAIR
* GOLDBACH_REFLECTION

The five-formulation side has already reduced HVR <-> BKQR to a theorem, so
only three external representation ribs remain.
-/

/--
Public V5 closure from six explicit sector obligations.
-/
theorem MASTER_PACKAGE_PUBLIC_CONDITIONAL_CLOSURE_V5
    (U : UniversalCompletedLFamily)
    (GP : GPData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A)
    (SECTORS : RegisteredSixSectorObligations U)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInput
        U REGISTERED_AX_INPUTS GP M HERGLOTZ) :
    PublicClosureResultV4 U GP M HERGLOTZ A I :=
  MASTER_PACKAGE_PUBLIC_CONDITIONAL_CLOSURE_V4
    U GP M HERGLOTZ A I
    (masterCorrelationWorkInputOfSixSectors U SECTORS)
    WX_EQUIVALENCE

#print axioms MasterPackage.PublicFrontdoorV5.MASTER_PACKAGE_PUBLIC_CONDITIONAL_CLOSURE_V5

end MasterPackage.PublicFrontdoorV5
