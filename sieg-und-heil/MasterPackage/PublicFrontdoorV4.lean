import MasterPackage.FiveFormulationsV2
import MasterPackage.RegisteredTwinRibs
import MasterPackage.ChallengerAtlasV4

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV4

open LanglandsAssembly
open SectorIdentity
open FiveFormulations
open MomentBKQRRib
open FiveFormulationsV2
open RegisteredTwinRibs
open ChallengerAtlasV4
open SpecialisationAtlas
open SpecialisationAtlasV2

/-!
# MASTER_PACKAGE public conditional front door V4

Compared with V3, the HVR/BKQR equivalence is now a theorem of the common
Hausdorff moment model. The public package therefore needs only three external
representation ribs:

* AHVR <-> GP;
* GP <-> HVR moment convergence;
* derived BKQR <-> Herglotz.

All six Challenger faces remain exact at their appropriate specialization
level.
-/

structure PublicClosureResultV4
    (U : UniversalCompletedLFamily)
    (GP : GPData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) : Prop where
  masterPackage :
    MASTER_PACKAGE
      U REGISTERED_AX_INPUTS
      (reducedRepresentationFamilies GP M HERGLOTZ)
  challengers :
    CHALLENGERS U
  challengerAtlasV4 :
    (AHVRSectorStatement U REGISTERED_AX_INPUTS .zeroLine ↔
      CHALLENGER_UNIVERSAL_RH U) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .affineTail ↔
      CHALLENGER_DICKSON) ∧
    ((SPECIALISATION_FIXED_SHIFT ↔
      CHALLENGER_HARDY_LITTLEWOOD) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      CHALLENGER_TWIN_PRIME) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .goldbachReflection ↔
      CHALLENGER_STRONG_GOLDBACH) ∧
     (SPECIALISATION_SHARP_AHVRPNT ↔
      CHALLENGER_AHVRPNT)))))
  hvrBkqrTheoremic :
    HVRMomentFormulation M ↔
      BKQRFormulation (derivedBKQRData M)
  registeredTwinAtlas :
    (AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_HVR_BERNSTEIN_EDGE) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_HVR_RESOLVENT_EDGE) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_PRINCIPAL_AHVR_EDGE) ∧
    (AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_PRINCIPAL_AHVRPNT_EDGE A I)))

theorem MASTER_PACKAGE_PUBLIC_CONDITIONAL_CLOSURE_V4
    (U : UniversalCompletedLFamily)
    (GP : GPData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInput U REGISTERED_AX_INPUTS)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInput
        U REGISTERED_AX_INPUTS GP M HERGLOTZ) :
    PublicClosureResultV4 U GP M HERGLOTZ A I := by
  have hmain :
      MASTER_PACKAGE
          U REGISTERED_AX_INPUTS
          (reducedRepresentationFamilies GP M HERGLOTZ) ∧
        CHALLENGERS U :=
    REGISTERED_AX_REDUCED_FIVE_FORMULATION_CLOSURE
      U GP M HERGLOTZ
      WX_MASTER_COMPLETION WX_EQUIVALENCE
  exact
    ⟨hmain.1,
      hmain.2,
      MASTER_CHALLENGER_ATLAS_V4 U,
      HVR_MOMENT_IFF_DERIVED_BKQR M,
      REGISTERED_TWIN_REPRESENTATION_ATLAS U A I⟩

#print axioms MasterPackage.PublicFrontdoorV4.MASTER_PACKAGE_PUBLIC_CONDITIONAL_CLOSURE_V4

end MasterPackage.PublicFrontdoorV4
