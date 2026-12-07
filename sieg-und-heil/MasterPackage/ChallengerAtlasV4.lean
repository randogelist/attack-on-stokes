import MasterPackage.ChallengerAtlasV3
import MasterPackage.SpecialisationAtlasV2

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ChallengerAtlasV4

open LanglandsAssembly
open SectorIdentity
open ChallengerAtlas
open ChallengerAtlasV2
open ChallengerAtlasV3
open SpecialisationAtlas
open SpecialisationAtlasV2

/-!
# Challenger exactness atlas V4

Every named Challenger is now an exact proposition at its appropriate
specialization level.

Four Challengers coincide with direct master sectors:
* Universal RH;
* Dickson;
* Twin Prime;
* Strong Goldbach.

Two use natural restrictions of stronger master sectors:
* all-affine -> fixed-shift <-> Hardy--Littlewood;
* character-wise sharp lift -> sharp reconstruction <-> AHVRPNT.

This does not claim the stronger master sectors are equivalent to those weaker
restrictions.
-/

/-- Six exact Challenger specializations. -/
theorem MASTER_CHALLENGER_ATLAS_V4
    (U : UniversalCompletedLFamily) :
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
      CHALLENGER_AHVRPNT))))) := by
  exact
    ⟨MASTER_ZERO_LINE_IFF_CHALLENGER_UNIVERSAL_RH U,
      ⟨MASTER_AFFINE_TAIL_IFF_CHALLENGER_DICKSON U,
        ⟨SPECIALISATION_FIXED_SHIFT_IFF_CHALLENGER_HARDY_LITTLEWOOD,
          ⟨MASTER_TWIN_IFF_CHALLENGER_TPC U,
            ⟨MASTER_GOLDBACH_IFF_CHALLENGER_STRONG_GOLDBACH U,
              SPECIALISATION_SHARP_AHVRPNT_IFF_CHALLENGER_AHVRPNT⟩⟩⟩⟩⟩

/--
The one AHVR master identity reaches all six exact specialization faces.
-/
theorem MASTER_AHVR_TO_ALL_SIX_EXACT_SPECIALISATIONS
    (U : UniversalCompletedLFamily)
    (h : MASTER_FORMULATION_AHVR U REGISTERED_AX_INPUTS) :
    (CHALLENGER_UNIVERSAL_RH U) ∧
    (CHALLENGER_DICKSON ∧
    (CHALLENGER_HARDY_LITTLEWOOD ∧
    (CHALLENGER_TWIN_PRIME ∧
    (CHALLENGER_STRONG_GOLDBACH ∧
     CHALLENGER_AHVRPNT)))) := by
  have hUniversal :=
    (MASTER_ZERO_LINE_IFF_CHALLENGER_UNIVERSAL_RH U).mp
      (SPECIALISATION_ZERO_LINE h)
  have hDickson :=
    (MASTER_AFFINE_TAIL_IFF_CHALLENGER_DICKSON U).mp
      (SPECIALISATION_AFFINE_TAIL h)
  have hHL :=
    SPECIALISATION_FIXED_SHIFT_IFF_CHALLENGER_HARDY_LITTLEWOOD.mp
      (MASTER_AFFINE_TO_SPECIALISATION_FIXED_SHIFT U
        (SPECIALISATION_AFFINE h))
  have hTPC :=
    (MASTER_TWIN_IFF_CHALLENGER_TPC U).mp
      (SPECIALISATION_TWIN_GP h)
  have hGoldbach :=
    (MASTER_GOLDBACH_IFF_CHALLENGER_STRONG_GOLDBACH U).mp
      (SPECIALISATION_GOLDBACH_REFLECTION h)
  have hAHVRPNT :=
    SPECIALISATION_SHARP_AHVRPNT_IFF_CHALLENGER_AHVRPNT.mp
      (MASTER_ONE_POINT_TO_SPECIALISATION_SHARP_AHVRPNT U
        (SPECIALISATION_ONE_POINT h))
  exact
    ⟨hUniversal,
      ⟨hDickson,
        ⟨hHL,
          ⟨hTPC,
            ⟨hGoldbach, hAHVRPNT⟩⟩⟩⟩⟩

#print axioms MasterPackage.ChallengerAtlasV4.MASTER_CHALLENGER_ATLAS_V4
#print axioms MasterPackage.ChallengerAtlasV4.MASTER_AHVR_TO_ALL_SIX_EXACT_SPECIALISATIONS

end MasterPackage.ChallengerAtlasV4
