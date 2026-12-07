import MasterPackage.ChallengerAtlas
import MasterPackage.GoldbachExact
import MasterPackage.DicksonExact

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ChallengerAtlasV2

open LanglandsAssembly
open SectorIdentity
open ChallengerAtlas

/-!
# Challenger exactness atlas V2

Exact sectors:
* zero-line <-> Universal RH;
* affine-tail <-> Dickson;
* twin GP-tail <-> Twin Prime Conjecture;
* Goldbach all-range weighted positivity <-> Strong Goldbach.

Receiving-only sectors:
* one-point -> sharp AHVRPNT;
* affine-correlation -> Hardy--Littlewood.
-/

theorem MASTER_AFFINE_TAIL_IFF_CHALLENGER_DICKSON
    (U : UniversalCompletedLFamily) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .affineTail ↔
      CHALLENGER_DICKSON := by
  change
    ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector ↔
      ChallengerDefinitions.FiniteAffineSystem.DicksonConjecture
  exact
    DicksonExact.DICKSON_IFF_AFFINE_TAIL_PRIME_COUNT_POSITIVE.symm

theorem MASTER_GOLDBACH_IFF_CHALLENGER_STRONG_GOLDBACH
    (U : UniversalCompletedLFamily) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .goldbachReflection ↔
      CHALLENGER_STRONG_GOLDBACH := by
  change
    ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector ↔
      GoldbachConjecture.FiniteCore.StrongGoldbach
  exact
    GoldbachExact.STRONG_GOLDBACH_IFF_ALL_RANGE_WEIGHTED_POSITIVE.symm

/--
Four exact Challenger equivalences and the two remaining receiving arrows.
-/
theorem MASTER_CHALLENGER_ATLAS_V2
    (U : UniversalCompletedLFamily) :
    (AHVRSectorStatement U REGISTERED_AX_INPUTS .zeroLine ↔
      CHALLENGER_UNIVERSAL_RH U) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .affineTail ↔
      CHALLENGER_DICKSON) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      CHALLENGER_TWIN_PRIME) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .goldbachReflection ↔
      CHALLENGER_STRONG_GOLDBACH) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .onePoint →
      CHALLENGER_AHVRPNT) ∧
     (AHVRSectorStatement U REGISTERED_AX_INPUTS .affineCorrelation →
      CHALLENGER_HARDY_LITTLEWOOD))))) := by
  exact
    ⟨MASTER_ZERO_LINE_IFF_CHALLENGER_UNIVERSAL_RH U,
      ⟨MASTER_AFFINE_TAIL_IFF_CHALLENGER_DICKSON U,
        ⟨MASTER_TWIN_IFF_CHALLENGER_TPC U,
          ⟨MASTER_GOLDBACH_IFF_CHALLENGER_STRONG_GOLDBACH U,
            ⟨MASTER_ONE_POINT_TO_CHALLENGER_AHVRPNT U,
              MASTER_AFFINE_TO_CHALLENGER_HARDY_LITTLEWOOD U⟩⟩⟩⟩⟩

#print axioms MasterPackage.ChallengerAtlasV2.MASTER_CHALLENGER_ATLAS_V2

end MasterPackage.ChallengerAtlasV2
