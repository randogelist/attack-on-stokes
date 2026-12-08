import MasterPackage.AffineTailTwinReductionV30

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ReducedCanonicalGPMasterV30

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV29
open AffineTailTwinReductionV30
open MasterObligationsV5

/-!
# Four-coordinate canonical GP root V30

The V29 root still listed the twin GP limit separately.  The affine-tail law is
strictly stronger: it contains the eligible affine system `n, n + 2`, hence
reconstructs cofinal twin primes and the canonical twin GP coordinate.

V30 retains only zero-line, affine-correlation, affine-tail, and Goldbach GP
limits.
-/

/-- The four GP coordinates not supplied by the one-point provider or affine-tail absorption. -/
def MASTER_FORMULATION_GP_FOUR_SECTOR
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) : Prop :=
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .zeroLine ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .affineCorrelation ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .affineTail ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .goldbachReflection

/-- The V29 reduced root restricts to the four non-twin coordinates. -/
theorem FOUR_SECTOR_GP_OF_REDUCED_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (h : MASTER_FORMULATION_GP_REDUCED U AX P) :
    MASTER_FORMULATION_GP_FOUR_SECTOR U AX P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- The affine-tail coordinate restores the omitted twin coordinate. -/
theorem REDUCED_GP_OF_FOUR_SECTOR_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (h : MASTER_FORMULATION_GP_FOUR_SECTOR U AX P) :
    MASTER_FORMULATION_GP_REDUCED U AX P := by
  refine ⟨h.1, ?_⟩
  refine ⟨h.2.1, ?_⟩
  refine ⟨h.2.2.1, ?_⟩
  refine ⟨?_, h.2.2.2⟩
  exact
    CANONICAL_AFFINE_TAIL_GP_TO_TWIN_GP
      U AX P h.2.2.1

/-- The five-coordinate V29 root is exactly the four-coordinate V30 root. -/
theorem REDUCED_GP_IFF_FOUR_SECTOR_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_GP_REDUCED U AX P ↔
      MASTER_FORMULATION_GP_FOUR_SECTOR U AX P :=
  ⟨FOUR_SECTOR_GP_OF_REDUCED_GP U AX P,
    REDUCED_GP_OF_FOUR_SECTOR_GP U AX P⟩

/-- The AHVR master law is exactly the four-coordinate canonical GP root. -/
theorem MASTER_AHVR_IFF_FOUR_SECTOR_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      MASTER_FORMULATION_GP_FOUR_SECTOR U AX P :=
  (MASTER_AHVR_IFF_REDUCED_GP U AX P).trans
    (REDUCED_GP_IFF_FOUR_SECTOR_GP U AX P)

/-- The four-coordinate root remains equivalent to the exact six named sectors. -/
theorem FOUR_SECTOR_GP_IFF_SIX_SECTORS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_GP_FOUR_SECTOR U AX P ↔
      Nonempty (SixSectorObligationsMinimal U AX) :=
  (REDUCED_GP_IFF_FOUR_SECTOR_GP U AX P).symm.trans
    (REDUCED_GP_IFF_SIX_SECTORS U AX P)

#print axioms MasterPackage.ReducedCanonicalGPMasterV30.REDUCED_GP_OF_FOUR_SECTOR_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV30.REDUCED_GP_IFF_FOUR_SECTOR_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV30.MASTER_AHVR_IFF_FOUR_SECTOR_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV30.FOUR_SECTOR_GP_IFF_SIX_SECTORS

end MasterPackage.ReducedCanonicalGPMasterV30
