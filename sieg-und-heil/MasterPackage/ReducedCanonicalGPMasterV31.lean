import MasterPackage.AffinePrimePowerStrippingV31

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ReducedCanonicalGPMasterV31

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
open ReducedCanonicalGPMasterV30
open AffinePrimePowerStrippingV31
open MasterObligationsV5

/-!
# Three-coordinate canonical GP root V31

Under the explicit affine prime-power stripping provider, the normalized affine
correlation coordinate reconstructs the affine-tail coordinate.  Since affine
tail already reconstructs the twin coordinate, the remaining GP root contains
only zero-line, affine-correlation, and Goldbach coordinates.

The stripping provider remains an explicit analytic premise.  No unconditional
prime-power estimate is introduced here.
-/

/-- The three GP coordinates not supplied by one-point or the two reductions. -/
def MASTER_FORMULATION_GP_THREE_SECTOR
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
      .goldbachReflection

/-- The V30 four-coordinate root restricts to the three retained coordinates. -/
theorem THREE_SECTOR_GP_OF_FOUR_SECTOR_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (h : MASTER_FORMULATION_GP_FOUR_SECTOR U AX P) :
    MASTER_FORMULATION_GP_THREE_SECTOR U AX P :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Prime-power stripping restores affine tail from affine correlation. -/
theorem FOUR_SECTOR_GP_OF_THREE_SECTOR_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (h : MASTER_FORMULATION_GP_THREE_SECTOR U AX P) :
    MASTER_FORMULATION_GP_FOUR_SECTOR U AX P :=
  ⟨h.1,
    h.2.1,
    CANONICAL_AFFINE_CORRELATION_GP_TO_AFFINE_TAIL_GP
      U AX P STRIPPING h.2.1,
    h.2.2⟩

/-- Exact four-to-three-coordinate normal form under the stripping provider. -/
theorem FOUR_SECTOR_GP_IFF_THREE_SECTOR_GP_OF_STRIPPING
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_GP_FOUR_SECTOR U AX P ↔
      MASTER_FORMULATION_GP_THREE_SECTOR U AX P :=
  ⟨THREE_SECTOR_GP_OF_FOUR_SECTOR_GP U AX P,
    FOUR_SECTOR_GP_OF_THREE_SECTOR_GP U AX P STRIPPING⟩

/-- The AHVR master law is the three-coordinate GP root under stripping. -/
theorem MASTER_AHVR_IFF_THREE_SECTOR_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      MASTER_FORMULATION_GP_THREE_SECTOR U AX P :=
  (MASTER_AHVR_IFF_FOUR_SECTOR_GP U AX P).trans
    (FOUR_SECTOR_GP_IFF_THREE_SECTOR_GP_OF_STRIPPING
      U AX P STRIPPING)

/-- The three-coordinate root remains equivalent to all six named sectors. -/
theorem THREE_SECTOR_GP_IFF_SIX_SECTORS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_GP_THREE_SECTOR U AX P ↔
      Nonempty (SixSectorObligationsMinimal U AX) :=
  (FOUR_SECTOR_GP_IFF_THREE_SECTOR_GP_OF_STRIPPING
      U AX P STRIPPING).symm.trans
    (FOUR_SECTOR_GP_IFF_SIX_SECTORS U AX P)

#print axioms MasterPackage.ReducedCanonicalGPMasterV31.FOUR_SECTOR_GP_OF_THREE_SECTOR_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV31.FOUR_SECTOR_GP_IFF_THREE_SECTOR_GP_OF_STRIPPING
#print axioms MasterPackage.ReducedCanonicalGPMasterV31.MASTER_AHVR_IFF_THREE_SECTOR_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV31.THREE_SECTOR_GP_IFF_SIX_SECTORS

end MasterPackage.ReducedCanonicalGPMasterV31
