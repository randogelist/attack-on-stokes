import MasterPackage.ReducedCanonicalGPMasterV31
import LanglandsAssembly.PoissonLelongTopLevel

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsPLSICore

open LanglandsAssembly
open PoissonLelongTopLevel
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open AffinePrimePowerStrippingV31
open ReducedCanonicalGPMasterV31

/-!
# Shared PLSI and MASTER_PACKAGE zero-line sector

Both sides use the same literal UniversalCompletedLFamily. No RH,
prime-correlation, conservation or new AX inhabitant is declared.
The analytic PLSI adapter remains a genuine explicit provider.
-/

theorem ZERO_LINE_IFF_UNIVERSAL_PLSI
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (G : GlobalPLSIAdapter U.nontrivialZero) :
    AHVRSectorStatementMinimal U AX .zeroLine ↔ GlobalConservation G := by
  change UniversalCayleyZeroLoss AX.AX_CAYLEY_STRUCTURAL U ↔
    GlobalConservation G
  exact
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      AX.AX_CAYLEY_STRUCTURAL U).symm.trans
      (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH U G).symm

theorem CANONICAL_ZERO_LINE_GP_IFF_UNIVERSAL_PLSI
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero) :
    GPTraceMomentAt
      (gpTraceDataOfHausdorff (canonicalAllSectorHausdorffData U AX P))
      .zeroLine ↔ GlobalConservation G := by
  have h : AHVRSectorStatementMinimal U AX .zeroLine ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (canonicalAllSectorHausdorffData U AX P))
        .zeroLine :=
    P.toPointwise AX zeroBackgroundHausdorffData .zeroLine
  exact h.symm.trans (ZERO_LINE_IFF_UNIVERSAL_PLSI U AX G)

/-- Substitute the spectral coordinate, not the two arithmetic coordinates. -/
def MASTER_PLSI_AFFINE_REFLECTION
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero) : Prop :=
  GlobalConservation G ∧
  GPTraceMomentAt
    (gpTraceDataOfHausdorff (canonicalAllSectorHausdorffData U AX P))
    .affineCorrelation ∧
  GPTraceMomentAt
    (gpTraceDataOfHausdorff (canonicalAllSectorHausdorffData U AX P))
    .goldbachReflection

theorem THREE_SECTOR_GP_IFF_PLSI_AFFINE_REFLECTION
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero) :
    MASTER_FORMULATION_GP_THREE_SECTOR U AX P ↔
      MASTER_PLSI_AFFINE_REFLECTION U AX P G := by
  have hzero := CANONICAL_ZERO_LINE_GP_IFF_UNIVERSAL_PLSI U AX P G
  constructor
  · intro h
    exact ⟨hzero.mp h.1, h.2.1, h.2.2⟩
  · intro h
    exact ⟨hzero.mpr h.1, h.2.1, h.2.2⟩

theorem MASTER_AHVR_IFF_PLSI_AFFINE_REFLECTION
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero)
    (STRIPPING : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      MASTER_PLSI_AFFINE_REFLECTION U AX P G :=
  (MASTER_AHVR_IFF_THREE_SECTOR_GP U AX P STRIPPING).trans
    (THREE_SECTOR_GP_IFF_PLSI_AFFINE_REFLECTION U AX P G)

/-- The five-formulation master is unchanged; the atlas remains explicit. -/
theorem MASTER_PACKAGE_IFF_PLSI_AFFINE_REFLECTION
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (R : RepresentationFamilies)
    (A : MasterEquivalenceAtlasMinimal U AX R) :
    MASTER_PACKAGE_MINIMAL_AX U AX R ↔
      MASTER_PLSI_AFFINE_REFLECTION U AX P G := by
  have h := MASTER_AHVR_IFF_PLSI_AFFINE_REFLECTION U AX P G STRIPPING
  constructor
  · intro hmaster
    exact h.mp hmaster.1
  · intro hroot
    exact MASTER_PACKAGE_MINIMAL_OF_AHVR U AX R A (h.mpr hroot)

/-- The literal six existing challenger exits remain available. -/
theorem PLSI_AFFINE_REFLECTION_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (h : MASTER_PLSI_AFFINE_REFLECTION U AX P G) :
    CHALLENGERS U :=
  MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U AX
    ((MASTER_AHVR_IFF_PLSI_AFFINE_REFLECTION U AX P G STRIPPING).mpr h)

end MasterPackage.LanglandsPLSICore

#print axioms MasterPackage.LanglandsPLSICore.ZERO_LINE_IFF_UNIVERSAL_PLSI
#print axioms MasterPackage.LanglandsPLSICore.CANONICAL_ZERO_LINE_GP_IFF_UNIVERSAL_PLSI
#print axioms MasterPackage.LanglandsPLSICore.THREE_SECTOR_GP_IFF_PLSI_AFFINE_REFLECTION
#print axioms MasterPackage.LanglandsPLSICore.MASTER_AHVR_IFF_PLSI_AFFINE_REFLECTION
#print axioms MasterPackage.LanglandsPLSICore.MASTER_PACKAGE_IFF_PLSI_AFFINE_REFLECTION
#print axioms MasterPackage.LanglandsPLSICore.PLSI_AFFINE_REFLECTION_DEFEATS_CHALLENGERS
