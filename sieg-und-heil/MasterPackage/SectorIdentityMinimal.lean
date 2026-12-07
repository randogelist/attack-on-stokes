import MasterPackage.FiveFormulations

set_option autoImplicit false
noncomputable section

namespace MasterPackage.SectorIdentityMinimal

open LanglandsAssembly
open SectorIdentity

/-!
# Minimal AX carrier for the sector identity

`MasterPackage.SectorIdentity.AXInputs` mirrors the complete project registry,
but the six-sector AHVR definition reads only its structural Cayley field.
Carrying the other nine fields through the theorem type unnecessarily widens
its kernel dependency set.

This version keeps the existing `MasterSector` and `RepresentationFamilies`
interfaces while replacing the AX carrier by the one field actually consumed
by the sector law.
-/

/-- The only AX datum read by the sector-indexed AHVR formulation. -/
structure MinimalAXInputs where
  AX_CAYLEY_STRUCTURAL :
    ATierGrandRHStructural.IdentityPackage

/-- Direct registered minimal input; it does not route through the ten-field batch. -/
def REGISTERED_MINIMAL_AX_INPUTS : MinimalAXInputs where
  AX_CAYLEY_STRUCTURAL :=
    ATierableAxiomEndpoints.cayleyStructuralEndpoint

/-- The AHVR-side law attached to each internal sector under the minimal carrier. -/
def AHVRSectorStatementMinimal
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) :
    MasterSector → Prop
  | .zeroLine =>
      SpectralSpecialisations.ZeroLineSector AX.AX_CAYLEY_STRUCTURAL U
  | .onePoint =>
      SpectralSpecialisations.OnePointSector
  | .affineCorrelation =>
      ArithmeticSpecialisations.AffineSector
  | .affineTail =>
      ArithmeticSpecialisations.AffineTailPrimeCountPositiveSector
  | .twinPair =>
      ArithmeticSpecialisations.TwinGPTailSector
  | .goldbachReflection =>
      ArithmeticSpecialisations.GoldbachAllRangeWeightedPositiveSector

/-- One universal AHVR identity over the existing six-sector index. -/
def MASTER_FORMULATION_AHVR_MINIMAL
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) : Prop :=
  ∀ sector : MasterSector, AHVRSectorStatementMinimal U AX sector

/-- Pointwise equivalence of the minimal AHVR law and the four representations. -/
structure MasterEquivalenceAtlasMinimal
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : RepresentationFamilies) : Prop where
  ahvr_iff_gp :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔ R.gp sector
  gp_iff_hvr :
    ∀ sector : MasterSector,
      R.gp sector ↔ R.hvr sector
  hvr_iff_bkqr :
    ∀ sector : MasterSector,
      R.hvr sector ↔ R.bkqr sector
  bkqr_iff_herglotz :
    ∀ sector : MasterSector,
      R.bkqr sector ↔ R.herglotz sector

/-- Five formulations of the minimal sector identity. -/
def MASTER_PACKAGE_MINIMAL_AX
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : RepresentationFamilies) : Prop :=
  MASTER_FORMULATION_AHVR_MINIMAL U AX ∧
    (MASTER_FORMULATION_GP R ∧
      (MASTER_FORMULATION_HVR R ∧
        (MASTER_FORMULATION_BKQR R ∧ MASTER_FORMULATION_HERGLOTZ R)))

/-- Assemble all five formulations from the minimal AHVR identity. -/
theorem MASTER_PACKAGE_MINIMAL_OF_AHVR
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : RepresentationFamilies)
    (A : MasterEquivalenceAtlasMinimal U AX R)
    (h : MASTER_FORMULATION_AHVR_MINIMAL U AX) :
    MASTER_PACKAGE_MINIMAL_AX U AX R := by
  have hgp : MASTER_FORMULATION_GP R := by
    intro sector
    exact (A.ahvr_iff_gp sector).mp (h sector)
  have hhvr : MASTER_FORMULATION_HVR R := by
    intro sector
    exact (A.gp_iff_hvr sector).mp (hgp sector)
  have hbkqr : MASTER_FORMULATION_BKQR R := by
    intro sector
    exact (A.hvr_iff_bkqr sector).mp (hhvr sector)
  have hherglotz : MASTER_FORMULATION_HERGLOTZ R := by
    intro sector
    exact (A.bkqr_iff_herglotz sector).mp (hbkqr sector)
  exact ⟨h, ⟨hgp, ⟨hhvr, ⟨hbkqr, hherglotz⟩⟩⟩⟩

/-- The minimal AHVR identity still projects to all six named Challengers. -/
theorem MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (h : MASTER_FORMULATION_AHVR_MINIMAL U AX) :
    CHALLENGERS U := by
  have hUniversalRH : CHALLENGER_UNIVERSAL_RH U :=
    SpectralSpecialisations.ZERO_LINE_TO_UNIVERSAL_RH
      AX.AX_CAYLEY_STRUCTURAL U (h .zeroLine)
  have hAHVRPNT : CHALLENGER_AHVRPNT :=
    SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT (h .onePoint)
  have hDickson : CHALLENGER_DICKSON :=
    ArithmeticSpecialisations.AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
      (h .affineTail)
  have hHardyLittlewood : CHALLENGER_HARDY_LITTLEWOOD :=
    ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT
      (h .affineCorrelation)
  have hTwinPrime : CHALLENGER_TWIN_PRIME :=
    ArithmeticSpecialisations.TWIN_GP_TAIL_TO_TPC (h .twinPair)
  have hStrongGoldbach : CHALLENGER_STRONG_GOLDBACH :=
    ArithmeticSpecialisations.GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      (h .goldbachReflection)
  exact
    ⟨hUniversalRH,
      ⟨hAHVRPNT,
        ⟨hDickson,
          ⟨hHardyLittlewood,
            ⟨hTwinPrime, hStrongGoldbach⟩⟩⟩⟩⟩

/-- First minimal WX packet: the one sector-indexed AHVR identity. -/
structure MasterCorrelationWorkInputMinimal
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) : Prop where
  WX_AX_TO_MASTER_AHVR :
    MASTER_FORMULATION_AHVR_MINIMAL U AX

/-- Second minimal WX packet: the pointwise five-formulation atlas. -/
structure MasterEquivalenceWorkInputMinimal
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : RepresentationFamilies) : Prop where
  WX_MASTER_EQUIVALENCE_ATLAS :
    MasterEquivalenceAtlasMinimal U AX R

/-- Generic two-WX closure over the minimal carrier. -/
theorem TWO_WX_MASTER_PACKAGE_MINIMAL_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (R : RepresentationFamilies)
    (WX_MASTER_COMPLETION : MasterCorrelationWorkInputMinimal U AX)
    (WX_EQUIVALENCE : MasterEquivalenceWorkInputMinimal U AX R) :
    MASTER_PACKAGE_MINIMAL_AX U AX R ∧ CHALLENGERS U := by
  have hahvr : MASTER_FORMULATION_AHVR_MINIMAL U AX :=
    WX_MASTER_COMPLETION.WX_AX_TO_MASTER_AHVR
  have hmaster : MASTER_PACKAGE_MINIMAL_AX U AX R :=
    MASTER_PACKAGE_MINIMAL_OF_AHVR
      U AX R WX_EQUIVALENCE.WX_MASTER_EQUIVALENCE_ATLAS hahvr
  have hchallengers : CHALLENGERS U :=
    MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS U AX hahvr
  exact ⟨hmaster, hchallengers⟩

/-- Registered minimal closure; only the structural Cayley endpoint is fixed. -/
theorem REGISTERED_MINIMAL_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (R : RepresentationFamilies)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInputMinimal U REGISTERED_MINIMAL_AX_INPUTS)
    (WX_EQUIVALENCE :
      MasterEquivalenceWorkInputMinimal U REGISTERED_MINIMAL_AX_INPUTS R) :
    MASTER_PACKAGE_MINIMAL_AX U REGISTERED_MINIMAL_AX_INPUTS R ∧
      CHALLENGERS U :=
  TWO_WX_MASTER_PACKAGE_MINIMAL_DEFEATS_CHALLENGERS
    U REGISTERED_MINIMAL_AX_INPUTS R
    WX_MASTER_COMPLETION WX_EQUIVALENCE

#print axioms MasterPackage.SectorIdentityMinimal.MASTER_PACKAGE_MINIMAL_OF_AHVR
#print axioms MasterPackage.SectorIdentityMinimal.MASTER_FORMULATION_AHVR_MINIMAL_DEFEATS_CHALLENGERS
#print axioms MasterPackage.SectorIdentityMinimal.TWO_WX_MASTER_PACKAGE_MINIMAL_DEFEATS_CHALLENGERS
#print axioms MasterPackage.SectorIdentityMinimal.REGISTERED_MINIMAL_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS

end MasterPackage.SectorIdentityMinimal
