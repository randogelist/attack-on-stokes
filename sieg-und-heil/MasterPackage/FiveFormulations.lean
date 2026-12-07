import MasterPackage.SectorIdentity

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.FiveFormulations

open SectorIdentity
open LanglandsAssembly

/-!
# Concrete five-formulation interfaces

These interfaces give the four non-AHVR formulations genuine analytic shapes:

* GP: trace-density convergence;
* HVR: resolvent/Stieltjes residue convergence;
* BKQR: two Hausdorff moment towers;
* Herglotz: analytic profile convergence.

The equivalence of these interfaces with the AHVR sector identity remains the
single explicit WX atlas input.
-/

/-- GP trace-density realization over the common master sectors. -/
structure GPData where
  traceDensity : MasterSector → ℕ → ℝ
  targetDensity : MasterSector → ℝ

def GPAt (D : GPData) (sector : MasterSector) : Prop :=
  Tendsto (D.traceDensity sector) atTop (𝓝 (D.targetDensity sector))

def GPFormulation (D : GPData) : Prop :=
  ∀ sector : MasterSector, GPAt D sector

/-- HVR/Stieltjes-resolvent realization. -/
structure HVRData where
  residue : MasterSector → ℕ → ℝ
  targetResidue : MasterSector → ℝ

def HVRAt (D : HVRData) (sector : MasterSector) : Prop :=
  Tendsto (D.residue sector) atTop (𝓝 (D.targetResidue sector))

def HVRFormulation (D : HVRData) : Prop :=
  ∀ sector : MasterSector, HVRAt D sector

/--
BKQR realization through the two Hausdorff moment towers corresponding to
positive moments and their first finite differences.
-/
structure BKQRData where
  plusMoment : MasterSector → ℕ → ℕ → ℝ
  minusMoment : MasterSector → ℕ → ℕ → ℝ
  plusTarget : MasterSector → ℕ → ℝ
  minusTarget : MasterSector → ℕ → ℝ

def BKQRAt (D : BKQRData) (sector : MasterSector) : Prop :=
  ∀ m : ℕ,
    Tendsto (fun r : ℕ => D.plusMoment sector r m)
      atTop (𝓝 (D.plusTarget sector m)) ∧
    Tendsto (fun r : ℕ => D.minusMoment sector r m)
      atTop (𝓝 (D.minusTarget sector m))

def BKQRFormulation (D : BKQRData) : Prop :=
  ∀ sector : MasterSector, BKQRAt D sector

/-- Herglotz analytic-profile realization. -/
structure HerglotzData where
  profile : MasterSector → ℕ → ℂ → ℂ
  targetProfile : MasterSector → ℂ → ℂ

def HerglotzAt (D : HerglotzData) (sector : MasterSector) : Prop :=
  ∀ z : ℂ,
    Tendsto (fun r : ℕ => D.profile sector r z)
      atTop (𝓝 (D.targetProfile sector z))

def HerglotzFormulation (D : HerglotzData) : Prop :=
  ∀ sector : MasterSector, HerglotzAt D sector

/-- Convert the four concrete analytic interfaces into the common representation carrier. -/
def representationFamilies
    (GP : GPData)
    (HVR : HVRData)
    (BKQR : BKQRData)
    (HERGLOTZ : HerglotzData) :
    RepresentationFamilies where
  gp := GPAt GP
  hvr := HVRAt HVR
  bkqr := BKQRAt BKQR
  herglotz := HerglotzAt HERGLOTZ

theorem gp_formulation_eq
    (GP : GPData) (HVR : HVRData)
    (BKQR : BKQRData) (HERGLOTZ : HerglotzData) :
    MASTER_FORMULATION_GP
        (representationFamilies GP HVR BKQR HERGLOTZ) ↔
      GPFormulation GP := by
  rfl

theorem hvr_formulation_eq
    (GP : GPData) (HVR : HVRData)
    (BKQR : BKQRData) (HERGLOTZ : HerglotzData) :
    MASTER_FORMULATION_HVR
        (representationFamilies GP HVR BKQR HERGLOTZ) ↔
      HVRFormulation HVR := by
  rfl

theorem bkqr_formulation_eq
    (GP : GPData) (HVR : HVRData)
    (BKQR : BKQRData) (HERGLOTZ : HerglotzData) :
    MASTER_FORMULATION_BKQR
        (representationFamilies GP HVR BKQR HERGLOTZ) ↔
      BKQRFormulation BKQR := by
  rfl

theorem herglotz_formulation_eq
    (GP : GPData) (HVR : HVRData)
    (BKQR : BKQRData) (HERGLOTZ : HerglotzData) :
    MASTER_FORMULATION_HERGLOTZ
        (representationFamilies GP HVR BKQR HERGLOTZ) ↔
      HerglotzFormulation HERGLOTZ := by
  rfl

/--
Concrete four-interface equivalence packet against the AHVR sector identity.
-/
structure FiveFormulationEquivalenceInput
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (GP : GPData)
    (HVR : HVRData)
    (BKQR : BKQRData)
    (HERGLOTZ : HerglotzData) : Prop where
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatement U AX sector ↔ GPAt GP sector
  WX_GP_IFF_HVR :
    ∀ sector : MasterSector,
      GPAt GP sector ↔ HVRAt HVR sector
  WX_HVR_IFF_BKQR :
    ∀ sector : MasterSector,
      HVRAt HVR sector ↔ BKQRAt BKQR sector
  WX_BKQR_IFF_HERGLOTZ :
    ∀ sector : MasterSector,
      BKQRAt BKQR sector ↔ HerglotzAt HERGLOTZ sector

def FiveFormulationEquivalenceInput.toAtlas
    {U : UniversalCompletedLFamily}
    {AX : AXInputs}
    {GP : GPData}
    {HVR : HVRData}
    {BKQR : BKQRData}
    {HERGLOTZ : HerglotzData}
    (W : FiveFormulationEquivalenceInput U AX GP HVR BKQR HERGLOTZ) :
    MasterEquivalenceAtlas U AX
      (representationFamilies GP HVR BKQR HERGLOTZ) where
  ahvr_iff_gp := W.WX_AHVR_IFF_GP
  gp_iff_hvr := W.WX_GP_IFF_HVR
  hvr_iff_bkqr := W.WX_HVR_IFF_BKQR
  bkqr_iff_herglotz := W.WX_BKQR_IFF_HERGLOTZ

/--
Concrete five-formulation conditional closure.
-/
theorem REGISTERED_AX_CONCRETE_FIVE_FORMULATION_CLOSURE
    (U : UniversalCompletedLFamily)
    (GP : GPData)
    (HVR : HVRData)
    (BKQR : BKQRData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInput U REGISTERED_AX_INPUTS)
    (WX_EQUIVALENCE :
      FiveFormulationEquivalenceInput
        U REGISTERED_AX_INPUTS GP HVR BKQR HERGLOTZ) :
    MASTER_PACKAGE
        U REGISTERED_AX_INPUTS
        (representationFamilies GP HVR BKQR HERGLOTZ) ∧
      CHALLENGERS U := by
  exact
    REGISTERED_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
      U
      (representationFamilies GP HVR BKQR HERGLOTZ)
      WX_MASTER_COMPLETION
      ⟨WX_EQUIVALENCE.toAtlas⟩

#print axioms MasterPackage.FiveFormulations.REGISTERED_AX_CONCRETE_FIVE_FORMULATION_CLOSURE

end MasterPackage.FiveFormulations
