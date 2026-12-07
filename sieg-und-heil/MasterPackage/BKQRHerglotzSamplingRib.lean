import MasterPackage.FiveFormulations

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.BKQRHerglotzSamplingRib

open SectorIdentity
open FiveFormulations

/-!
# BKQR/Herglotz sampling rib

The previous public frontier treated

  BKQRAt B sector ↔ HerglotzAt H sector

as one opaque logical input.  Only one direction is genuinely global analytic
reconstruction.  The reverse direction is formal once the two BKQR moment
towers are identified with marked real coordinates of the Herglotz profile.

The marked coordinates below are deliberately fixed and disjoint:

* nonnegative integers encode the plus-moment tower;
* negative integers encode the first-difference tower.

The identification structure contains only exact coordinate equalities.  It
does not assert convergence or analytic reconstruction.
-/

/-- Marked profile coordinate for the BKQR plus-moment at index `m`. -/
def plusSample (m : ℕ) : ℂ :=
  (m : ℂ)

/-- Marked profile coordinate for the BKQR minus-moment at index `m`. -/
def minusSample (m : ℕ) : ℂ :=
  -((m + 1 : ℕ) : ℂ)

/--
Exact real-coordinate identification of both BKQR towers inside one Herglotz
profile.  All fields are equations; no convergence statement is included.
-/
structure BKQRHerglotzSamplingIdentification
    (B : BKQRData)
    (H : HerglotzData) : Prop where
  plusProfileRe :
    ∀ sector r m,
      (H.profile sector r (plusSample m)).re =
        B.plusMoment sector r m
  minusProfileRe :
    ∀ sector r m,
      (H.profile sector r (minusSample m)).re =
        B.minusMoment sector r m
  plusTargetRe :
    ∀ sector m,
      (H.targetProfile sector (plusSample m)).re =
        B.plusTarget sector m
  minusTargetRe :
    ∀ sector m,
      (H.targetProfile sector (minusSample m)).re =
        B.minusTarget sector m

/--
The remaining genuinely analytic direction: reconstruct pointwise Herglotz
profile convergence from both BKQR moment towers.
-/
structure BKQRToHerglotzReconstruction
    (B : BKQRData)
    (H : HerglotzData) : Prop where
  reconstruct :
    ∀ sector : MasterSector,
      BKQRAt B sector → HerglotzAt H sector

/--
Pointwise Herglotz convergence implies both BKQR towers by evaluating at the
marked coordinates and taking real parts.
-/
theorem HERGLOTZ_AT_TO_BKQR_AT_OF_SAMPLING
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (sector : MasterSector)
    (h : HerglotzAt H sector) :
    BKQRAt B sector := by
  intro m
  constructor
  · have hre :=
      (Complex.continuous_re.tendsto
        (H.targetProfile sector (plusSample m))).comp
        (h (plusSample m))
    simpa only [
      Function.comp_apply,
      I.plusProfileRe,
      I.plusTargetRe
    ] using hre
  · have hre :=
      (Complex.continuous_re.tendsto
        (H.targetProfile sector (minusSample m))).comp
        (h (minusSample m))
    simpa only [
      Function.comp_apply,
      I.minusProfileRe,
      I.minusTargetRe
    ] using hre

/-- Full-formulation version of the theoremic sampling direction. -/
theorem HERGLOTZ_FORMULATION_TO_BKQR_FORMULATION_OF_SAMPLING
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (h : HerglotzFormulation H) :
    BKQRFormulation B := by
  intro sector
  exact HERGLOTZ_AT_TO_BKQR_AT_OF_SAMPLING B H I sector (h sector)

/--
The former opaque equivalence is reconstructed from exact sampling plus only
the one-way analytic reconstruction provider.
-/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (R : BKQRToHerglotzReconstruction B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector := by
  constructor
  · exact R.reconstruct sector
  · exact HERGLOTZ_AT_TO_BKQR_AT_OF_SAMPLING B H I sector

/-- Full-formulation equivalence from the same split inputs. -/
theorem BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_SAMPLING_AND_RECONSTRUCTION
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (R : BKQRToHerglotzReconstruction B H) :
    BKQRFormulation B ↔ HerglotzFormulation H := by
  constructor
  · intro h sector
    exact R.reconstruct sector (h sector)
  · exact HERGLOTZ_FORMULATION_TO_BKQR_FORMULATION_OF_SAMPLING B H I

#print axioms MasterPackage.BKQRHerglotzSamplingRib.HERGLOTZ_AT_TO_BKQR_AT_OF_SAMPLING
#print axioms MasterPackage.BKQRHerglotzSamplingRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION

end MasterPackage.BKQRHerglotzSamplingRib
