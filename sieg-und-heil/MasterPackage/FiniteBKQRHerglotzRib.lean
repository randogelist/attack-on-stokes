import MasterPackage.BKQRHerglotzSamplingRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.FiniteBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open BKQRHerglotzSamplingRib

/-!
# Finite-coordinate BKQR/Herglotz reconstruction

For a profile whose value at each `z` is an exact finite linear combination of
the BKQR plus and minus towers, BKQR convergence implies Herglotz-profile
convergence by finite-sum continuity.  No analytic reconstruction provider is
needed in this finite-coordinate subclass.

This does not assert that the intended full analytic Herglotz transform has
finite support.  It isolates and proves the finite algebraic part of the final
rib.
-/

/-- Exact finite linear-coordinate representation of one profile. -/
structure FiniteBKQRHerglotzRepresentation
    (B : BKQRData)
    (H : HerglotzData) where
  support : ℂ → Finset ℕ
  plusCoeff : ℂ → ℕ → ℂ
  minusCoeff : ℂ → ℕ → ℂ
  profile_eq :
    ∀ sector r z,
      (∑ m in support z,
          plusCoeff z m * (B.plusMoment sector r m : ℂ)) +
        (∑ m in support z,
          minusCoeff z m * (B.minusMoment sector r m : ℂ)) =
        H.profile sector r z
  target_eq :
    ∀ sector z,
      (∑ m in support z,
          plusCoeff z m * (B.plusTarget sector m : ℂ)) +
        (∑ m in support z,
          minusCoeff z m * (B.minusTarget sector m : ℂ)) =
        H.targetProfile sector z

/-- Finite linear reconstruction turns BKQR convergence into profile convergence. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_FINITE_REPRESENTATION
    (B : BKQRData)
    (H : HerglotzData)
    (R : FiniteBKQRHerglotzRepresentation B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector := by
  intro z
  have hplus :
      Tendsto
        (fun r : ℕ =>
          ∑ m in R.support z,
            R.plusCoeff z m * (B.plusMoment sector r m : ℂ))
        atTop
        (𝓝
          (∑ m in R.support z,
            R.plusCoeff z m * (B.plusTarget sector m : ℂ))) := by
    exact tendsto_finset_sum (R.support z) (fun m _hm => by
      have hm :
          Tendsto
            (fun r : ℕ => (B.plusMoment sector r m : ℂ))
            atTop
            (𝓝 (B.plusTarget sector m : ℂ)) := by
        simpa only [Function.comp_apply] using
          (Complex.continuous_ofReal.tendsto
            (B.plusTarget sector m)).comp (h m).1
      exact tendsto_const_nhds.mul hm)
  have hminus :
      Tendsto
        (fun r : ℕ =>
          ∑ m in R.support z,
            R.minusCoeff z m * (B.minusMoment sector r m : ℂ))
        atTop
        (𝓝
          (∑ m in R.support z,
            R.minusCoeff z m * (B.minusTarget sector m : ℂ))) := by
    exact tendsto_finset_sum (R.support z) (fun m _hm => by
      have hm :
          Tendsto
            (fun r : ℕ => (B.minusMoment sector r m : ℂ))
            atTop
            (𝓝 (B.minusTarget sector m : ℂ)) := by
        simpa only [Function.comp_apply] using
          (Complex.continuous_ofReal.tendsto
            (B.minusTarget sector m)).comp (h m).2
      exact tendsto_const_nhds.mul hm)
  simpa only [R.profile_eq, R.target_eq] using hplus.add hminus

/-- Full-formulation finite reconstruction theorem. -/
theorem BKQR_FORMULATION_TO_HERGLOTZ_FORMULATION_OF_FINITE_REPRESENTATION
    (B : BKQRData)
    (H : HerglotzData)
    (R : FiniteBKQRHerglotzRepresentation B H)
    (h : BKQRFormulation B) :
    HerglotzFormulation H := by
  intro sector
  exact BKQR_AT_TO_HERGLOTZ_AT_OF_FINITE_REPRESENTATION
    B H R sector (h sector)

/-- Package the finite theorem as the V13/V15 reconstruction interface. -/
def finiteRepresentationReconstruction
    (B : BKQRData)
    (H : HerglotzData)
    (R : FiniteBKQRHerglotzRepresentation B H) :
    BKQRToHerglotzReconstruction B H where
  reconstruct :=
    BKQR_AT_TO_HERGLOTZ_AT_OF_FINITE_REPRESENTATION B H R

/-- Exact BKQR/Herglotz equivalence for a sampled finite-coordinate profile. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_FINITE_REPRESENTATION
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (R : FiniteBKQRHerglotzRepresentation B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
    B H I (finiteRepresentationReconstruction B H R) sector

#print axioms MasterPackage.FiniteBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_FINITE_REPRESENTATION
#print axioms MasterPackage.FiniteBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_FINITE_REPRESENTATION

end MasterPackage.FiniteBKQRHerglotzRib
