import MasterPackage.ScaledReciprocalTailBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.CoefficientExpansionBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open FiniteBKQRHerglotzRib
open TailMajorantBKQRHerglotzRib
open ScaledReciprocalTailBKQRHerglotzRib

/-!
# Explicit BKQR coefficient expansions

The V18 tail interface still accepts an arbitrary family of finite profiles and
then separately asks for a finite BKQR-coordinate representation at every
truncation.  Here the finite profiles are defined directly as the first `N`
terms of one visible plus/minus coefficient expansion.

Consequently the finite-coordinate representation is definitional.  The only
analytic input left on this edge is the scaled reciprocal estimate for the
remainder of that explicit expansion.
-/

/-- The first `N` BKQR-coordinate terms of one profile. -/
def coefficientProfileApprox
    (B : BKQRData)
    (plusCoeff minusCoeff : ℂ → ℕ → ℂ)
    (N : ℕ)
    (sector : MasterSector)
    (r : ℕ)
    (z : ℂ) : ℂ :=
  (∑ m in Finset.range N,
      plusCoeff z m * (B.plusMoment sector r m : ℂ)) +
    (∑ m in Finset.range N,
      minusCoeff z m * (B.minusMoment sector r m : ℂ))

/-- The first `N` BKQR-coordinate terms of the target profile. -/
def coefficientTargetApprox
    (B : BKQRData)
    (plusCoeff minusCoeff : ℂ → ℕ → ℂ)
    (N : ℕ)
    (sector : MasterSector)
    (z : ℂ) : ℂ :=
  (∑ m in Finset.range N,
      plusCoeff z m * (B.plusTarget sector m : ℂ)) +
    (∑ m in Finset.range N,
      minusCoeff z m * (B.minusTarget sector m : ℂ))

/--
One explicit coefficient expansion with a uniform scaled reciprocal remainder.
The coefficient functions and the constant are data; the two displayed bounds
are the remaining analytic estimates.
-/
structure BKQRHerglotzCoefficientExpansion
    (B : BKQRData)
    (H : HerglotzData) where
  plusCoeff : ℂ → ℕ → ℂ
  minusCoeff : ℂ → ℕ → ℂ
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  profile_dist_le :
    ∀ N sector r z,
      dist (H.profile sector r z)
        (coefficientProfileApprox
          B plusCoeff minusCoeff N sector r z) ≤
        constant / ((N : ℝ) + 1)
  target_dist_le :
    ∀ N sector z,
      dist
        (coefficientTargetApprox
          B plusCoeff minusCoeff N sector z)
        (H.targetProfile sector z) ≤
        constant / ((N : ℝ) + 1)

/-- The explicit coefficient expansion supplies the scaled reciprocal tail data. -/
def BKQRHerglotzCoefficientExpansion.toScaledReciprocalTailData
    {B : BKQRData}
    {H : HerglotzData}
    (C : BKQRHerglotzCoefficientExpansion B H) :
    HerglotzScaledReciprocalTailData H where
  profileApprox :=
    coefficientProfileApprox B C.plusCoeff C.minusCoeff
  targetApprox :=
    coefficientTargetApprox B C.plusCoeff C.minusCoeff
  constant := C.constant
  constant_nonneg := C.constant_nonneg
  profile_dist_le := C.profile_dist_le
  target_dist_le := C.target_dist_le

/-- Every fixed coefficient truncation is definitionally a finite BKQR profile. -/
def BKQRHerglotzCoefficientExpansion.finiteRepresentation
    {B : BKQRData}
    {H : HerglotzData}
    (C : BKQRHerglotzCoefficientExpansion B H)
    (N : ℕ) :
    FiniteBKQRHerglotzRepresentation
      B
      (C.toScaledReciprocalTailData.toTailMajorantData
        .toTruncationData.approximation N) where
  support := fun _ => Finset.range N
  plusCoeff := C.plusCoeff
  minusCoeff := C.minusCoeff
  profile_eq := by
    intro sector r z
    rfl
  target_eq := by
    intro sector z
    rfl

/-- Explicit coefficient expansions supply the complete scaled-tail representation. -/
def BKQRHerglotzCoefficientExpansion.toScaledReciprocalTailRepresentation
    {B : BKQRData}
    {H : HerglotzData}
    (C : BKQRHerglotzCoefficientExpansion B H) :
    BKQRHerglotzScaledReciprocalTailRepresentation B H where
  tailData := C.toScaledReciprocalTailData
  finiteRepresentation := C.finiteRepresentation

/-- The explicit coefficient expansion reconstructs the full Herglotz profile. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_COEFFICIENT_EXPANSION
    (B : BKQRData)
    (H : HerglotzData)
    (C : BKQRHerglotzCoefficientExpansion B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector :=
  BKQR_AT_TO_HERGLOTZ_AT_OF_SCALED_RECIPROCAL_TAIL
    B H C.toScaledReciprocalTailRepresentation sector h

/-- Exact sampled equivalence from an explicit coefficient expansion. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_COEFFICIENT_EXPANSION
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingRib.BKQRHerglotzSamplingIdentification B H)
    (C : BKQRHerglotzCoefficientExpansion B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQRHerglotzSamplingRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
    B H I
    (TailMajorantBKQRHerglotzRib.tailMajorantReconstruction
      B H
      C.toScaledReciprocalTailRepresentation.toTailMajorantRepresentation)
    sector

#print axioms MasterPackage.CoefficientExpansionBKQRHerglotzRib.BKQRHerglotzCoefficientExpansion.finiteRepresentation
#print axioms MasterPackage.CoefficientExpansionBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_COEFFICIENT_EXPANSION
#print axioms MasterPackage.CoefficientExpansionBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_COEFFICIENT_EXPANSION

end MasterPackage.CoefficientExpansionBKQRHerglotzRib
