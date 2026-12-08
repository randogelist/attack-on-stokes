import MasterPackage.TailMajorantBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ScaledReciprocalTailBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open FiniteBKQRHerglotzRib
open TruncatedBKQRHerglotzRib
open TailMajorantBKQRHerglotzRib

/-!
# Scaled reciprocal BKQR/Herglotz tails

The unit reciprocal rate `1 / (N + 1)` is unnecessarily rigid.  This module
uses the quantitatively stable rate

  C / (N + 1),

with one visible nonnegative constant `C`.  The rate tends to zero by the
standard reciprocal limit, so no abstract tail-convergence field is required.
-/

/-- Finite profile approximations controlled by one scaled reciprocal rate. -/
structure HerglotzScaledReciprocalTailData
    (H : HerglotzData) where
  profileApprox : ℕ → MasterSector → ℕ → ℂ → ℂ
  targetApprox : ℕ → MasterSector → ℂ → ℂ
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  profile_dist_le :
    ∀ N sector r z,
      dist (H.profile sector r z)
        (profileApprox N sector r z) ≤
          constant / ((N : ℝ) + 1)
  target_dist_le :
    ∀ N sector z,
      dist (targetApprox N sector z)
        (H.targetProfile sector z) ≤
          constant / ((N : ℝ) + 1)

/-- A scaled reciprocal rate supplies the complete scalar-majorant data. -/
def HerglotzScaledReciprocalTailData.toTailMajorantData
    {H : HerglotzData}
    (T : HerglotzScaledReciprocalTailData H) :
    HerglotzTailMajorantData H where
  profileApprox := T.profileApprox
  targetApprox := T.targetApprox
  tailBound := fun N => T.constant / ((N : ℝ) + 1)
  tail_small := by
    intro ε hε
    have hbase :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
          atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim :
        Tendsto (fun n : ℕ => T.constant / ((n : ℝ) + 1))
          atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds.mul hbase)
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have hdist := hN n hn
    have hnonneg :
        0 ≤ T.constant / ((n : ℝ) + 1) := by
      exact div_nonneg T.constant_nonneg (by positivity)
    rw [Real.dist_eq] at hdist
    rw [sub_zero] at hdist
    rw [abs_of_nonneg hnonneg] at hdist
    exact hdist
  profile_dist_le := T.profile_dist_le
  target_dist_le := T.target_dist_le

/--
Finite BKQR coordinates together with one scaled reciprocal tail bound.
This carrier lives in `Type` because it contains actual approximation data.
-/
structure BKQRHerglotzScaledReciprocalTailRepresentation
    (B : BKQRData)
    (H : HerglotzData) where
  tailData : HerglotzScaledReciprocalTailData H
  finiteRepresentation :
    ∀ N,
      FiniteBKQRHerglotzRepresentation
        B (tailData.toTailMajorantData.toTruncationData.approximation N)

/-- Convert the scaled reciprocal interface to the V17 tail-majorant interface. -/
def BKQRHerglotzScaledReciprocalTailRepresentation.toTailMajorantRepresentation
    {B : BKQRData}
    {H : HerglotzData}
    (T : BKQRHerglotzScaledReciprocalTailRepresentation B H) :
    BKQRHerglotzTailMajorantRepresentation B H where
  tailData := T.tailData.toTailMajorantData
  finiteRepresentation := T.finiteRepresentation

/-- Scaled reciprocal profile tails reconstruct full Herglotz convergence. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_SCALED_RECIPROCAL_TAIL
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzScaledReciprocalTailRepresentation B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector :=
  BKQR_AT_TO_HERGLOTZ_AT_OF_TAIL_MAJORANT
    B H T.toTailMajorantRepresentation sector h

/-- Exact sampled equivalence under scaled reciprocal finite-coordinate tails. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_SCALED_RECIPROCAL_TAIL
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingRib.BKQRHerglotzSamplingIdentification B H)
    (T : BKQRHerglotzScaledReciprocalTailRepresentation B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQRHerglotzSamplingRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
    B H I
    (tailMajorantReconstruction B H T.toTailMajorantRepresentation)
    sector

#print axioms MasterPackage.ScaledReciprocalTailBKQRHerglotzRib.HerglotzScaledReciprocalTailData.toTailMajorantData
#print axioms MasterPackage.ScaledReciprocalTailBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_SCALED_RECIPROCAL_TAIL
#print axioms MasterPackage.ScaledReciprocalTailBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_SCALED_RECIPROCAL_TAIL

end MasterPackage.ScaledReciprocalTailBKQRHerglotzRib
