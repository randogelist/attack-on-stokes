import MasterPackage.TailMajorantBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ReciprocalTailBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open FiniteBKQRHerglotzRib
open TruncatedBKQRHerglotzRib
open TailMajorantBKQRHerglotzRib

/-!
# Reciprocal-rate BKQR/Herglotz tails

The V17 tail-majorant interface still asks for an abstract proof that its scalar
error sequence tends to zero.  This module replaces that field by the concrete
rate

  1 / (N + 1).

A profile satisfying the two reciprocal error estimates automatically supplies
the complete scalar-majorant and uniform-truncation interfaces.
-/

/-- Finite profile approximations with the explicit reciprocal error rate. -/
structure HerglotzReciprocalTailData
    (H : HerglotzData) where
  profileApprox : ℕ → MasterSector → ℕ → ℂ → ℂ
  targetApprox : ℕ → MasterSector → ℂ → ℂ
  profile_dist_le :
    ∀ N sector r z,
      dist (H.profile sector r z)
        (profileApprox N sector r z) ≤
          1 / ((N : ℝ) + 1)
  target_dist_le :
    ∀ N sector z,
      dist (targetApprox N sector z)
        (H.targetProfile sector z) ≤
          1 / ((N : ℝ) + 1)

/-- The reciprocal rate is a valid V17 scalar tail majorant. -/
def HerglotzReciprocalTailData.toTailMajorantData
    {H : HerglotzData}
    (T : HerglotzReciprocalTailData H) :
    HerglotzTailMajorantData H where
  profileApprox := T.profileApprox
  targetApprox := T.targetApprox
  tailBound := fun N => 1 / ((N : ℝ) + 1)
  tail_small := by
    intro ε hε
    have hlim :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
          atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N, ?_⟩
    intro n hn
    have hdist := hN n hn
    have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by
      positivity
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hdist
  profile_dist_le := T.profile_dist_le
  target_dist_le := T.target_dist_le

/--
Finite BKQR coordinates together with reciprocal profile and target tails.
This carrier lives in `Type` because it contains actual approximation data.
-/
structure BKQRHerglotzReciprocalTailRepresentation
    (B : BKQRData)
    (H : HerglotzData) where
  tailData : HerglotzReciprocalTailData H
  finiteRepresentation :
    ∀ N,
      FiniteBKQRHerglotzRepresentation
        B (tailData.toTailMajorantData.toTruncationData.approximation N)

/-- Convert reciprocal estimates to the V17 scalar-majorant representation. -/
def BKQRHerglotzReciprocalTailRepresentation.toTailMajorantRepresentation
    {B : BKQRData}
    {H : HerglotzData}
    (T : BKQRHerglotzReciprocalTailRepresentation B H) :
    BKQRHerglotzTailMajorantRepresentation B H where
  tailData := T.tailData.toTailMajorantData
  finiteRepresentation := T.finiteRepresentation

/-- Reciprocal profile tails reconstruct the full Herglotz convergence law. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_RECIPROCAL_TAIL
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzReciprocalTailRepresentation B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector :=
  BKQR_AT_TO_HERGLOTZ_AT_OF_TAIL_MAJORANT
    B H T.toTailMajorantRepresentation sector h

/-- Exact sampled equivalence under reciprocal finite-coordinate tails. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECIPROCAL_TAIL
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingRib.BKQRHerglotzSamplingIdentification B H)
    (T : BKQRHerglotzReciprocalTailRepresentation B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQRHerglotzSamplingRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
    B H I
    (tailMajorantReconstruction B H T.toTailMajorantRepresentation)
    sector

#print axioms MasterPackage.ReciprocalTailBKQRHerglotzRib.HerglotzReciprocalTailData.toTailMajorantData
#print axioms MasterPackage.ReciprocalTailBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_RECIPROCAL_TAIL
#print axioms MasterPackage.ReciprocalTailBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECIPROCAL_TAIL

end MasterPackage.ReciprocalTailBKQRHerglotzRib
