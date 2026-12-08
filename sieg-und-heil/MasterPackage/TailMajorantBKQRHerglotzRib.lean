import MasterPackage.TruncatedBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.TailMajorantBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open FiniteBKQRHerglotzRib
open TruncatedBKQRHerglotzRib

/-!
# Scalar tail-majorant reduction for BKQR/Herglotz reconstruction

Uniform profile approximation and target convergence can both be discharged by
one scalar truncation-error bound tending to zero.  This module packages that
frequently usable sufficient condition and derives the V16 truncation object.
-/

/-- One scalar error sequence controlling both finite profiles and targets. -/
structure HerglotzTailMajorantData
    (H : HerglotzData) where
  profileApprox : ℕ → MasterSector → ℕ → ℂ → ℂ
  targetApprox : ℕ → MasterSector → ℂ → ℂ
  tailBound : ℕ → ℝ
  tail_small :
    ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ n, N ≤ n → tailBound n < ε
  profile_dist_le :
    ∀ N sector r z,
      dist (H.profile sector r z)
        (profileApprox N sector r z) ≤ tailBound N
  target_dist_le :
    ∀ N sector z,
      dist (targetApprox N sector z)
        (H.targetProfile sector z) ≤ tailBound N

/-- A vanishing scalar majorant supplies the complete V16 truncation data. -/
def HerglotzTailMajorantData.toTruncationData
    {H : HerglotzData}
    (T : HerglotzTailMajorantData H) :
    HerglotzTruncationData H where
  profileApprox := T.profileApprox
  targetApprox := T.targetApprox
  profile_uniform := by
    intro sector z ε hε
    obtain ⟨N, hN⟩ := T.tail_small ε hε
    refine ⟨N, ?_⟩
    intro n hn r
    exact lt_of_le_of_lt
      (T.profile_dist_le n sector r z)
      (hN n hn)
  target_tendsto := by
    intro sector z
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := T.tail_small ε hε
    refine ⟨N, ?_⟩
    intro n hn
    exact lt_of_le_of_lt
      (T.target_dist_le n sector z)
      (hN n hn)

/--
Finite BKQR coordinates together with one scalar tail majorant.

This carrier lives in `Type` because it contains actual approximation data.
-/
structure BKQRHerglotzTailMajorantRepresentation
    (B : BKQRData)
    (H : HerglotzData) where
  tailData : HerglotzTailMajorantData H
  finiteRepresentation :
    ∀ N,
      FiniteBKQRHerglotzRepresentation
        B (tailData.toTruncationData.approximation N)

/-- Convert scalar-majorant data to the general uniform-truncation interface. -/
def BKQRHerglotzTailMajorantRepresentation.toTruncationRepresentation
    {B : BKQRData}
    {H : HerglotzData}
    (T : BKQRHerglotzTailMajorantRepresentation B H) :
    BKQRHerglotzTruncationRepresentation B H where
  truncation := T.tailData.toTruncationData
  finiteRepresentation := T.finiteRepresentation

/-- Scalar tail control reconstructs the full Herglotz profile. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_TAIL_MAJORANT
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzTailMajorantRepresentation B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector :=
  BKQR_AT_TO_HERGLOTZ_AT_OF_TRUNCATION_REPRESENTATION
    B H T.toTruncationRepresentation sector h

/-- Package scalar-majorant reconstruction in the one-way interface. -/
def tailMajorantReconstruction
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzTailMajorantRepresentation B H) :
    BKQRHerglotzSamplingRib.BKQRToHerglotzReconstruction B H where
  reconstruct := BKQR_AT_TO_HERGLOTZ_AT_OF_TAIL_MAJORANT B H T

#print axioms MasterPackage.TailMajorantBKQRHerglotzRib.HerglotzTailMajorantData.toTruncationData
#print axioms MasterPackage.TailMajorantBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_TAIL_MAJORANT

end MasterPackage.TailMajorantBKQRHerglotzRib
