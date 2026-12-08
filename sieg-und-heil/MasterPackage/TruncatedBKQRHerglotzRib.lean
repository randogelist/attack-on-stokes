import MasterPackage.FiniteBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.TruncatedBKQRHerglotzRib

open SectorIdentity
open FiveFormulations
open BKQRHerglotzSamplingRib
open FiniteBKQRHerglotzRib

/-!
# Truncation reconstruction of the BKQR/Herglotz rib

The finite-coordinate reconstruction theorem proves the last representation
edge for every fixed truncation.  This module isolates the remaining passage
from fixed truncations to the full profile.

The required analytic content is now explicit:

* full profiles are uniformly approximated, in the cutoff variable, by finite
  coordinate profiles;
* the corresponding finite target profiles converge to the full target;
* each fixed truncation is represented by finitely many BKQR coordinates.

Under exactly these hypotheses, BKQR convergence implies full Herglotz-profile
convergence.  No opaque `BKQRAt -> HerglotzAt` field remains.
-/

/--
A sequence of finite profile approximations to one Herglotz object.

`profile_uniform` is uniform in the cutoff `r`; this is the interchange input
needed to pass from fixed finite-coordinate convergence to the full profile.
-/
structure HerglotzTruncationData
    (H : HerglotzData) where
  profileApprox : ℕ → MasterSector → ℕ → ℂ → ℂ
  targetApprox : ℕ → MasterSector → ℂ → ℂ
  profile_uniform :
    ∀ sector z ε, 0 < ε →
      ∃ N, ∀ n, N ≤ n → ∀ r,
        dist (H.profile sector r z)
          (profileApprox n sector r z) < ε
  target_tendsto :
    ∀ sector z,
      Tendsto (fun n : ℕ => targetApprox n sector z)
        atTop (𝓝 (H.targetProfile sector z))

/-- The `N`th finite Herglotz profile carried by truncation data. -/
def HerglotzTruncationData.approximation
    {H : HerglotzData}
    (T : HerglotzTruncationData H)
    (N : ℕ) : HerglotzData where
  profile := T.profileApprox N
  targetProfile := T.targetApprox N

/--
Uniform approximation plus convergence of every fixed truncation implies
convergence of the full profile.
-/
theorem HerglotzTruncationData.tendsto_profile_of_truncations
    {H : HerglotzData}
    (T : HerglotzTruncationData H)
    (sector : MasterSector)
    (z : ℂ)
    (hApprox :
      ∀ N,
        Tendsto
          (fun r : ℕ => T.profileApprox N sector r z)
          atTop
          (𝓝 (T.targetApprox N sector z))) :
    Tendsto
      (fun r : ℕ => H.profile sector r z)
      atTop
      (𝓝 (H.targetProfile sector z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨Np, hNp⟩ := T.profile_uniform sector z (ε / 3) hε3
  obtain ⟨Nt, hNt⟩ :=
    (Metric.tendsto_atTop.mp (T.target_tendsto sector z))
      (ε / 3) hε3
  let N : ℕ := max Np Nt
  have hNpN : Np ≤ N := by
    dsimp [N]
    exact le_max_left _ _
  have hNtN : Nt ≤ N := by
    dsimp [N]
    exact le_max_right _ _
  obtain ⟨R, hR⟩ :=
    (Metric.tendsto_atTop.mp (hApprox N)) (ε / 3) hε3
  refine ⟨R, ?_⟩
  intro r hr
  have hProfile :
      dist (H.profile sector r z)
        (T.profileApprox N sector r z) < ε / 3 :=
    hNp N hNpN r
  have hMiddle :
      dist (T.profileApprox N sector r z)
        (T.targetApprox N sector z) < ε / 3 :=
    hR r hr
  have hTarget :
      dist (T.targetApprox N sector z)
        (H.targetProfile sector z) < ε / 3 :=
    hNt N hNtN
  have hFirstTriangle :
      dist (H.profile sector r z) (H.targetProfile sector z) ≤
        dist (H.profile sector r z)
            (T.profileApprox N sector r z) +
          dist (T.profileApprox N sector r z)
            (H.targetProfile sector z) :=
    dist_triangle
      (H.profile sector r z)
      (T.profileApprox N sector r z)
      (H.targetProfile sector z)
  have hSecondTriangle :
      dist (T.profileApprox N sector r z)
          (H.targetProfile sector z) ≤
        dist (T.profileApprox N sector r z)
            (T.targetApprox N sector z) +
          dist (T.targetApprox N sector z)
            (H.targetProfile sector z) :=
    dist_triangle
      (T.profileApprox N sector r z)
      (T.targetApprox N sector z)
      (H.targetProfile sector z)
  calc
    dist (H.profile sector r z) (H.targetProfile sector z)
        ≤ dist (H.profile sector r z)
            (T.profileApprox N sector r z) +
          dist (T.profileApprox N sector r z)
            (H.targetProfile sector z) :=
      hFirstTriangle
    _ ≤ dist (H.profile sector r z)
            (T.profileApprox N sector r z) +
          (dist (T.profileApprox N sector r z)
              (T.targetApprox N sector z) +
            dist (T.targetApprox N sector z)
              (H.targetProfile sector z)) :=
      add_le_add_right hSecondTriangle _
    _ < ε := by
      linarith

/--
A full BKQR/Herglotz reconstruction certificate by finite coordinate
truncations and uniform tail control.

This carrier lives in `Type` because it contains actual truncation data.
-/
structure BKQRHerglotzTruncationRepresentation
    (B : BKQRData)
    (H : HerglotzData) where
  truncation : HerglotzTruncationData H
  finiteRepresentation :
    ∀ N,
      FiniteBKQRHerglotzRepresentation
        B (truncation.approximation N)

/-- Fixed-truncation convergence plus uniform tails reconstructs the full profile. -/
theorem BKQR_AT_TO_HERGLOTZ_AT_OF_TRUNCATION_REPRESENTATION
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzTruncationRepresentation B H)
    (sector : MasterSector)
    (h : BKQRAt B sector) :
    HerglotzAt H sector := by
  intro z
  apply T.truncation.tendsto_profile_of_truncations sector z
  intro N
  exact
    BKQR_AT_TO_HERGLOTZ_AT_OF_FINITE_REPRESENTATION
      B
      (T.truncation.approximation N)
      (T.finiteRepresentation N)
      sector h z

/-- Full-formulation truncation reconstruction theorem. -/
theorem BKQR_FORMULATION_TO_HERGLOTZ_FORMULATION_OF_TRUNCATION_REPRESENTATION
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzTruncationRepresentation B H)
    (h : BKQRFormulation B) :
    HerglotzFormulation H := by
  intro sector
  exact
    BKQR_AT_TO_HERGLOTZ_AT_OF_TRUNCATION_REPRESENTATION
      B H T sector (h sector)

/-- Package truncation reconstruction in the V13/V15 one-way interface. -/
def truncationRepresentationReconstruction
    (B : BKQRData)
    (H : HerglotzData)
    (T : BKQRHerglotzTruncationRepresentation B H) :
    BKQRToHerglotzReconstruction B H where
  reconstruct :=
    BKQR_AT_TO_HERGLOTZ_AT_OF_TRUNCATION_REPRESENTATION B H T

/-- Exact BKQR/Herglotz equivalence from sampling and controlled truncations. -/
theorem BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_TRUNCATION_REPRESENTATION
    (B : BKQRData)
    (H : HerglotzData)
    (I : BKQRHerglotzSamplingIdentification B H)
    (T : BKQRHerglotzTruncationRepresentation B H)
    (sector : MasterSector) :
    BKQRAt B sector ↔ HerglotzAt H sector :=
  BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
    B H I (truncationRepresentationReconstruction B H T) sector

#print axioms MasterPackage.TruncatedBKQRHerglotzRib.HerglotzTruncationData.tendsto_profile_of_truncations
#print axioms MasterPackage.TruncatedBKQRHerglotzRib.BKQR_AT_TO_HERGLOTZ_AT_OF_TRUNCATION_REPRESENTATION
#print axioms MasterPackage.TruncatedBKQRHerglotzRib.BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_TRUNCATION_REPRESENTATION

end MasterPackage.TruncatedBKQRHerglotzRib
