import MasterPackage.FiveFormulations

set_option autoImplicit false
noncomputable section

namespace MasterPackage.GenuineHerglotz

open SectorIdentity
open FiveFormulations

/-!
# Genuine Herglotz profile data

The historical `HerglotzData` carrier stores complex profiles and their target
profiles, but does not itself assert analyticity or the Herglotz half-plane
positivity condition.  This module adds those semantic fields without breaking
the earlier convergence interfaces.

A Herglotz function here is analytic on the open upper half-plane and has
nonnegative imaginary part there.
-/

/-- The open upper half-plane used by the genuine Herglotz predicate. -/
def upperHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.im}

/-- Analytic Herglotz profiles at every sector and cutoff, together with an
analytic Herglotz target profile. -/
structure GenuineHerglotzData where
  profile : MasterSector → ℕ → ℂ → ℂ
  targetProfile : MasterSector → ℂ → ℂ
  profile_analytic :
    ∀ sector r,
      AnalyticOnNhd ℂ (profile sector r) upperHalfPlane
  profile_im_nonneg :
    ∀ sector r z,
      z ∈ upperHalfPlane →
        0 ≤ (profile sector r z).im
  target_analytic :
    ∀ sector,
      AnalyticOnNhd ℂ (targetProfile sector) upperHalfPlane
  target_im_nonneg :
    ∀ sector z,
      z ∈ upperHalfPlane →
        0 ≤ (targetProfile sector z).im

/-- Forget only the analytic certificates and reuse the existing convergence
carrier. -/
def GenuineHerglotzData.toHerglotzData
    (D : GenuineHerglotzData) : HerglotzData where
  profile := D.profile
  targetProfile := D.targetProfile

/-- Pointwise convergence of genuine Herglotz profiles. -/
def GenuineHerglotzAt
    (D : GenuineHerglotzData)
    (sector : MasterSector) : Prop :=
  HerglotzAt D.toHerglotzData sector

/-- Full convergence of genuine Herglotz profiles. -/
def GenuineHerglotzFormulation
    (D : GenuineHerglotzData) : Prop :=
  HerglotzFormulation D.toHerglotzData

/-- The forgetful convergence law is definitionally exact. -/
theorem genuineHerglotzAt_iff
    (D : GenuineHerglotzData)
    (sector : MasterSector) :
    GenuineHerglotzAt D sector ↔
      HerglotzAt D.toHerglotzData sector := by
  rfl

/-- The target profile supplied by genuine data is analytic on the upper
half-plane. -/
theorem target_is_analytic
    (D : GenuineHerglotzData)
    (sector : MasterSector) :
    AnalyticOnNhd ℂ (D.targetProfile sector) upperHalfPlane :=
  D.target_analytic sector

/-- The target profile supplied by genuine data has nonnegative imaginary part
on the upper half-plane. -/
theorem target_im_nonnegative
    (D : GenuineHerglotzData)
    (sector : MasterSector)
    (z : ℂ)
    (hz : z ∈ upperHalfPlane) :
    0 ≤ (D.targetProfile sector z).im :=
  D.target_im_nonneg sector z hz

#print axioms MasterPackage.GenuineHerglotz.genuineHerglotzAt_iff
#print axioms MasterPackage.GenuineHerglotz.target_is_analytic
#print axioms MasterPackage.GenuineHerglotz.target_im_nonnegative

end MasterPackage.GenuineHerglotz
