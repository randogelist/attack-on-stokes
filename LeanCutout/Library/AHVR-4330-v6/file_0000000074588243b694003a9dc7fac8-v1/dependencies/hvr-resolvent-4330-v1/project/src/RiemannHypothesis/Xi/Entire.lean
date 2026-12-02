/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The entire Riemann xi function and its factorization at regular points. -/

namespace OverflowResidueRH

open Complex

/-- **Mathlib-grounded entire ξ.** `entireRiemannXi s :=
½·s·(s−1)·completedRiemannZeta₀ s + ½`. Entire *by construction* (Mathlib's
pole-subtracted `completedRiemannZeta₀` is entire), and equal to the classical
`½·s·(s−1)·Λ(s)` after substituting
`Λ(s) = completedRiemannZeta₀ s − 1/s − 1/(1−s)`. -/
noncomputable def entireRiemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)

/-- ⭐ **PROVED — `entireRiemannXi` is differentiable everywhere.**
Polynomial · (entire `completedRiemannZeta₀`) + const. -/
theorem entireRiemannXi_differentiable :
    Differentiable ℂ entireRiemannXi := by
  unfold entireRiemannXi
  have h_poly : Differentiable ℂ
      (fun s : ℂ => (1 / 2 : ℂ) * s * (s - 1)) := by
    exact ((differentiable_const _).mul differentiable_id).mul
      (differentiable_id.sub (differentiable_const _))
  have h_zeta₀ : Differentiable ℂ completedRiemannZeta₀ :=
    differentiable_completedZeta₀
  exact (h_poly.mul h_zeta₀).add (differentiable_const _)

/-- ⭐ **PROVED — algebra for the ξ correction term**, valid for
`s ≠ 0` and `s ≠ 1`. The identity fails at s = 0 and s = 1 in Lean's
totalized arithmetic (`1/0 = 0`), because the `+ 1/2` correction
kicks in exactly when the `s·(s-1)` factor vanishes. -/
theorem xi_completedZeta_correction_algebra
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (1 / 2 : ℂ) * s * (s - 1)
        * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s))
      = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1 / 2 := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- At a regular point, the entire xi definition agrees directly with the
completed-zeta formula. -/
theorem entireRiemannXi_eq_completedRiemannZeta
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    entireRiemannXi s =
      (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  unfold entireRiemannXi
  rw [completedRiemannZeta_eq]
  exact (xi_completedZeta_correction_algebra hs0 hs1).symm

/-- Away from the totalized point at zero, completed zeta is the Deligne
Gamma factor times Riemann zeta whenever that Gamma factor is nonzero. -/
theorem completedRiemannZeta_eq_GammaReal_mul_riemannZeta
    {s : ℂ} (hs0 : s ≠ 0) (hG : Gammaℝ s ≠ 0) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hz := riemannZeta_def_of_ne_zero (s := s) hs0
  rw [hz]
  field_simp [hG]

/-- At regular points, vanishing of the entire xi function is equivalent to
vanishing of Riemann zeta. -/
theorem entireRiemannXi_eq_zero_iff_riemannZeta_eq_zero
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hG : Gammaℝ s ≠ 0) :
    entireRiemannXi s = 0 ↔ riemannZeta s = 0 := by
  rw [entireRiemannXi_eq_completedRiemannZeta hs0 hs1,
      completedRiemannZeta_eq_GammaReal_mul_riemannZeta hs0 hG]
  simp [hs0, sub_ne_zero.mpr hs1, hG]

end OverflowResidueRH
