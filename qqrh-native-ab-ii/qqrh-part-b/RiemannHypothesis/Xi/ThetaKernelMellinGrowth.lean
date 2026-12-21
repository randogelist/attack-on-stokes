/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.RiemannZeta
import RiemannHypothesis.ComplexAnalysis.MellinGrowth

/-! Extract for the low-height estimate. Only kernel identities and convergence are needed. -/

namespace OverflowResidueRH

open MeasureTheory Set Filter Topology Asymptotics
open Real Complex

/-- The modified, self-dual Hurwitz theta kernel used in the Mellin
representation.  It is deliberately zero at `x = 1`; this is the convention
used by `WeakFEPair.f_modif` to preserve exact inversion symmetry. -/
noncomputable def hurwitzThetaMellinKernel : ℝ → ℂ :=
  (HurwitzZeta.hurwitzEvenFEPair 0).f_modif

@[simp]
theorem hurwitzThetaMellinKernel_one :
    hurwitzThetaMellinKernel 1 = 0 := by
  simp [hurwitzThetaMellinKernel, WeakFEPair.f_modif]

/-- Above `1`, the modified kernel is exactly the constant-subtracted even
Hurwitz kernel. -/
theorem hurwitzThetaMellinKernel_eq_evenKernel_sub_one
    {x : ℝ} (hx : 1 < x) :
    hurwitzThetaMellinKernel x =
      ((HurwitzZeta.evenKernel 0 x - 1 : ℝ) : ℂ) := by
  simp [hurwitzThetaMellinKernel, WeakFEPair.f_modif,
    HurwitzZeta.hurwitzEvenFEPair, hx, hx.le]

private theorem hurwitzEvenFEPair_zero_g_modif_eq_f_modif (x : ℝ) :
    (HurwitzZeta.hurwitzEvenFEPair 0).g_modif x =
      (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x := by
  change (HurwitzZeta.hurwitzEvenFEPair 0).symm.f_modif x = _
  rw [HurwitzZeta.hurwitzEvenFEPair_zero_symm]

/-- Exact self-dual inversion of the modified kernel, with weight `1 / 2`. -/
theorem hurwitzThetaMellinKernel_inversion (x : ℝ) (hx : 0 < x) :
    hurwitzThetaMellinKernel (1 / x) =
      ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) • hurwitzThetaMellinKernel x := by
  have h := (HurwitzZeta.hurwitzEvenFEPair 0).hf_modif_FE x hx
  rw [hurwitzEvenFEPair_zero_g_modif_eq_f_modif] at h
  simpa [hurwitzThetaMellinKernel, HurwitzZeta.hurwitzEvenFEPair] using h

/-! ## The concrete completed zeta function -/

/-- Mathlib's pole-subtracted completed zeta function is exactly one half of
the Mellin transform of the concrete modified theta kernel at `s / 2`. -/
theorem completedRiemannZeta₀_eq_thetaMellin (s : ℂ) :
    completedRiemannZeta₀ s =
      mellin hurwitzThetaMellinKernel (s / 2) / 2 := by
  rfl

/-- The modified theta-kernel Mellin transform converges at every complex
parameter, as supplied by Mathlib's strong functional-equation pair. -/
theorem hurwitzThetaMellinKernel_convergent (s : ℂ) :
    MellinConvergent hurwitzThetaMellinKernel s := by
  exact (HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin s |>.1

end OverflowResidueRH
