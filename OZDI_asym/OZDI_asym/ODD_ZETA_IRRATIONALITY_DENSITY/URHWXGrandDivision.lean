import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandDisk
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Ring

/-!
# Uniform convergence after removing one moving linear factor

Estimate the quotient on the circle, where the moving denominator stays
away from zero. The difference is holomorphic on the entire disk because
the division is exact. The maximum principle extends the estimate across
the moving root.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

namespace Disk

variable {P Q : ℕ → Polynomial ℂ} {a : ℕ → ℂ} {f : ℂ → ℂ} {z : ℂ} {r : ℝ}

theorem divide (hr : 0 < r) (hd : DifferentiableOn ℂ f (closedBall z r))
    (hu : TendstoUniformlyOn (fun n w => (P n).eval w)
      (fun w => (w-z) * f w) atTop (closedBall z r))
    (ha : Tendsto a atTop (𝓝 z))
    (hdiv : ∀ᶠ n in atTop, (Polynomial.X - Polynomial.C (a n)) * Q n = P n) :
    TendstoUniformlyOn (fun n w => (Q n).eval w) f atTop (closedBall z r) := by
  refine uniform_of_sphere hr hd (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro ε hε
  obtain ⟨B, hb⟩ := (isCompact_sphere z r).exists_bound_of_continuousOn
    (hd.continuousOn.mono sphere_subset_closedBall)
  have hB : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ : 0 < ε*r/4 := by positivity
  filter_upwards [hdiv, Metric.tendstoUniformlyOn_iff.mp hu _ hδ,
    Metric.tendsto_nhds.mp ha (r/2) (half_pos hr),
    Metric.tendsto_nhds.mp ha _ (div_pos hδ hB)] with n hq he hnear hsmall
  intro w hw
  have hwz : ‖w-z‖ = r := mem_sphere_iff_norm.mp hw
  have hw₁ : r/2 ≤ ‖w-a n‖ := by
    have ht := dist_triangle w (a n) z
    rw [dist_eq_norm w z, hwz, dist_eq_norm w (a n)] at ht
    linarith
  have hw₂ : ‖(z-a n) * f w‖ < ε*r/4 := by
    rw [norm_mul, ← dist_eq_norm, dist_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((hb w hw).trans (le_max_right 1 B)) dist_nonneg) ((lt_div_iff₀ hB).mp hsmall)
  have hpoly := congrArg (Polynomial.eval w) hq
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpoly
  have hid : (w-a n) * (f w - (Q n).eval w) =
      ((w-z) * f w - (P n).eval w) + (z-a n) * f w := by
    rw [← hpoly]
    ring
  have herr := he w (sphere_subset_closedBall hw)
  rw [dist_eq_norm] at herr
  have ht := (norm_add_le ((w-z) * f w - (P n).eval w) ((z-a n) * f w)).trans_lt
    (add_lt_add herr hw₂)
  rw [← hid, norm_mul] at ht
  rw [dist_eq_norm]
  by_contra! hbad
  have hlow := mul_le_mul hw₁ hbad hε.le (norm_nonneg _)
  linarith

end Disk

end Secondgen.Admission.OddURH.GrandReadout

end
