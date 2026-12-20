import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Mesh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# WX-05. A sampled Poisson kernel is an approximate identity

The change of scale is made on the finite sum itself. The resulting
step functions are dominated on the whole real line by a fixed multiple
of the Cauchy density, even when the ordinate is not a mesh point.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter MeasureTheory LanglandsAssembly
open scoped Topology

namespace PoleGrid

def weight (X : ℕ) (φ : TestFunction) (y : ℝ) (k : ℤ) : ℝ :=
  φ (node X k) * (1 + (scaled X y k)^2)⁻¹

theorem scaling_identity (h a b t : ℝ) (ha : 0 < a) :
    h / a * (b * (1 + (t/a)^2)⁻¹) =
      Real.pi * (h / (2 * Real.pi)) * (b * (2 * (a / (a^2 + t^2)))) := by
  have he : 1 + (t/a)^2 = (a^2 + t^2) / a^2 := by
    rw [add_div, div_self (pow_ne_zero _ ha.ne'), div_pow]
  rw [he, inv_div]
  have hp := Real.pi_ne_zero
  have hd : a^2 + t^2 ≠ 0 := by positivity
  field_simp <;> ring

theorem integral_weight (X : ℕ) (φ : TestFunction) (y : ℝ) :
    (∫ u : ℝ, steps X y (weight X φ y) u) = Real.pi * kernelSum X φ y := by
  rw [integral_steps, kernelSum, ← mul_assoc Real.pi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact scaling_identity (mesh X) (eta X) (φ (node X k)) (node X k - y) (eta_pos X)

/-- From 0 ≤ u - v ≤ 4 one has 1 + u² ≤ 33 (1 + v²). -/
theorem cauchy_bound {u v : ℝ} (hl : v ≤ u) (hr : u ≤ v + 4) :
    (1 + v^2)⁻¹ ≤ 33 * (1 + u^2)⁻¹ := by
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hl) (show u - v ≤ 4 by linarith) 2
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hsq, sq_nonneg (u - 2*v), sq_nonneg v]

theorem steps_bound (φ : TestFunction) {B : ℝ} (hb : ∀ t, ‖φ t‖ ≤ B)
    (X : ℕ) (y u : ℝ) :
    ‖steps X y (weight X φ y) u‖ ≤ (B * 33) * (1 + u^2)⁻¹ := by
  have hb0 := (norm_nonneg (φ y)).trans (hb y)
  rw [steps_eq]
  by_cases hi : index X y u ∈ indices X
  · have hs := bracket X y u
    have hr := hs.2.le.trans (add_le_add_right (ratio_le X) _)
    have h := cauchy_bound hs.1 hr
    rw [if_pos hi, weight, norm_mul,
      Real.norm_of_nonneg (show 0 ≤ (1 + (scaled X y (index X y u))^2)⁻¹ by positivity),
      mul_assoc B]
    exact mul_le_mul (hb _) h (by positivity) hb0
  · rw [if_neg hi, norm_zero]
    positivity

theorem steps_tendsto (φ : TestFunction) (y u : ℝ) :
    Tendsto (fun X => steps X y (weight X φ y) u) atTop
      (𝓝 (φ y * (1 + u^2)⁻¹)) := by
  have ht := (φ.continuous.tendsto y).comp (node_tendsto y u)
  have hc := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((scaled_tendsto y u).pow 2)).inv₀ (by positivity)
  refine (ht.mul hc).congr' ?_
  filter_upwards [eventually_inside y u] with X hi
  exact ((steps_eq X y (weight X φ y) u).trans (if_pos hi)).symm

end PoleGrid

open PoleGrid

/-- No Lipschitz hypothesis, alignment of y or family data is required. -/
theorem kernelSum_tendsto (φ : TestFunction) (y : ℝ) :
    Tendsto (fun X => kernelSum X φ y) atTop (𝓝 (φ y)) := by
  obtain ⟨B, hb⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume) (F := fun X => steps X y (weight X φ y))
    (f := fun u : ℝ => φ y * (1 + u^2)⁻¹)
    (fun u : ℝ => (B * 33) * (1 + u^2)⁻¹)
    (fun X => (steps_integrable X y (weight X φ y)).aestronglyMeasurable)
    (integrable_inv_one_add_sq.const_mul (B * 33))
    (fun X => ae_of_all _ (steps_bound φ hb X y))
    (ae_of_all _ (steps_tendsto φ y))
  simpa only [integral_weight, integral_const_mul, integral_univ_inv_one_add_sq,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    using h.div_const Real.pi

theorem kernel_limit : KernelLimit :=
  fun j N y => kernelSum_tendsto (oddTest j N) y

end Secondgen.Admission.OddURH.WX05

end
