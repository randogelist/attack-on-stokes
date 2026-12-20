import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The squared fractional part of the reciprocal on the unit interval. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter MeasureTheory Set
open scoped Topology

def fractInv (t : ℝ) : ℝ := Int.fract t⁻¹

theorem fractInv_measurable : Measurable fractInv :=
  (measurable_inv : Measurable (fun t : ℝ => t⁻¹)).fract

theorem fractInv_interval_all (a b : ℝ) :
    IntervalIntegrable (fun t => (fractInv t)^2) volume a b := by
  have hc : IntervalIntegrable (fun _ => (1 : ℝ)) volume a b := intervalIntegrable_const
  refine hc.mono_fun' (fractInv_measurable.pow_const (2 : ℕ)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (Int.fract_nonneg t⁻¹) (Int.fract_lt_one t⁻¹).le

theorem fractInv_interval :
    IntervalIntegrable (fun t => (fractInv t)^2) volume 0 1 :=
  fractInv_interval_all 0 1

/-- Inversion reverses the endpoints. Keeping the signed integral gives a
primitive based at 1 whose endpoint tends to 0. -/
theorem fractInv_finite (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (1 : ℝ)..(n : ℝ)⁻¹, (fractInv t)^2) =
      -(∫ x in (1 : ℝ)..(n : ℝ), (Int.fract x)^2 / x^2) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : ∀ x ∈ uIcc (1 : ℝ) (n : ℝ), x ≠ 0 := by
    rw [uIcc_of_le hn']
    exact fun _ hx => (zero_lt_one.trans_le hx.1).ne'
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 1) (b := (n : ℝ)) (f := fun x => x⁻¹) (f' := fun x => -(x^2)⁻¹)
    (g := fun t => (fractInv t)^2)
    (continuousOn_id.inv₀ hne)
    (fun x hx => hasDerivAt_inv (hne x ⟨hx.1.le, hx.2.le⟩))
    (fun x _ => neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x)))
  simpa only [Function.comp_apply, fractInv, inv_one, inv_inv, mul_neg,
    div_eq_mul_inv, intervalIntegral.integral_neg] using hs.symm

theorem fractInv_energy :
    1 + (∫ t in (0 : ℝ)..1, (fractInv t)^2) = exactMass := by
  have hc : Continuous (fun b : ℝ => 1 - ∫ t in (1 : ℝ)..b, (fractInv t)^2) :=
    continuous_const.sub (intervalIntegral.continuous_primitive fractInv_interval_all 1)
  have ht : Tendsto (fun n : ℕ => 1 - ∫ t in (1 : ℝ)..(n : ℝ)⁻¹, (fractInv t)^2)
      atTop (𝓝 (1 - ∫ t in (1 : ℝ)..0, (fractInv t)^2)) :=
    (hc.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [intervalIntegral.integral_symm (0 : ℝ) 1, sub_neg_eq_add] at ht
  apply tendsto_nhds_unique ht
  unfold exactMass
  apply scalar_constant_limit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [fractInv_finite n hn, sub_neg_eq_add, scalar_integral n hn]

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
