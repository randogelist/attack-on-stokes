import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform scale comparison for the frozen numerical windows

The comparison holds as soon as log N is at least 400. The estimate
log (x/20) ≤ x/20 - 1 absorbs log x into x/10 above that threshold.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

open Filter

private theorem scale_log_four : 1 ≤ Real.log 4 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] <;>
      norm_num
  linarith only [h, h4]

private theorem scale_log_bounds {x : ℝ} (hx : 400 ≤ x) :
    1 ≤ Real.log x ∧ 10 * Real.log x ≤ x := by
  have hx0 : 0 < x := by linarith only [hx]
  refine ⟨scale_log_four.trans (Real.log_le_log (by norm_num) (by linarith only [hx])), ?_⟩
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 20)
  rw [Real.log_div hx0.ne' (by norm_num : (20 : ℝ) ≠ 0)] at h
  linarith only [h, hx, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)]

private theorem scale_log_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log (1 + Real.sqrt x) ≤ 1 + Real.log x / 2 := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hs0 : 0 < Real.sqrt x := zero_lt_one.trans_le hs
  have h := Real.log_le_log (by positivity : 0 < 1 + Real.sqrt x)
    (by linarith only [hs] : 1 + Real.sqrt x ≤ 2 * Real.sqrt x)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hs0.ne',
    Real.log_sqrt (zero_le_one.trans hx)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem late_log : ∀ᶠ N : ℕ in atTop, 400 ≤ Real.log (N : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact hlog.eventually (eventually_ge_atTop (400 : ℝ))

theorem eventual_length_ratio :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N / (10 * Real.log (Real.log N)) := by
  filter_upwards [late_log] with N hN
  obtain ⟨hl, hu⟩ := scale_log_bounds hN
  have hden : 0 < 10 * Real.log (Real.log N) :=
    mul_pos (by norm_num : (0 : ℝ) < 10) (zero_lt_one.trans_le hl)
  exact (one_le_div₀ hden).mpr hu

theorem eventual_scale :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ L r : ℕ, 1 ≤ L →
      (L : ℝ) ≤ Real.log N / (10 * Real.log (Real.log N)) →
      (N : ℝ) / Real.log N ≤ (r : ℝ) →
      Real.exp ((3 / 2 : ℝ) * Real.log (4 / 3) * L) * (1 + Real.sqrt N) <
        (r : ℝ) * Real.log 4 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), late_log] with N hN hlarge
  intro L r _ hL hr
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hx : 0 < Real.log N := by linarith only [hlarge]
  obtain ⟨hy, hy'⟩ := scale_log_bounds hlarge
  have hy0 : 0 < Real.log (Real.log N) := zero_lt_one.trans_le hy
  have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hL10 : 10 * (L : ℝ) ≤ Real.log N := by
    have h := (le_div_iff₀ (by positivity : 0 < 10 * Real.log (Real.log N))).mp hL
    linarith only [h, mul_le_mul_of_nonneg_left hy hL0]
  have hc : (3 / 2 : ℝ) * Real.log (4 / 3) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hr' : (r : ℝ) ≤ (r : ℝ) * Real.log 4 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) scale_log_four
  refine lt_of_lt_of_le ?_ (hr.trans hr')
  have hsqrt : 0 < 1 + Real.sqrt N := by positivity
  have hprod : 0 < Real.exp ((3 / 2 : ℝ) * Real.log (4 / 3) * L) * (1 + Real.sqrt N) :=
    mul_pos (Real.exp_pos _) hsqrt
  apply (Real.log_lt_log_iff hprod (div_pos hN0 hx)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' hsqrt.ne', Real.log_exp,
    Real.log_div hN0.ne' hx.ne']
  linarith only [hlarge, hy', hL10, mul_le_mul_of_nonneg_right hc hL0,
    scale_log_sqrt hN1]

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
