import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Samples
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The compact prime side is a uniformly convergent series of continuous
functions. A single term is supported on y ≤ 1/n², so the sample at
three is the majorant needed at the compact endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open MeasureTheory Set Infrastructure

variable (K : Type) [Field K] [NumberField K]

def arithmeticSide (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, (1 - (n : ℝ)/x) * pairedLambda K n

def compactRow (f : ℝ → ℝ) (y : ℝ) : ℝ := y * Real.sqrt y / 2 * f ((Real.sqrt y)⁻¹)

def compactMoment (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ y in Icc (0:ℝ) 1, compactRow f y * y^j

def tent (n : ℕ) (y : ℝ) : ℝ :=
  y * Real.sqrt y / 2 * max (1 - (n : ℝ) * Real.sqrt y) 0 * pairedLambda K n

theorem tent_cont (n : ℕ) : Continuous (tent K n) := by
  unfold tent
  fun_prop

theorem paired_zero : pairedLambda K 0 = 0 := by
  simp [pairedLambda, fieldLambda, LSeries.logMul]

theorem paired_nonneg (n : ℕ) : 0 ≤ pairedLambda K n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [paired_zero]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ h1)))
    (fieldLambda_nonneg K n)

theorem tent_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ tent K n y := by
  unfold tent
  exact mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) (paired_nonneg K n)

theorem tent_sum {y : ℝ} (hy : 0 ≤ y) :
    compactRow (arithmeticSide K) y = ∑' n, tent K n y := by
  rcases hy.eq_or_lt with rfl | hp
  · simp [compactRow, tent]
  have hs := Real.sqrt_pos.mpr hp
  unfold compactRow arithmeticSide
  rw [tsum_eq_sum (s := Finset.range ⌈(Real.sqrt y)⁻¹⌉₊), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hl := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
    have ht : (n : ℝ) * Real.sqrt y < 1 := by
      rw [← lt_div_iff₀ hs, one_div]
      exact hl
    unfold tent
    rw [max_eq_left (sub_nonneg.mpr ht.le), div_inv_eq_mul]
    ring
  · intro n hn
    have hl := Nat.ceil_le.mp (le_of_not_gt (mt Finset.mem_range.mpr hn))
    have ht : 1 ≤ (n : ℝ) * Real.sqrt y := by
      rw [← one_div, div_le_iff₀ hs] at hl
      exact hl
    simp [tent, max_eq_right (sub_nonpos.mpr ht)]

theorem tent_majorant (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖tent K n y‖ ≤ pairedLambda K n / (n : ℝ)^3 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg K n hy)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tent, paired_zero]
  have hp : (0 : ℝ) < n := by positivity
  by_cases h : 1 ≤ (n : ℝ) * Real.sqrt y
  · unfold tent
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero, zero_mul]
    exact div_nonneg (paired_nonneg K n) (pow_nonneg hp.le 3)
  have hs : Real.sqrt y ≤ (n : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hp, mul_comm]
    exact (lt_of_not_ge h).le
  have he : y * Real.sqrt y = (Real.sqrt y)^3 := by
    rw [pow_succ, Real.sq_sqrt hy]
  have hu : max (1 - (n : ℝ) * Real.sqrt y) 0 ≤ 1 :=
    max_le (sub_le_self _ (by positivity)) zero_le_one
  unfold tent
  rw [div_eq_mul_inv (pairedLambda K n), mul_comm (pairedLambda K n), ← inv_pow]
  apply mul_le_mul_of_nonneg_right _ (paired_nonneg K n)
  refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
  rw [he]
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg y) hs 3)

private theorem cutoff_integral (a : ℝ) (ha : 1 ≤ a) (q : ℕ) :
    (∫ t in (0:ℝ)..1, t^q * max (1 - a*t) 0) =
      1 / a^(q+1) / (((q:ℝ)+1) * ((q:ℝ)+1+1)) := by
  have hp := zero_lt_one.trans_le ha
  have hl := inv_nonneg.mpr hp.le
  have hr := inv_le_one_of_one_le₀ ha
  have hc : Continuous (fun t : ℝ => t^q * max (1 - a*t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a⁻¹) (hc.intervalIntegrable a⁻¹ 1)]
  have he : (∫ t in a⁻¹..(1:ℝ), t^q * max (1 - a*t) 0) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    have hu : 1 ≤ a*t := by rw [mul_comm, ← div_le_iff₀ hp, one_div]; exact ht.1
    change t^q * max (1 - a*t) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hu), mul_zero]
  rw [he, add_zero]
  calc
    _ = ∫ t in (0:ℝ)..a⁻¹, t^q - a * t^(q+1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hl] at ht
      have hu : a*t ≤ 1 := by rw [mul_comm, ← le_div_iff₀ hp, one_div]; exact ht.2
      change t^q * max (1 - a*t) 0 = t^q - a * t^(q+1)
      rw [max_eq_left (sub_nonneg.mpr hu), pow_succ]
      ring
    _ = _ := by
      have hq : Continuous (fun t : ℝ => t^q) := by fun_prop
      have hq' : Continuous (fun t : ℝ => a*t^(q+1)) := by fun_prop
      rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) (hq'.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one,
        pow_succ _ (q+1), inv_pow]
      field_simp <;> ring

theorem tent_moment (n j : ℕ) :
    (∫ y in Icc (0:ℝ) 1, tent K n y * y^j) =
      pairedLambda K n / (n:ℝ)^degreeAt (j+1) /
        ((degreeAt (j+1):ℝ) * ((degreeAt (j+1):ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tent, paired_zero]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hg : Continuous (fun y : ℝ => tent K n y * y^j) := (tent_cont K n).mul (continuous_id.pow j)
  have he := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 1) (f := fun t : ℝ => t^2) (f' := fun t => 2*t)
    (fun t _ => by simpa using (hasDerivAt_pow 2 t))
    (by fun_prop) hg
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), one_pow, Function.comp_apply] at he
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = (∫ t in (0:ℝ)..1, tent K n (t^2) * (t^2)^j * (2*t)) := he.symm
    _ = ∫ t in (0:ℝ)..1, pairedLambda K n * (t^(4+2*j) * max (1 - (n:ℝ)*t) 0) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      change tent K n (t^2) * (t^2)^j * (2*t) =
        pairedLambda K n * (t^(4+2*j) * max (1 - (n:ℝ)*t) 0)
      rw [tent, Real.sqrt_sq ht.1, pow_add t 4 (2*j), pow_mul t 2 j]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, cutoff_integral _ h1,
        show degreeAt (j+1) = 4+2*j+1 by unfold degreeAt; omega,
        Nat.cast_succ]
      ring


variable {K} (F : FieldCompletion K)
include F in
theorem prime_compact_cont : ContinuousOn (compactRow (arithmeticSide K)) (Icc 0 1) := by
  have hm : Summable (fun n : ℕ => pairedLambda K n / (n : ℝ)^3) :=
    (adjacent_prime_sum F 0).summable
  exact (continuousOn_tsum (s := Icc (0:ℝ) 1) (fun n => (tent_cont K n).continuousOn)
    hm (fun n _ hy => tent_majorant K n hy.1)).congr (fun _ hy => tent_sum K hy.1)

include F in
theorem prime_compact_moment (j : ℕ) :
    compactMoment (arithmeticSide K) j =
      (∑' n : ℕ, pairedLambda K n / (n : ℝ) ^ degreeAt (j+1)) /
        ((degreeAt (j+1) : ℝ) * ((degreeAt (j+1) : ℝ) + 1)) := by
  let G (n : ℕ) (y : ℝ) := tent K n y * y^j
  let d : ℝ := (degreeAt (j+1) : ℝ) * ((degreeAt (j+1) : ℝ) + 1)
  have hg (n : ℕ) : IntegrableOn (G n) (Icc 0 1) :=
    ((tent_cont K n).mul (continuous_id.pow j)).continuousOn.integrableOn_Icc
  have hs : Summable (fun n => ∫ y in Icc (0:ℝ) 1, ‖G n y‖) := by
    refine ((adjacent_prime_sum F (j+1)).summable.div_const d).congr ?_
    intro n
    refine (tent_moment K n j).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro y hy
    exact (Real.norm_of_nonneg (mul_nonneg (tent_nonneg K n hy.1)
      (pow_nonneg hy.1 j))).symm
  calc
    _ = ∫ y in Icc (0:ℝ) 1, ∑' n, G n y := by
      unfold compactMoment
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      simp only [G, tent_sum K hy.1, tsum_mul_right]
    _ = ∑' n, ∫ y in Icc (0:ℝ) 1, G n y :=
      (integral_tsum_of_summable_integral_norm (F := G) (μ := volume.restrict (Icc 0 1)) hg hs).symm
    _ = _ := by
      rw [← tsum_div_const]
      exact tsum_congr fun n => tent_moment K n j

end Secondgen.Admission.OddURH.O02Riesz

end
