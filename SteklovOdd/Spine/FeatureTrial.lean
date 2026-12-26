import Spine.FeatureMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

namespace SteklovOdd

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def dilateFeature (X : C(ℝ, E)) (t : ℝ) : C(ℝ, E) :=
  ⟨fun x => X (Real.pi * t / 2 * x), X.continuous.comp (continuous_const.mul continuous_id)⟩

noncomputable def featureTrial (X : C(ℝ, E)) (c : E) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(Real.pi * t / 2), (inner ℝ c (X s)) ^ 2) / Real.pi

noncomputable def featureProfile (X : C(ℝ, E)) (t : ℝ) : ℝ :=
  sSup {z | ∃ c : E, ‖c‖ = 1 ∧ z = featureTrial X c t}

theorem featureTrial_mono (X : C(ℝ, E)) (c : E) : Monotone (featureTrial X c) := by
  intro t u htu
  have hc : Continuous (fun s => (inner ℝ c (X s)) ^ 2) :=
    (continuous_const.inner X.continuous).pow 2
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htu Real.pi_pos.le)
    (by norm_num : (0 : ℝ) ≤ 2)
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi * t / 2)) (hc.intervalIntegrable _ (Real.pi * u / 2))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _)

theorem featureTrial_deriv (X : C(ℝ, E)) (c : E) (t : ℝ) :
    HasDerivAt (featureTrial X c) ((featureV (dilateFeature X t) c 1) ^ 2 / 2) t := by
  let f := fun s => (inner ℝ c (X s)) ^ 2
  have hc : Continuous f := (continuous_const.inner X.continuous).pow 2
  have hf := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (Real.pi * t / 2)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hg : HasDerivAt (fun x => Real.pi * x / 2) (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul Real.pi).div_const 2
  have he : (featureV (dilateFeature X t) c 1) ^ 2 / 2 =
      f (Real.pi * t / 2) * (Real.pi / 2) / Real.pi := by
    change (inner ℝ c (X (Real.pi * t / 2 * 1))) ^ 2 / 2 = _
    rw [mul_one]
    unfold f
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact (hf.comp t hg).div_const _

theorem featureTrial_eq [FiniteDimensional ℝ E] (X : C(ℝ, E)) (c : E)
    {t : ℝ} (ht : 0 < t) :
    featureTrial X c t = t / 2 * inner ℝ c (featureH (dilateFeature X t) c) := by
  let f := fun s => (inner ℝ c (X s)) ^ 2
  have h : Real.pi * t / 2 ≠ 0 := (half_pos (mul_pos Real.pi_pos ht)).ne'
  rw [inner_featureH, moment_apply]
  simp only [← sq]
  change (∫ s in (0 : ℝ)..(Real.pi * t / 2), f s) / Real.pi =
    t / 2 * ∫ s in (0 : ℝ)..1, f (Real.pi * t / 2 * s)
  rw [intervalIntegral.integral_comp_mul_left f h, mul_zero, mul_one, smul_eq_mul]
  field_simp [Real.pi_ne_zero, ht.ne']

end SteklovOdd
