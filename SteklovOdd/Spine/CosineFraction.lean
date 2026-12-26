import Spine.CosineBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The exact proportion of the first cosine's mass on two symmetric arcs. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def cosineFraction (α : ℝ) : ℝ :=
  α + Real.sin (Real.pi * α) / Real.pi

theorem cosineFraction_bounds {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    cosineFraction α ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := mul_pos Real.pi_pos ha.1
  have hu : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hs : Real.sin (Real.pi * α) < Real.pi - Real.pi * α := by
    have hd := sub_pos.mpr hu
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hd
      Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    rw [Real.sin_zero, sub_zero, sub_zero] at he
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (hx.2.le.trans (sub_le_self _ hp.le)) hx.1
    rw [Real.cos_zero, he, Real.sin_pi_sub] at hc
    exact (div_lt_one hd).mp hc
  refine ⟨add_pos ha.1 (div_pos (Real.sin_pos_of_pos_of_lt_pi hp hu) Real.pi_pos), ?_⟩
  unfold cosineFraction
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ Real.pi_pos, sub_mul, one_mul, mul_comm α]
  exact hs

theorem cosine_head_mass {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    (∫ x in symArcs α 2, (c * Real.cos x) ^ 2) =
      cosineFraction α * (Real.pi * c ^ 2) := by
  have he (x : ℝ) : trigEval (baseMode 1 (Finsupp.single 0 1)) x = Real.cos x := by
    simp [eval_baseMode, modeFreq]
  have hm := cosine_single_mass ha
  unfold bdryL2 at hm
  simp only [he] at hm
  simp only [mul_pow]
  rw [MeasureTheory.integral_const_mul, hm, cosineFraction, ← mul_assoc, add_mul,
    div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm α, mul_comm (c ^ 2)]

theorem cosine_head_full (c : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (c * Real.cos x) ^ 2) = Real.pi * c ^ 2 := by
  have hf : (∫ x in (0 : ℝ)..2 * Real.pi, (Real.cos x) ^ 2) = Real.pi := by
    have h := full_cosine_pair Nat.one_pos Nat.one_pos
    rw [if_pos rfl] at h
    simpa only [Nat.cast_one, one_mul, pow_two] using h
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, hf, mul_comm]

end SteklovOdd
