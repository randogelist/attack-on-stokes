import Spine.CosineTail
import Spine.CosineFraction
import Spine.MassDefect

/-! A uniform gap at the full-circle value, including after the infimum.
The first coefficient loses mass outside the arcs. Every other coefficient
has physical frequency at least three. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem combine_mass_defect {c B E H T : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (he : H + 3 * T ≤ E)
    (hb : 2 * B + H ≤ 2 * (H + T) + c * H + 2 * T) :
    B ≤ ((2 + c) / 3) * E := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hc.2.le) hH
  have h₂ := mul_nonneg hc.1.le hT
  have h₃ := mul_le_mul_of_nonneg_left he (add_nonneg zero_lt_two.le hc.1.le)
  linarith only [hb, h₁, h₂, h₃]

theorem cosine_mass_le_gap {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      ((2 + cosineFraction α) / 3) * dirichletEnergy (baseMode 1 a) := by
  have hf := (analyticOnNhd_trigEval (baseMode 1 a)).continuous
  have hh : Continuous (fun x => a 0 * Real.cos x) := continuous_const.mul Real.continuous_cos
  have hg := (analyticOnNhd_trigEval (baseMode 1 (a.erase 0))).continuous
  have hΓ : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have h := mass_defect hΓ hf hh hg (cosine_split a)
  rw [cosine_head_full, cosine_head_mass ha, cosine_full_split] at h
  exact combine_mass_defect (cosineFraction_bounds ha) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
    (intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le (fun _ => sq_nonneg _))
    (cosine_tail_energy a) h

theorem cosine_gap_le_oddCosInf {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 / ((2 + cosineFraction α) / 3) ≤ oddCosInf α := by
  have hp : 0 < (2 + cosineFraction α) / 3 :=
    div_pos (add_pos zero_lt_two (cosineFraction_bounds ha).1) (by linarith)
  apply le_csInf (oddCosValues_nonempty ha)
  rintro q ⟨a, hB, rfl⟩
  unfold oddCosQuot
  apply (div_le_div_iff₀ hp hB).mpr
  rw [one_mul, mul_comm (dirichletEnergy _)]
  exact cosine_mass_le_gap ha a

/-- An explicit two-sided estimate for the reciprocal profile. -/
theorem oddCosRecip_sandwich {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    cosineFraction α ≤ oddCosRecip α ∧ oddCosRecip α ≤ (2 + cosineFraction α) / 3 := by
  refine ⟨oddCosRecip_cosine_bound ha, ?_⟩
  have hp : 0 < (2 + cosineFraction α) / 3 :=
    div_pos (add_pos zero_lt_two (cosineFraction_bounds ha).1) (by linarith)
  have h := inv_anti₀ (one_div_pos.mpr hp) (cosine_gap_le_oddCosInf ha)
  rw [one_div, inv_inv] at h
  rw [oddCosRecip_interior ha]
  exact h

theorem oddCosRecip_lt_one {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α < 1 := by
  have h := (cosineFraction_bounds ha).2
  exact (oddCosRecip_sandwich ha).2.trans_lt (by linarith only [h])

theorem one_lt_oddCosInf {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 < oddCosInf α := by
  have h := oddCosRecip_lt_one ha
  rw [oddCosRecip_interior ha] at h
  exact (inv_lt_one₀ (zero_lt_one.trans_le (one_le_oddCosInf ha))).mp h

end SteklovOdd
