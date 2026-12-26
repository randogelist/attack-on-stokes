import Spine.SharpDefect
import Spine.ProfileGap
import Spine.BandProfile

/-! A sharper upper bound from the first cosine and the spectral gap
to all remaining positive odd modes. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem combine_sharp_defect {c B E H T : ℝ} (hc : 0 < c)
    (he : H + 3 * T ≤ E)
    (hb : 9 * c * B ≤ (1 + 2 * c) * (2 * (c * H) +
      c * (3 * (H + T) - 2 * H + 6 * T))) :
    B ≤ ((1 + 2 * c) / 3) * E := by
  have hp := mul_pos (add_pos one_pos (mul_pos zero_lt_two hc)) hc
  refine le_of_mul_le_mul_left ?_ (mul_pos (by linarith : (0 : ℝ) < 9) hc)
  linarith only [hb, mul_le_mul_of_nonneg_left he hp.le]

theorem cosine_mass_le_sharp {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      ((1 + 2 * cosineFraction α) / 3) * dirichletEnergy (baseMode 1 a) := by
  have hf := (analyticOnNhd_trigEval (baseMode 1 a)).continuous
  have hh : Continuous (fun x => a 0 * Real.cos x) := continuous_const.mul Real.continuous_cos
  have hg := (analyticOnNhd_trigEval (baseMode 1 (a.erase 0))).continuous
  have hΓ : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hc := (cosineFraction_bounds ha).1
  have h := sharp_mass_defect hΓ hf hh hg (cosine_split a) hc
  rw [cosine_head_mass ha, cosine_full_split, cosine_head_full] at h
  exact combine_sharp_defect hc (cosine_tail_energy a) h

/-- Twice the former guaranteed deficit from the full-circle value.
No eigenfunction or concavity hypothesis enters this bound. -/
theorem oddCosRecip_sharper_bound {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α ≤ (1 + 2 * cosineFraction α) / 3 :=
  oddCosRecip_le_of_mass ha (div_pos
    (add_pos one_pos (mul_pos zero_lt_two (cosineFraction_bounds ha).1)) (by linarith))
    (cosine_mass_le_sharp ha)

theorem oddCosRecip_deficit {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    2 / 3 * (1 - cosineFraction α) ≤ 1 - oddCosRecip α ∧
      1 - oddCosRecip α ≤ 1 - cosineFraction α := by
  exact ⟨by linarith only [oddCosRecip_sharper_bound ha],
    sub_le_sub le_rfl (oddCosRecip_cosine_bound ha)⟩

end SteklovOdd
