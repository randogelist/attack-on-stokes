import Spine.CosinePrimitive
import Spine.CosineWindow

/-! A closed upper bound at every odd index from the first cosine alone. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem cosine_single_energy :
    dirichletEnergy (baseMode 1 (Finsupp.single 0 1)) = Real.pi := by
  rw [energy_baseMode_formula Nat.one_pos]
  simp [modeFreq]

theorem cosine_single_mass {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bdryL2 (symArcs α 2) (baseMode 1 (Finsupp.single 0 1)) =
      Real.pi * α + Real.sin (Real.pi * α) :=
  (cosine_window_mass ha).trans (cosine_arcs_mass α)

theorem oddCosInf_le_cosine {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosInf α ≤ Real.pi / (Real.pi * α + Real.sin (Real.pi * α)) := by
  have h := oddCosInf_le (oddCos_single_mass_pos ha)
  rw [oddCosQuot, cosine_single_energy, cosine_single_mass ha] at h
  exact h

theorem oddCosRecip_cosine_bound {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    α + Real.sin (Real.pi * α) / Real.pi ≤ oddCosRecip α := by
  have h := inv_anti₀ (zero_lt_one.trans_le (one_le_oddCosInf ha)) (oddCosInf_le_cosine ha)
  rw [inv_div, add_div, mul_comm Real.pi α, mul_div_cancel_right₀ _ Real.pi_pos.ne',
    mul_comm α Real.pi] at h
  rw [oddCosRecip_interior ha]
  exact h

theorem lt_oddCosRecip {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < oddCosRecip α := by
  have h := cosine_arcs_value ha
  rw [cosine_arcs_mass] at h
  have hp : 0 < Real.sin (Real.pi * α) := by linarith only [h]
  exact (lt_add_of_pos_right α (div_pos hp Real.pi_pos)).trans_le
    (oddCosRecip_cosine_bound ha)

theorem steklovEig_upper_cosine {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {k r : ℕ} (hr : 0 < r) (hk : k + 1 = 2 * r) :
    steklovEig k (symArcs α (k + 1)) ≤
      (r : ℝ) * Real.pi / (Real.pi * α + Real.sin (Real.pi * α)) := by
  rw [mul_div_assoc]
  exact (steklovEig_upper_oddCosInf ha hr hk).trans
    (mul_le_mul_of_nonneg_left (oddCosInf_le_cosine ha) (Nat.cast_nonneg _))

theorem steklovEig_lt_div_fraction {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {k r : ℕ} (hr : 0 < r) (hk : k + 1 = 2 * r) :
    steklovEig k (symArcs α (k + 1)) < (r : ℝ) / α := by
  have h := lt_oddCosRecip ha
  rw [oddCosRecip_interior ha] at h
  have hi := one_div_lt_one_div_of_lt ha.1 h
  rw [one_div, inv_inv, one_div] at hi
  rw [div_eq_mul_inv]
  exact (steklovEig_upper_oddCosInf ha hr hk).trans_lt
    (mul_lt_mul_of_pos_left hi (Nat.cast_pos.mpr hr))

end SteklovOdd
