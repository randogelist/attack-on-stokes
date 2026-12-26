import Spine.ProfileBounds

/-! Separation of the first cosine from the odd frequencies at least three. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem split_cosine_sum (a : ℕ →₀ ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ a.support, g i (a i)) =
      g 0 (a 0) + ∑ i ∈ (a.erase 0).support, g i ((a.erase 0) i) :=
  (Finsupp.add_sum_erase' a 0 g hg).symm

theorem cosine_split (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode 1 a) x = a 0 * Real.cos x + trigEval (baseMode 1 (a.erase 0)) x := by
  rw [eval_baseMode, eval_baseMode]
  refine (split_cosine_sum a (fun i b => b * Real.cos ((modeFreq 1 i : ℝ) * x))
    (fun _ => zero_mul _)).trans ?_
  rw [show modeFreq 1 0 = 1 from rfl, Nat.cast_one, one_mul]

theorem cosine_full_split (a : ℕ →₀ ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 a) x) ^ 2) =
      Real.pi * (a 0) ^ 2 +
        (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 (a.erase 0)) x) ^ 2) := by
  rw [full_baseMode_mass, full_baseMode_mass, ← mul_add]
  exact congrArg (Real.pi * ·) (split_cosine_sum a (fun _ b => b ^ 2) (by simp))

theorem cosine_tail_energy (a : ℕ →₀ ℝ) :
    Real.pi * (a 0) ^ 2 +
      3 * (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 (a.erase 0)) x) ^ 2) ≤
      dirichletEnergy (baseMode 1 a) := by
  rw [full_baseMode_mass, energy_baseMode_formula Nat.one_pos,
    mul_left_comm (3 : ℝ) Real.pi, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [split_cosine_sum a (fun i b => (modeFreq 1 i : ℝ) * b ^ 2) (by simp),
    show modeFreq 1 0 = 1 from rfl, Nat.cast_one, one_mul, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro i hi
  rw [Finsupp.support_erase] at hi
  have h := (Finset.mem_erase.mp hi).1
  have hf : 3 ≤ modeFreq 1 i := by
    simp only [modeFreq, Nat.mul_one]
    omega
  have hr : (3 : ℝ) ≤ modeFreq 1 i := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le.mpr hf : ((3 : ℕ) : ℝ) ≤ modeFreq 1 i)
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end SteklovOdd
