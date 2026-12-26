import Spine.ScaleMass
import Mathlib.Order.Filter.Finite

/-! Energy of a feature trial and recovery of each finitely supported trace. -/

namespace SteklovOdd

open Filter OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem scaleFeature_norm_sq {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) :
    ‖c‖ ^ 2 = ∑ i : Fin N, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, pow_two]

private theorem scaleEnergy_term (N i : ℕ) (x : ℝ) :
    (2 * (i : ℝ) + 1) * (x * Real.sqrt (2 * scaleWeight N i)) ^ 2 =
      4 * (scaleCoeff N i * x ^ 2) := by
  have hn : 2 * (i : ℝ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg zero_lt_two.le (Nat.cast_nonneg _)) zero_lt_one).ne'
  have hw : (2 * (i : ℝ) + 1) * scaleWeight N i = 2 * scaleCoeff N i := by
    simp only [scaleWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [← mul_assoc, mul_comm (2 * (i : ℝ) + 1) (2 / (2 * (i : ℝ) + 1)),
      div_mul_cancel₀ _ hn]
  rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_lt_two.le (scaleWeight_nonneg N i))]
  calc
    _ = 2 * ((2 * (i : ℝ) + 1) * scaleWeight N i) * x ^ 2 := by ring
    _ = _ := by rw [hw]; ring

theorem scaleFeature_energy {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) {a : ℕ →₀ ℝ}
    (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) :
    dirichletEnergy (baseMode 1 a) =
      4 * Real.pi * ∑ i : Fin N, scaleCoeff N i.val * (c i) ^ 2 := by
  rw [band_energy_eq_matrixEnergy hs, matrixEnergy]
  simp only [ha, scaleEnergy_term, ← Finset.mul_sum]
  ring

theorem scaleFeature_energy_le {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) {a : ℕ →₀ ℝ}
    (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) :
    dirichletEnergy (baseMode 1 a) ≤ 4 * Real.pi * ‖c‖ ^ 2 := by
  rw [scaleFeature_energy c hs ha, scaleFeature_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
  refine Finset.sum_le_sum ?_
  intro i _
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (scaleCoeff_bounds N i.val).2 (sq_nonneg (c i))

theorem eventually_scaleFeature_energy (a : ℕ →₀ ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ c : EuclideanSpace ℝ (Fin N), a.support ⊆ Finset.range N ∧
      (∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) ∧
      r * (4 * Real.pi * ‖c‖ ^ 2) ≤ dirichletEnergy (baseMode 1 a) := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ∈ a.support, i < N ∧ r < scaleCoeff N i :=
    (eventually_all_finset a.support).2 fun i _ =>
      (eventually_gt_atTop i).and ((tendsto_order.mp (tendsto_scaleCoeff i)).1 r hr1)
  filter_upwards [he] with N hN
  have hs : a.support ⊆ Finset.range N := fun i hi => Finset.mem_range.mpr (hN i hi).1
  let c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
    (fun i : Fin N => a i.val / Real.sqrt (2 * scaleWeight N i.val))
  have hc (i : Fin N) : c i = a i.val / Real.sqrt (2 * scaleWeight N i.val) := rfl
  have ha (i : Fin N) : a i.val = c i * Real.sqrt (2 * scaleWeight N i.val) := by
    rw [hc]
    by_cases hi : i.val ∈ a.support
    · have hp : 0 < scaleWeight N i.val := by
        unfold scaleWeight
        exact mul_pos (div_pos zero_lt_two (Nat.cast_pos.mpr (Nat.succ_pos _)))
          (hr.trans (hN i.val hi).2)
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos zero_lt_two hp)).ne').symm
    · rw [Finsupp.notMem_support_iff.mp hi, zero_div, zero_mul]
  refine ⟨c, hs, ha, ?_⟩
  rw [scaleFeature_energy c hs ha, scaleFeature_norm_sq, mul_left_comm r (4 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : i.val ∈ a.support
  · exact mul_le_mul_of_nonneg_right (hN i.val hi).2.le (sq_nonneg _)
  · simp [hc, Finsupp.notMem_support_iff.mp hi]

end SteklovOdd
