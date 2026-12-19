import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Series
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Product

/-! Bounds on each factor in the product and separation of the actual centered values. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

private theorem lead_inv (k : ℕ) :
    (2 : ℝ) ^ (2 * (k + 1) + 3) * lead k = 1 := by
  unfold lead
  rw [show 2 * (k + 1) + 3 = 5 + 2 * k by omega, pow_add, pow_mul,
    mul_mul_mul_comm, ← mul_pow]
  norm_num

private theorem coarse (k : ℕ) :
    centered (k + 1) ≤ lead k * (37 / 30) := by
  apply (centered_le k).trans
  apply mul_le_mul_of_nonneg_left _ (lead_pos k).le
  have ht : (4 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith only [ht]

private theorem envelope (k : ℕ) :
    centered (k + 1) ≤ 37 / 960 * (4 / 9 : ℝ) ^ k := by
  apply (coarse k).trans
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 4 / 9) k
  unfold lead
  linarith only [hp]

theorem centered_bounds (j : ℕ) (hj : 1 ≤ j) :
    0 < centered j ∧ centered j < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have ht : (4 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨(lead_pos k).trans_le (lead_le k), ?_⟩
  change centered (k + 1) < 1
  linarith only [envelope k, ht]

private theorem centered_decreases (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    centered j < centered i := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hp : lead b ≤ lead a / 4 := by
    have h : (1 / 4 : ℝ) ^ b ≤ (1 / 4 : ℝ) ^ (a + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at h
    unfold lead
    linarith only [h]
  exact lt_of_le_of_lt (coarse b) (lt_of_lt_of_le
    (by linarith only [hp, lead_pos a] : lead b * (37 / 30) < lead a) (lead_le a))

theorem centered_inj (J : Finset ℕ) (hpos : ∀ j ∈ J, 1 ≤ j) :
    Set.InjOn centered (↑J : Set ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact ((centered_decreases i j (hpos i hi) h).ne he.symm).elim
  · exact h
  · exact ((centered_decreases j i (hpos j hj) h).ne he).elim

theorem centered_factor (j : ℕ) (hj : 1 ≤ j) :
    (1 - loss j) * (2 : ℝ) ^ (2 * j + 3) ≤ (1 - centered j) / centered j := by
  apply (le_div_iff₀ (centered_bounds j hj).1).mpr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hnorm : (2 : ℝ) ^ (2 * (k + 1) + 3) * centered (k + 1) ≤
      1 + (7 / 30 : ℝ) * (4 / 9 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_left (centered_le k)
      (by positivity : 0 ≤ (2 : ℝ) ^ (2 * (k + 1) + 3))
    rw [← mul_assoc, lead_inv, one_mul] at h
    exact h
  let u := (4 / 9 : ℝ) ^ k
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : 0 ≤ 1 - (11 / 40 : ℝ) * u := by linarith only [hu']
  change (1 - (11 / 40 : ℝ) * u) * (2 : ℝ) ^ (2 * (k + 1) + 3) * centered (k + 1) ≤
    1 - centered (k + 1)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hnorm hpos).trans ?_
  have he : centered (k + 1) ≤ 37 / 960 * u := envelope k
  change (1 - (11 / 40 : ℝ) * u) * (1 + 7 / 30 * u) ≤ 1 - centered (k + 1)
  nlinarith only [he, hu, sq_nonneg u]

end Secondgen.Admission.OZDIAsym.OddDensity

end
