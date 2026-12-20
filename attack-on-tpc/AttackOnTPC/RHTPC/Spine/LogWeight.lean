import AttackOnTPC.RHTPC.Spine.Definitions

/-!
# Error of the harmonic block weight

The logarithmic increment from n to n+1 lies between the two endpoint
reciprocals. The gaps telescope over the block from m to m².
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

theorem logWeight_step {n : ℕ} (hn : 1 ≤ n) :
    ((n+1 : ℕ) : ℝ)⁻¹ ≤ Real.log (n+1 : ℕ) - Real.log n ∧
      Real.log (n+1 : ℕ) - Real.log n ≤ (n : ℝ)⁻¹ := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy : 0 < (n : ℝ) + 1 := by positivity
  have upper := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have lower := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne', div_sub_one hx.ne',
    show (n : ℝ) + 1 - n = 1 by ring, one_div] at upper
  rw [Real.log_div hx.ne' hy.ne', div_sub_one hy.ne',
    show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, neg_div, one_div] at lower
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨by linarith only [lower], upper⟩

private theorem logWeight_H_succ (n : ℕ) :
    H (n+1) = H n + ((n+1 : ℕ) : ℝ)⁻¹ := by
  have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : n+1 ∉ Finset.Icc 1 n := by
    intro hi
    have := (Finset.mem_Icc.mp hi).2
    omega
  unfold H
  rw [he, Finset.sum_insert hn, add_comm]

theorem logWeight_bounds {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    H n - H m ≤ Real.log n - Real.log m ∧
    Real.log n - Real.log m - (H n - H m) ≤ (m : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    obtain ⟨hl, hu⟩ := logWeight_step (hm.trans hmn)
    rw [logWeight_H_succ]
    constructor
    · linarith only [ih.1, hl]
    · linarith only [ih.2, hu]

theorem h_log_error {m : ℕ} (hm : 1 ≤ m) :
    |Real.log m - h m| ≤ (m : ℝ)⁻¹ := by
  have hsq : m ≤ m^2 := by nlinarith
  obtain ⟨hl, hu⟩ := logWeight_bounds hm hsq
  have he : Real.log (m^2 : ℕ) - Real.log m = Real.log m := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_two]
    ring
  rw [he] at hl hu
  unfold h
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact hu.trans (sub_le_self _ (by positivity))

end AttackOnTPC.RHTPC
