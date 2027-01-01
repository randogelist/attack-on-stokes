-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Density.Smooth

/-! Relative changes of trit precision.
The head calculation allows a gap up to one twentieth of the depth. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent

open CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five
open CollatzLocal.Five.LateBands

variable {m n : ℕ}

theorem wide_gap (hn : 92000 ≤ n) (hw : 20 * (n - m) ≤ n) {d : ℕ} (hd : d ∈ counts n) :
    135 * n ≤ 1000 * (m + 1 - d) := by
  have hu := (mem_Icc.mp hd).2
  unfold winHi at hu
  have h : 2 * (d : ℝ) ≤ headLen n + 2 * (radius n : ℝ) := by
    exact_mod_cast (show 2 * d ≤ headLen n + 2 * radius n by omega)
  have hn' : (92000 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 100 * (d : ℝ) ≤ 81 * n := by
    linarith only [hn', h, (headLen_bounds n).2, cut_radius hn]
  have he' : 100 * d ≤ 81 * n := by exact_mod_cast he
  omega

private theorem power_cost {x : ℝ} (hx : 92000 ≤ x) :
    0.00001 ^ 2 * (3 * Real.sqrt (x * Real.log x) * (1000 / (0.135 * x)) ^ 5) *
      (9 * Real.log x) ≤ (93000 / x ^ 2) ^ 2 := by
  have hp : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs : Real.sqrt (x * Real.log x) * Real.log x ≤ 0.142 * x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (cube_bound hx) hp.le, sq_nonneg x]
  field_simp
  linarith only [hs, hp]

private theorem cost_sum (hn : 92000 ≤ n) (hw : 20 * (n - m) ≤ n) :
    (∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) ≤
      3 * Real.sqrt ((n : ℝ) * Real.log n) * (1000 / (0.135 * (n : ℝ))) ^ 5 := by
  have hn0 : 0 < n := by omega
  calc
    _ ≤ ∑ _d ∈ counts n, (1000 / (0.135 * (n : ℝ))) ^ 5 := by
      refine sum_le_sum fun d hd => pow_le_pow_left₀ (by positivity) ?_ _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hs : 135 * (n : ℝ) ≤ 1000 * ((m + 1 - d : ℕ) : ℝ) := by
        exact_mod_cast wide_gap hn hw hd
      linarith only [hs]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (tiny_counts_card hn) (by positivity)

theorem wide_head_cost (hn : 92000 ≤ n) (hw : 20 * (n - m) ≤ n) :
    ((0.00001 : ℝ) ^ 2 * ∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) *
      (∑ d ∈ counts n, residueAvg n (fun y => headDensity n (headLen n) (kept n) d y ^ 2)) ≤
      (93000 / (n : ℝ) ^ 2) ^ 2 := by
  have hcol := head_collision_square (head_size n)
    (show (8 : ℝ) ≤ n by exact_mod_cast (show 8 ≤ n by omega)) (kept_safe n) (counts n)
  refine (mul_le_mul_of_nonneg_left hcol
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_sum hn hw) (sq_nonneg _))
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n))).trans
    (power_cost (by exact_mod_cast hn))

theorem relative_band (hn : 92000 ≤ n) (hm : m < n) (hw : 20 * (n - m) ≤ n) :
    BandBound m n (bits (4 * n) (4 * n)) ((93000 / (n : ℝ) ^ 2) ^ 2) (6 / (n : ℝ) ^ 2) := by
  have hd : ∀ d ∈ counts n, d + 1158 ≤ m + 1 := by
    intro d hd
    have := wide_gap hn hw hd
    omega
  have hh : headLen n ≤ 4 * n := headLen_le (by omega)
  have he := (groupMass_extend_energy hm (by omega : n ≤ 4 * n) (kept_subset n) (kept_count n)
    hd hh le_rfl).trans (wide_head_cost hn hw)
  exact (band_of_head hm.le (kept_subset n) hh le_rfl (cut_loss hn) he).mono
    le_rfl (by rw [← mul_div_assoc]; norm_num)

theorem relative_bound (hn : 92000 ≤ n) (hm : m ≤ n) (hw : 20 * (n - m) ≤ n) :
    dist hm ≤ 94000 / (n : ℝ) ^ 2 := by
  have hn0 : 0 < n := by omega
  rcases hm.eq_or_lt with h|lt
  · subst m
    rw [dist_proj le_rfl le_rfl]
    simp only [avgDist, sub_self, abs_zero, residueAvg_const]
    positivity
  have hs := mean_band (by positivity) (relative_band hn lt hw)
  apply (dist_triangle lt.le hn0).trans
  refine le_trans (add_le_add_right hs _) ?_
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end CollatzLocal.Power
end
