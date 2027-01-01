/- Adapted from Level.Descent.Density.Energy by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Retain
public import Level.Five.HeadBound
public import Level.Five.HeadCollision
public import Level.Five.CompareBits

/-! The marked estimate at the precisions needed for the first transfer. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five
open CollatzLocal.Five.LateBands

variable {m n : ℕ}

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
  <;> linarith only [hs, hp]

private theorem cost_sum (hn : 92000 ≤ n) (hw : n ≤ m + 5000) :
    (∑ d ∈ counts n, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) ≤
      3 * Real.sqrt ((n : ℝ) * Real.log n) * (1000 / (0.135 * (n : ℝ))) ^ 5 := by
  have hn0 : 0 < n := by omega
  calc
    _ ≤ ∑ _d ∈ counts n, (1000 / (0.135 * (n : ℝ))) ^ 5 := by
      refine sum_le_sum fun d hd => pow_le_pow_left₀ (by positivity) ?_ _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hs : 135 * (n : ℝ) ≤ 1000 * ((m + 1 - d : ℕ) : ℝ) := by
        exact_mod_cast cut_gap hn hw hd
      linarith only [hs]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (tiny_counts_card hn) (by positivity)

theorem head_cost (hn : 92000 ≤ n) (hw : n ≤ m + 5000) :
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

theorem thin_band (hn : 92000 ≤ n) (hm : m < n) (hw : n ≤ m + 5000) :
    BandBound m n (bits (4 * n) (4 * n)) ((93000 / (n : ℝ) ^ 2) ^ 2) (6 / (n : ℝ) ^ 2) := by
  have hd : ∀ d ∈ counts n, d + 1158 ≤ m + 1 := by
    intro d hd
    have := cut_gap hn hw hd
    omega
  have hh : headLen n ≤ 4 * n := headLen_le (by omega)
  have he := (groupMass_extend_energy hm (by omega : n ≤ 4 * n) (kept_subset n) (kept_count n)
    hd hh le_rfl).trans (head_cost hn hw)
  exact (band_of_head hm.le (kept_subset n) hh le_rfl (cut_loss hn) he).mono
    le_rfl (by rw [← mul_div_assoc]; norm_num)

end CollatzLocal.Descent
end
