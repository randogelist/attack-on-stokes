import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries

noncomputable section

namespace OddZetaTwoThirds

def oddZeta (k : ℕ) : ℝ := (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re

/-- Identify the real series used by the grids with the real part of the
classical Riemann zeta function. The term at 0 in the unshifted sum is zero. -/
theorem zeta_nat_sum {s : ℕ} (hs : 1 < s) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ s) (riemannZeta (s : ℂ)).re := by
  have he : riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hs, Complex.ofReal_tsum]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  rw [he, Complex.ofReal_re]
  exact (Real.summable_one_div_nat_pow.mpr hs).hasSum

theorem oddZeta_sum {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2*k+1)) (oddZeta k) := by
  have hs : 1 < 2*k+1 := by omega
  have h := (hasSum_nat_add_iff' 1).mpr (zeta_nat_sum hs)
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow (show 2*k+1 ≠ 0 by omega),
    div_zero, sub_zero, Nat.cast_add, Nat.cast_one, oddZeta] using h

end OddZetaTwoThirds

end
