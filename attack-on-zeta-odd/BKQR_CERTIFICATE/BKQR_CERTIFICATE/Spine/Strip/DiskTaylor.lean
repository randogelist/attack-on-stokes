import Mathlib.Analysis.Complex.TaylorSeries
import BKQR_CERTIFICATE.Spine.Strip.Enclosures

/-!
Taylor estimate for the two Euler–Maclaurin errors in Appendix A.
Work with the residual after subtracting the tabulated quartic. The
first thirteen coefficient comparisons are finite. A coarse bound of
10000 for the residual on radius 3/2 controls all later coefficients.
-/

noncomputable section
namespace BKQ.Certificate.Strip

def diskCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

def diskBudget (n : ℕ) : ℝ :=
  if n < 5 then 2 / 1000000 else 8 / 1000

structure DiskTaylorData (f : ℂ → ℂ) : Prop where
  circle : ∀ z ∈ Metric.sphere (0 : ℂ) (3 / 2), ‖f z‖ ≤ 10000
  coeff : ∀ n : ℕ, n < 13 → ‖diskCoeff f n‖ ≤ diskBudget n

private theorem diskCoeff_bound {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (3 / 2)))
    (h : DiskTaylorData f) (n : ℕ) :
    ‖diskCoeff f n‖ ≤ 10000 / (3 / 2 : ℝ) ^ n := by
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hu := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0 : ℝ) < 3 / 2) (hd.diffContOnCl_ball Set.Subset.rfl) h.circle
  rw [diskCoeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp,
    ← mul_div_assoc]
  exact hu

private theorem diskTaylor_head {f : ℂ → ℂ} (h : DiskTaylorData f)
    (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    ‖∑ n ∈ Finset.range 13, z ^ n * diskCoeff f n‖ ≤ 14 / 1000000 := by
  calc
    _ ≤ ∑ n ∈ Finset.range 13, (1 / 4 : ℝ) ^ n * diskBudget n := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n)
        (h.coeff n (Finset.mem_range.mp hn)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num [Finset.sum_range_succ, diskBudget]

private theorem diskTaylor_tail {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (3 / 2)))
    (h : DiskTaylorData f) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4)
    (hs : Summable (fun n : ℕ => z ^ n * diskCoeff f n)) :
    ‖∑' i : ℕ, z ^ (i + 13) * diskCoeff f (i + 13)‖ ≤ 1 / 1000000 := by
  have ht := (summable_nat_add_iff 13).mpr hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (by norm_num)).mul_right ((1 / 6 : ℝ) ^ 13 * 10000)
  refine (ht.hasSum.norm_le_of_bounded hg ?_).trans (by norm_num)
  intro i
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (1 / 4 : ℝ) ^ (i + 13) * (10000 / (3 / 2 : ℝ) ^ (i + 13)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (diskCoeff_bound hd h _)
        (norm_nonneg _) (by positivity)
    _ = (1 / 6 : ℝ) ^ i * ((1 / 6 : ℝ) ^ 13 * 10000) := by
      rw [← mul_assoc, ← pow_add, show (1 / 6 : ℝ) = (1 / 4) / (3 / 2) by norm_num,
        div_pow (1 / 4 : ℝ) (3 / 2) (i+13)]
      ring

/-- Finite Taylor comparison and the geometric remainder on the smaller disk. -/
theorem diskTaylor_bound {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall 0 (3 / 2)))
    (h : DiskTaylorData f) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    ‖f z‖ ≤ 15 / 1000000 := by
  have hz' : z ∈ Metric.ball (0 : ℂ) (3 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have ht : HasSum (fun n : ℕ => z ^ n * diskCoeff f n) (f z) := by
    simpa only [diskCoeff, sub_zero, smul_eq_mul, mul_left_comm] using
      Complex.hasSum_taylorSeries_on_ball (hd.mono Metric.ball_subset_closedBall) hz'
  have he := (ht.summable.sum_add_tsum_nat_add 13).trans ht.tsum_eq
  rw [← he]
  exact (norm_add_le _ _).trans ((add_le_add (diskTaylor_head h z hz)
    (diskTaylor_tail hd h z hz ht.summable)).trans (by norm_num))

end BKQ.Certificate.Strip
end
