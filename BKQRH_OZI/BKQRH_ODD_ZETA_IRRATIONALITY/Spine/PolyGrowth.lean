import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Arithmetic

/-!
# Growth of the integer correction polynomial

The sum of the absolute coefficients bounds the polynomial on the
positive integers after division by any power at least its degree.
One additional power gives a bound of the form C / p.
-/

noncomputable section
namespace BKQ
open Filter
open scoped BigOperators Topology

theorem polyValue_bound (P : Polynomial ℤ) (r : ℕ) (hr : P.natDegree ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 1 ≤ p → |polyValue P p| ≤ C * (p : ℝ) ^ r := by
  refine ⟨∑ i ∈ Finset.range (r + 1), |((P.coeff i : ℤ) : ℝ)|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have heval : polyValue P p =
      ∑ i ∈ Finset.range (r + 1), ((P.coeff i : ℤ) : ℝ) * (p : ℝ) ^ i := by
    unfold polyValue
    rw [Polynomial.eval_eq_sum_range' (show P.natDegree < r + 1 by omega)]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [heval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hp') i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' hir) (abs_nonneg _)

theorem polyValue_div_pow_zero (P : Polynomial ℤ) (N : ℕ) (h : P.natDegree < N) :
    Tendsto (fun p : ℕ => polyValue P p / (p : ℝ) ^ N) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := polyValue_bound P (N - 1) (by omega)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with p hp hv
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (pow_nonneg hp'.le N)]
  refine lt_of_le_of_lt ?_ (show C / (p : ℝ) < ε from hv)
  apply (div_le_div_iff₀ (pow_pos hp' N) hp').mpr
  calc
    _ ≤ C * (p : ℝ) ^ (N - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (hb p hp) hp'.le
    _ = C * (p : ℝ) ^ N := by
      rw [mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]

end BKQ
end
