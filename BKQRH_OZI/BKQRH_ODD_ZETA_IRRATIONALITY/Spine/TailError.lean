import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PolyGrowth
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.TailTelescoping

/-! Scale a vanishing sequence by p^N. The degree bound on the numerator
of its first difference gives a remaining error bounded by a constant / p. -/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

theorem harmonicTail_zero (k : ℕ) :
    Tendsto (harmonicTail k) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun n : ℕ => 1 / (n : ℝ)^oddOrder k)

theorem harmonicTail_step (k p : ℕ) :
    harmonicTail k p - harmonicTail k (p + 1) = 1 / (p : ℝ)^oddOrder k := by
  let f (n : ℕ) := 1 / (n : ℝ)^oddOrder k
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by unfold oddOrder; omega)
  have ht : Summable (fun n => f (n+p)) := (summable_nat_add_iff p).mpr hf
  have he : harmonicTail k p = 1 / (p : ℝ)^oddOrder k + harmonicTail k (p+1) := by
    change (∑' n, f (n+p)) = f p + ∑' n, f (n+(p+1))
    rw [ht.tsum_eq_zero_add, zero_add]
    apply congrArg (fun y : ℝ => f p + y)
    exact tsum_congr fun n => congrArg f (by omega)
  exact sub_eq_iff_eq_add.mpr he

private theorem reciprocal_step_le {x : ℝ} (hx : 1 ≤ x) :
    1 / x^2 ≤ 2 * (1 / x - 1 / (x + 1)) := by
  have h : 0 < x := by linarith
  have h' : 0 < x + 1 := by linarith
  field_simp
  nlinarith

private theorem numerator_step_le (N : ℕ) (hN : 2 ≤ N) (x y c : ℝ)
    (hx : 1 ≤ x) (hc : 0 ≤ c) (hy : |y| ≤ c * x^(N-2)) :
    |y / (x^N * (x+1)^N)| ≤
      (2*c) * (1/x - 1/(x+1)) / (x+1)^N := by
  have h : 0 < x := by linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < x^N * (x+1)^N), ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    |y| / x^N ≤ c * x^(N-2) / x^N := div_le_div_of_nonneg_right hy (by positivity)
    _ = c * (1 / x^2) := by
      have hp : x^N = x^(N-2) * x^2 := by rw [← pow_add, Nat.sub_add_cancel hN]
      rw [hp]
      field_simp
    _ ≤ c * (2 * (1/x - 1/(x+1))) := mul_le_mul_of_nonneg_left (reciprocal_step_le hx) hc
    _ = _ := by ring

/-- The factor p^N may be as large as the degree of the phase multiplier. -/
theorem scaled_error_zero (N : ℕ) (hN : 2 ≤ N)
    (E : Polynomial ℤ) (he : E.natDegree ≤ N - 2)
    (F : ℕ → ℝ) (hf : Tendsto F atTop (𝓝 0))
    (hstep : ∀ p : ℕ, 1 ≤ p → F p - F (p + 1) =
      polyValue E p / ((p : ℝ)^N * ((p : ℝ)+1)^N)) :
    Tendsto (fun p : ℕ => (p : ℝ)^N * F p) atTop (𝓝 0) := by
  obtain ⟨c, hc, hb⟩ := polyValue_bound E (N-2) he
  have hd : ∀ p : ℕ, 1 ≤ p → |F p - F (p + 1)| ≤
      (2*c) * (1 / (p : ℝ) - 1 / ((p : ℝ) + 1)) / ((p : ℝ) + 1)^N := by
    intro p hp
    rw [hstep p hp]
    exact numerator_step_le N hN _ _ _ (by exact_mod_cast hp) hc (hb p hp)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (2*c)).eventually (gt_mem_nhds hε)] with p hp hv
  have h : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have he' := telescoping_control F N (C := 2*c) (by positivity) hf hd p hp
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos h N)]
  calc
    _ ≤ (p : ℝ)^N * ((2*c) * (1 / (p : ℝ)) / (p : ℝ)^N) :=
      mul_le_mul_of_nonneg_left he' (pow_pos h N).le
    _ = (2*c) / (p : ℝ) := by rw [mul_div_cancel₀ _ (pow_pos h N).ne', ← mul_div_assoc, mul_one]
    _ < ε := hv

end BKQ
end
