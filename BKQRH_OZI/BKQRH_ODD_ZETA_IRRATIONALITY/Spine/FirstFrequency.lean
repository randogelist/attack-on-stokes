import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.TailExpansion

/-! A one-frequency test and reconstruction of the other prime-pair coefficients. -/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

/-- Only the first frequency of the normalized, weighted prime sums.
This comparison does not assume the existence of the continuation. -/
theorem first_frequency_iff (hw : ProgressionWeyl) (k : ℕ) :
    Irrational (riemannZeta (oddOrder k : ℂ)).re ↔
      ∀ j : ℕ, Tendsto (fun X => momentSq k j X 1) atTop (𝓝 0) := by
  rw [← oddValue_eq_zeta]
  have hm := moments_of_polynomial_inputs tailExpansion hw
  constructor
  · intro hi j
    exact hm.cancel k hi j 1 one_ne_zero
  · intro h
    by_contra hn
    obtain ⟨j, hj⟩ := (hm.concentrate k hn).exists
    exact zero_ne_one (tendsto_nhds_unique (h j) (hj 1 one_ne_zero))

/-- The second coefficient in the paper has internal index one. -/
theorem second_coefficient_iff (hw : ProgressionWeyl)
    {c : ℕ → ℕ → ℝ} (hc : PairLaw c) (k : ℕ) :
    Irrational (riemannZeta (oddOrder k : ℂ)).re ↔ c k 1 = 1 / 2 := by
  rw [← oddValue_eq_zeta, identify_pairLaw (moments_of_polynomial_inputs tailExpansion hw) hc]
  by_cases h : Irrational (oddValue k) <;> norm_num [evaluatedRows, h]

/-- Every coefficient follows from this same second coefficient. -/
theorem reconstruct_row (hw : ProgressionWeyl)
    {c : ℕ → ℕ → ℝ} (hc : PairLaw c) (k n : ℕ) :
    ((n : ℝ) + 1) * c k n = 1 + (n : ℝ) * (2 * c k 1 - 1) := by
  rw [identify_pairLaw (moments_of_polynomial_inputs tailExpansion hw) hc]
  by_cases h : Irrational (oddValue k)
  · have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [evaluatedRows, if_pos h, Nat.cast_one]
    field_simp <;> ring
  · simp only [evaluatedRows, if_neg h]
    ring

end BKQ
end
