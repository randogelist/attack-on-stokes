import Intermediate.Edge09
import Intermediate.Bridge07

/-! B08 specializes the proved family to the concrete constant
sum_j 1 / (2^(3^j) + 1). Its inputs are E09 and the existing B07 family.
Native build evidence is separate from this source. -/

namespace IrrationalityOperator.Intermediate

theorem B08_ternary_term_eq (j : ℕ) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) j =
      (1 : ℝ) / ((2 : ℝ)^(3^j) + 1) := by
  simp [seriesTerm, lacunaryB]

theorem B08_ternary_value_eq :
    ternaryValue = ∑' j : ℕ, (1 : ℝ) / ((2 : ℝ)^(3^j) + 1) := by
  unfold ternaryValue seriesValue
  exact tsum_congr B08_ternary_term_eq

/-- The explicit cubic lacunary series converges. -/
theorem B08_ternary_summable :
    Summable (seriesTerm (fun _ : ℕ => 1) (lacunaryB 2 3 1 1)) := by
  have hs := B07_lacunary_rational_shift_summable 2 3 1 1
    (fun _ : ℕ => 1) (by decide) (by decide) (by decide)
    (by simpa using E09_constant_one_growth)
  have hdisplay : Summable (fun j : ℕ =>
      (1 : ℝ) / ((2 : ℝ)^(3^j) + 1)) := by
    simpa using hs
  exact hdisplay.congr (fun j => (B08_ternary_term_eq j).symm)

/-- Irrationality of the concrete constant, with all family hypotheses supplied. -/
theorem B08_ternary_irrational : Irrational ternaryValue := by
  have hi := (B07_lacunary_scaled_irrational_iff_cofinal_support 2 3 1 1
    (fun _ : ℕ => 1) (by decide) (by decide) (by decide)
    (by simpa using E09_constant_one_growth)).2 E09_constant_one_cofinal
  have hA : lacunaryA 1 (fun _ : ℕ => 1) = (fun _ : ℕ => 1) := by
    funext j
    simp [lacunaryA]
  rw [hA] at hi
  unfold ternaryValue
  exact hi

theorem B08_ternary_displayed_irrational :
    Irrational (∑' j : ℕ, (1 : ℝ) / ((2 : ℝ)^(3^j) + 1)) := by
  rw [← B08_ternary_value_eq]
  exact B08_ternary_irrational

end IrrationalityOperator.Intermediate
