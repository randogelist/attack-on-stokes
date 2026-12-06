import Intermediate.CubicFamilyCore
import Intermediate.Edge09
import Intermediate.Bridge07

/-! B10 specializes the proved lacunary family to constant unit weights
and cubic exponents, uniformly for every natural base b >= 2. Its inputs
are the independent E09 side conditions and the existing B07 family.
Native build evidence is separate from this source. -/

namespace IrrationalityOperator.Intermediate

theorem B10_cubic_term_eq (b j : ℕ) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1) j =
      (1 : ℝ) / ((b : ℝ)^(3^j) + 1) := by
  simp [seriesTerm, lacunaryB]

theorem B10_cubic_value_eq (b : ℕ) :
    cubicValue b = ∑' j : ℕ, (1 : ℝ) / ((b : ℝ)^(3^j) + 1) := by
  unfold cubicValue seriesValue
  exact tsum_congr (B10_cubic_term_eq b)

theorem B10_cubic_denominator_pos (b j : ℕ) :
    0 < lacunaryB b 3 1 1 j := by
  unfold lacunaryB
  positivity

/-- Every member of the cubic family converges. -/
theorem B10_cubic_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1)) := by
  have hs := B07_lacunary_rational_shift_summable b 3 1 1
    (fun _ : ℕ => 1) hb (by decide) (by decide)
    (by simpa using E09_constant_one_growth)
  have hdisplay : Summable (fun j : ℕ =>
      (1 : ℝ) / ((b : ℝ)^(3^j) + 1)) := by
    simpa using hs
  exact hdisplay.congr (fun j => (B10_cubic_term_eq b j).symm)

/-- Irrationality holds for every integer base b >= 2. -/
theorem B10_cubic_irrational (b : ℕ) (hb : 2 ≤ b) :
    Irrational (cubicValue b) := by
  have hi := (B07_lacunary_scaled_irrational_iff_cofinal_support b 3 1 1
    (fun _ : ℕ => 1) hb (by decide) (by decide)
    (by simpa using E09_constant_one_growth)).2 E09_constant_one_cofinal
  have hA : lacunaryA 1 (fun _ : ℕ => 1) = (fun _ : ℕ => 1) := by
    funext j
    simp [lacunaryA]
  rw [hA] at hi
  unfold cubicValue
  exact hi

theorem B10_cubic_displayed_irrational (b : ℕ) (hb : 2 ≤ b) :
    Irrational (∑' j : ℕ, (1 : ℝ) / ((b : ℝ)^(3^j) + 1)) := by
  rw [← B10_cubic_value_eq b]
  exact B10_cubic_irrational b hb

end IrrationalityOperator.Intermediate
