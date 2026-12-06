import Intermediate.FrontierMobius
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Quantitative integer-witness adapters for the frontier.
Prepared source candidate only. No native build result is asserted here. -/

namespace IrrationalityOperator.Intermediate

/-- A positive quadratic residual bound supplies the existing small-form API.
The bound is an arithmetic estimate, not an irrationality hypothesis. -/
theorem FW_quadratic_small_forms (x : ℝ) (p q : ℕ → ℤ) (K : ℝ)
    (hpos : ∀ n : ℕ, 0 < (q n : ℝ) * x - (p n : ℝ))
    (hbound : ∀ n : ℕ,
      (q n : ℝ) * x - (p n : ℝ) ≤ K / ((n : ℝ) + 2)^2) :
    SmallIntegerForms x := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (K / ε)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnquad : (n : ℝ) < ((n : ℝ) + 2)^2 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hK : K < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hquad : K < ε * ((n : ℝ) + 2)^2 := by
    have hm := mul_lt_mul_of_pos_left hnquad hε
    nlinarith only [hK, hm]
  have hden : 0 < ((n : ℝ) + 2)^2 := by positivity
  refine ⟨p n, q n, hpos n, ?_⟩
  exact (hbound n).trans_lt ((div_lt_iff₀ hden).2 hquad)

theorem FW_quadratic_irrational (x : ℝ) (p q : ℕ → ℤ) (K : ℝ)
    (hpos : ∀ n : ℕ, 0 < (q n : ℝ) * x - (p n : ℝ))
    (hbound : ∀ n : ℕ,
      (q n : ℝ) * x - (p n : ℝ) ≤ K / ((n : ℝ) + 2)^2) :
    Irrational x := by
  exact E01_integer_form_soundness x
    (FW_quadratic_small_forms x p q K hpos hbound)

/-- Every nondegenerate integer Mobius image retains irrationality once
the positive quantitative stream has been established. -/
theorem FW_quadratic_mobius_irrational
    (a b c d : ℤ) (x : ℝ) (p q : ℕ → ℤ) (K : ℝ)
    (hdet : a * d - b * c ≠ 0)
    (hpos : ∀ n : ℕ, 0 < (q n : ℝ) * x - (p n : ℝ))
    (hbound : ∀ n : ℕ,
      (q n : ℝ) * x - (p n : ℝ) ≤ K / ((n : ℝ) + 2)^2) :
    Irrational (frontierMobius a b c d x) := by
  exact FM_irrational_of_det a b c d x
    (FW_quadratic_small_forms x p q K hpos hbound) hdet

/-- A single nonzero absolute integer form below 1/m excludes all
numerators with the designated positive integer denominator m. -/
theorem FW_finite_denominator_exclusion (x : ℝ) (p q u m : ℤ)
    (hm : 0 < m)
    (hpos : 0 < |(q : ℝ) * x - (p : ℝ)|)
    (hsmall : |(q : ℝ) * x - (p : ℝ)| < 1 / (m : ℝ)) :
    x ≠ (u : ℝ) / (m : ℝ) := by
  intro hx
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hid : ((q * u - m * p : ℤ) : ℝ) =
      (m : ℝ) * ((q : ℝ) * x - (p : ℝ)) := by
    simp only [Int.cast_sub, Int.cast_mul]
    rw [hx]
    field_simp [ne_of_gt hmR]
    <;> ring
  have habs : |((q * u - m * p : ℤ) : ℝ)| =
      (m : ℝ) * |(q : ℝ) * x - (p : ℝ)| := by
    rw [hid, abs_mul, abs_of_pos hmR]
  have hpositive : (0 : ℝ) < |((q * u - m * p : ℤ) : ℝ)| := by
    rw [habs]
    exact mul_pos hmR hpos
  have hless : |((q * u - m * p : ℤ) : ℝ)| < (1 : ℝ) := by
    rw [habs]
    simpa only [mul_comm] using (lt_div_iff₀ hmR).mp hsmall
  have hpositiveZ : (0 : ℤ) < |q * u - m * p| := by
    exact_mod_cast hpositive
  have hlessZ : |q * u - m * p| < (1 : ℤ) := by
    exact_mod_cast hless
  omega

end IrrationalityOperator.Intermediate

