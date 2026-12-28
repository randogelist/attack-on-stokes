import AlgebraicNormality.Spine.Selection
import AlgebraicNormality.Spine.Tails
import AlgebraicNormality.Spine.Convergence

/-!
# Algebraic normality from vanishing simultaneous disjoint copies

Only the last theorem specializes to algebraic irrationals. The premise
WX01 is the arithmetic statement (66) in AlgebraicNormality_B-TIER r4.
-/
namespace AlgebraicNormality

open NormalNumber Analytic
set_option autoImplicit false

theorem normal_of_digit_repetition {x : ℝ} {b E : ℕ} {hb : 2 ≤ b}
    (h : Repetition hb x E) : IsNormalInBase b x :=
  normal_of_trimmed (trimmed_of_repetition h)

theorem repetition_of_simultaneous_returns {x : ℝ} {b : ℕ} {hb : 2 ≤ b}
    (h : VanishingCopies hb x) : ∃ E, Repetition hb x E :=
  repetition_of_trimmed (trimmed_of_copies h)

theorem normal_of_simultaneous_returns {x : ℝ} {b : ℕ} {hb : 2 ≤ b}
    (h : VanishingCopies hb x) : IsNormalInBase b x :=
  normal_of_trimmed (trimmed_of_copies h)

/-- The only required input is the vanishing proportion in (66). -/
theorem irrational_algebraic_absolutely_normal_of_WX01 (h : WX01) :
    ∀ x : ℝ, IsIrrationalAlgebraic x → IsAbsolutelyNormal x := by
  intro x hx b hb
  exact normal_of_simultaneous_returns (h x hx b hb)

end AlgebraicNormality
