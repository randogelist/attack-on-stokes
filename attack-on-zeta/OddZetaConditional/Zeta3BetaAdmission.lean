import OddZetaConditional.Zeta3BetaOptimizer
import OddZetaConditional.Zeta3BetaMinimum
import OddZetaConditional.Zeta3AnalyticAdmission

/-!
# Explicit beta optimizers supply the all-order analytic admission

At positive determinant order n, the lower certificate uses the beta
optimizer in dimension n+1 and the upper test uses the optimizer in
dimension n. The finite completion gives the lower dual matrix and the
exact upper test energy. The actual moment-series comparisons then give
the strict two-sided error interval for the unchanged determinant roots.

The final irrationality receiver has only the explicit arithmetic
cofinality input. This module does not prove that input or claim an
unconditional irrationality result.

PREPARED_SOURCE: static preparation only; native acceptance of this new
integration module is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3BetaAdmission

open scoped BigOperators Matrix
open Zeta3CauchyComparison Zeta3MomentSeries Zeta3BetaMinimum
open Zeta3AnalyticAdmission
open Zeta3DualCertificate (lowerDen upperDen)

private theorem lowerDen_cast (n : ℕ) :
    (lowerDen n : ℝ) = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2 := by
  simp only [lowerDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]

private theorem upperDen_cast (n : ℕ) :
    (upperDen n : ℝ) = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  simp only [upperDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private theorem upperDen_succ (m : ℕ) : upperDen (m + 1) = lowerDen m := by
  simp [upperDen, lowerDen, Nat.add_assoc]

/-- Consecutive explicit beta optimizers supply both finite certificates. -/
theorem beta_admission_succ (m : ℕ) :
    BetaAdmission (m + 1) (1 / (lowerDen (m + 1) : ℝ))
      (1 / (upperDen (m + 1) : ℝ)) := by
  obtain ⟨dL, hdL, hBL⟩ := Zeta3BetaOptimizer.beta_optimizer_exists (m + 1)
  obtain ⟨dU, hdU, hBU⟩ := Zeta3BetaOptimizer.beta_optimizer_exists m
  refine ⟨?_, dU, hdU, ?_⟩
  · simpa only [lowerDen_cast] using
      beta_dual_slack_posSemidef (m + 1) _ dL hdL hBL
  · have he := beta_energy_eq m _ dU hdU hBU
    simpa only [upperDen_succ, lowerDen_cast] using he.le

/-- The finite beta admission now has a constructed witness at every
positive order; it is no longer an extra hypothesis of this module. -/
theorem allOrderBetaAdmission : AllOrderBetaAdmission := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
      simpa only [Nat.succ_eq_add_one] using beta_admission_succ m

/-- The actual determinant and actual zeta value satisfy the strict
all-order enclosure, using the constructed finite beta certificates. -/
theorem strictDeterminantEnclosure :
    Zeta3DualCertificate.StrictDeterminantEnclosure :=
  strictEnclosure_of_betaAdmission allOrderBetaAdmission

/-- The same error interval, with the two rational denominators displayed. -/
theorem zeta3_error_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) <
        oddZeta 1 - (determinantRoot 3 n : ℝ) ∧
      oddZeta 1 - (determinantRoot 3 n : ℝ) <
        1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  have h := strict_error_of_beta_admission n
    (1 / (lowerDen n : ℝ)) (1 / (upperDen n : ℝ))
    (allOrderBetaAdmission n hn)
  simpa only [lowerDen_cast, upperDen_cast, Zeta3MomentQuadratic.root] using h

/-- The admitted interval gives an actual positive-definite lower matrix
and the canonical negative direction at the upper endpoint. -/
theorem zeta3_matrix_interval (n : ℕ) (hn : 1 ≤ n) :
    (Zeta3MomentQuadratic.momentMatrix n
      (oddZeta 1 - 1 / (lowerDen n : ℝ))).PosDef ∧
      Zeta3MomentQuadratic.energy (oddZeta 1 - 1 / (upperDen n : ℝ))
        (Zeta3MomentQuadratic.coefficients n) < 0 :=
  matrix_interval_of_beta_admission n
    (1 / (lowerDen n : ℝ)) (1 / (upperDen n : ℝ))
    (allOrderBetaAdmission n hn)

/-- Only cofinal success of the actual shifted integer checker remains
an input to this receiver. That arithmetic statement is not proved here. -/
theorem ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
    (G : Zeta3DualCertificate.CofinalShiftedCertificate) :
    Irrational (oddZeta 1) :=
  Zeta3DualCertificate.ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
    strictDeterminantEnclosure G

end AttackOnZeta.Zeta3BetaAdmission
