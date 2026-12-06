import OddZetaConditional.Zeta3MomentSeries
import OddZetaConditional.Zeta3DualAdmission
import OddZetaConditional.Zeta3DualCertificate
import OddZetaConditional.Zeta3FiniteProgress

/-!
# Transfer finite beta admission to the actual zeta-three error

The lower certificate is a positive-semidefinite rational beta-matrix
slack. The upper certificate is a normalized test vector for the smaller
beta matrix. The actual moment-series comparisons transfer these finite
objects to a strict error interval for the original determinant root.

The all-order beta certificate and cofinal shifted integer admission are
explicit remaining inputs. Their receiver is conditional; it is not an
unconditional irrationality proof. Prepared source, native result unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3AnalyticAdmission

open scoped BigOperators Matrix
open Zeta3MomentQuadratic Zeta3MomentSeries Zeta3CauchyComparison
open Zeta3DualCertificate (lowerDen upperDen)

/-- Positivity of the actual series already gives a strict approximation
from below at every order, independently of any quantitative beta input. -/
theorem determinantRoot_lt_zeta3 (n : ℕ) :
    (determinantRoot 3 n : ℝ) < oddZeta 1 := by
  have hM : (momentMatrix n (oddZeta 1)).PosDef := by
    rw [← actualMoment_zero_eq]
    exact actualMoment_posDef (n + 1) 0
  exact (Zeta3DualAdmission.momentMatrix_posDef_iff n (oddZeta 1)).mp hM

/-- A finite beta dual slack gives a strict lower error bound for the
actual zeta value, because the actual moment matrix strictly dominates beta. -/
theorem lower_error_of_beta_dual (n : ℕ) (L : ℝ)
    (hB : (betaMatrix (n + 1) - L • Zeta3DualAdmission.onesMatrix n).PosSemidef) :
    L < oddZeta 1 - root n := by
  have hl := Zeta3DualAdmission.normalized_lower_bound_of_posSemidef
    (betaMatrix (n + 1)) L hB (coefficients n) (coefficients_sum n)
  change L ≤ quadratic (betaMatrix (n + 1)) (coefficients n) at hl
  have ht := beta_lt_actualMoment (n + 1) (coefficients n) (coefficients_ne_zero n)
  rw [quadratic_actualMoment_zero, energy_coefficients] at ht
  exact lt_of_le_of_lt hl ht

/-- A normalized beta test vector in one smaller dimension supplies the
strict upper error bound after prefixing its coefficients with zero. -/
theorem upper_error_of_beta_test (n : ℕ) (U : ℝ) (d : Fin n → ℝ)
    (hd : (∑ i, d i) = 1) (hU : quadratic (betaMatrix n) d ≤ U) :
    oddZeta 1 - root n < U := by
  let v : Fin (n + 1) → ℝ :=
    Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 d
  have hv : (∑ i, v i) = 1 := by
    simpa [v, Fin.sum_univ_succ] using hd
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hz] at hd
  have he : energy (oddZeta 1) v = quadratic (actualMoment n 2) d := by
    rw [← quadratic_actualMoment_zero]
    exact quadratic_cons_zero n d
  calc
    oddZeta 1 - root n ≤ energy (oddZeta 1) v :=
      energy_normalized_minimum (oddZeta 1) v hv
    _ = quadratic (actualMoment n 2) d := he
    _ < quadratic (betaMatrix n) d := shiftTwo_lt_beta n d hd0
    _ ≤ U := hU

/-- Two finite certificates: a lower dual matrix and an upper primal vector.
The conditions involve beta matrices, not zeta or the unknown error. -/
def BetaAdmission (n : ℕ) (L U : ℝ) : Prop :=
  (betaMatrix (n + 1) - L • Zeta3DualAdmission.onesMatrix n).PosSemidef ∧
    ∃ d : Fin n → ℝ, (∑ i, d i) = 1 ∧ quadratic (betaMatrix n) d ≤ U

theorem strict_error_of_beta_admission (n : ℕ) (L U : ℝ)
    (H : BetaAdmission n L U) :
    L < oddZeta 1 - root n ∧ oddZeta 1 - root n < U := by
  obtain ⟨hL, d, hd, hU⟩ := H
  exact ⟨lower_error_of_beta_dual n L hL, upper_error_of_beta_test n U d hd hU⟩

theorem matrix_interval_of_beta_admission (n : ℕ) (L U : ℝ)
    (H : BetaAdmission n L U) :
    (momentMatrix n (oddZeta 1 - L)).PosDef ∧
      energy (oddZeta 1 - U) (coefficients n) < 0 :=
  (Zeta3DualAdmission.zeta3_dual_interval_iff n L U).mp
    (strict_error_of_beta_admission n L U H)

/-- Finite optimizer construction remains to be supplied at every order.
The explicit rational optimizer is derived in the accompanying paper note. -/
def AllOrderBetaAdmission : Prop :=
  ∀ n : ℕ, 1 ≤ n → BetaAdmission n (1 / (lowerDen n : ℝ)) (1 / (upperDen n : ℝ))

/-- The former analytic enclosure input is reduced to finite beta admission;
the scalar series, strict matrix comparisons, and minimum are supplied. -/
theorem strictEnclosure_of_betaAdmission (B : AllOrderBetaAdmission) :
    Zeta3DualCertificate.StrictDeterminantEnclosure := by
  intro n hn
  have h := strict_error_of_beta_admission n
    (1 / (lowerDen n : ℝ)) (1 / (upperDen n : ℝ)) (B n hn)
  change root n + 1 / (lowerDen n : ℝ) < oddZeta 1 ∧
    oddZeta 1 < root n + 1 / (upperDen n : ℝ)
  constructor <;> linarith only [h.1, h.2]

/-- The two remaining admissions are explicit and are not declared axioms. -/
def IndependentDualAdmission : Prop :=
  AllOrderBetaAdmission ∧ Zeta3DualCertificate.CofinalShiftedCertificate

theorem ZETA3_IRRATIONAL_OF_DUAL_ADMISSION (H : IndependentDualAdmission) :
    Irrational (oddZeta 1) :=
  Zeta3DualCertificate.ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
    (strictEnclosure_of_betaAdmission H.1) H.2

end AttackOnZeta.Zeta3AnalyticAdmission
