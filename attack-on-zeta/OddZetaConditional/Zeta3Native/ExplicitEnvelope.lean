import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An explicit square-root error envelope

This module is generic in a real-valued arithmetic statistic. A shifted
logarithmic square times `sqrt x` eventually fits any positive relative error
budget. The proof uses the cubic Taylor term of the exponential and supplies
the explicit threshold `exp (max 1 (max L (192 * C / ε)))`.

There is no Chebyshev import, logarithmic little-o theorem, or project axiom.
The threshold is a sufficient bound; no claim of numerical sharpness is made.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace Zeta3Native.ExplicitEnvelope

/-- A square-root error estimate with constants independent of the argument. -/
def SquareRootErrorBound (f : ℝ → ℝ) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
    ∀ x : ℝ, 1 < x →
      |f x - x| ≤ C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ)

/--
The raw error fits the relative budget once the logarithm dominates the shift
and satisfies `192 * C ≤ ε * log x`. The constant 192 is `4 * 2^3 * 3!`.
-/
theorem abs_sub_le_of_log_threshold {f : ℝ → ℝ}
    (L C ε x : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hx : 1 < x) (hlog : L ≤ Real.log x)
    (hbudget : 192 * C ≤ ε * Real.log x)
    (hbound : |f x - x| ≤ C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ)) :
    |f x - x| ≤ ε * x := by
  have hxpos : 0 < x := lt_trans (by norm_num) hx
  have hlognonneg : 0 ≤ Real.log x := hL.trans hlog
  have hshift : (L + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlog hL,
      mul_le_mul_of_nonneg_right hlog hlognonneg]
  have hcubic : (Real.log x) ^ 3 / 48 ≤ x ^ (1 / 2 : ℝ) := by
    calc
      (Real.log x) ^ 3 / 48 =
          (Real.log x / 2) ^ 3 / (Nat.factorial 3 : ℝ) := by
        norm_num [Nat.factorial] <;> ring
      _ ≤ Real.exp (Real.log x / 2) :=
        Real.pow_div_factorial_le_exp (x := Real.log x / 2)
          (div_nonneg hlognonneg (by norm_num)) 3
      _ = x ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos]
        congr 1 <;> ring
  have hscaled :
      (4 * C) * (Real.log x) ^ 2 ≤ ε * ((Real.log x) ^ 3 / 48) := by
    have hmul := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (Real.log x))
    nlinarith only [hmul]
  have hsmall : (4 * C) * (Real.log x) ^ 2 ≤ ε * x ^ (1 / 2 : ℝ) :=
    hscaled.trans (mul_le_mul_of_nonneg_left hcubic hε)
  have hsqrt : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
  calc
    |f x - x| ≤ C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ) := hbound
    _ ≤ C * (4 * (Real.log x) ^ 2) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hC) hsqrt
    _ = ((4 * C) * (Real.log x) ^ 2) * x ^ (1 / 2 : ℝ) := by ring
    _ ≤ (ε * x ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsmall hsqrt
    _ = ε * x := by
      rw [mul_assoc, ← Real.rpow_add hxpos]
      norm_num

/-- An explicit sufficient threshold in terms of the raw constants. -/
theorem abs_sub_le_of_exp_threshold {f : ℝ → ℝ}
    (L C ε x : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hε : 0 < ε)
    (hbound : ∀ y : ℝ, 1 < y →
      |f y - y| ≤ C * (L + Real.log y) ^ 2 * y ^ (1 / 2 : ℝ))
    (hx : Real.exp (max 1 (max L (192 * C / ε))) ≤ x) :
    |f x - x| ≤ ε * x := by
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hthreshold : max 1 (max L (192 * C / ε)) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).2 hx
  have hlogone : (1 : ℝ) ≤ Real.log x :=
    (le_max_left _ _).trans hthreshold
  have hxone : 1 < x :=
    (Real.log_pos_iff hxpos.le).1 (lt_of_lt_of_le (by norm_num) hlogone)
  have hinner : max L (192 * C / ε) ≤ Real.log x :=
    (le_max_right _ _).trans hthreshold
  have hlog : L ≤ Real.log x := (le_max_left _ _).trans hinner
  have hdiv : 192 * C / ε ≤ Real.log x := (le_max_right _ _).trans hinner
  have hbudget : 192 * C ≤ ε * Real.log x := by
    calc
      192 * C ≤ Real.log x * ε := (div_le_iff₀ hε).1 hdiv
      _ = ε * Real.log x := mul_comm _ _
  exact abs_sub_le_of_log_threshold L C ε x hL hC hε.le
    hxone hlog hbudget (hbound x hxone)

/-- Every positive relative error budget is attained beyond the explicit threshold. -/
theorem eventually_abs_sub_le_of_squareRootErrorBound {f : ℝ → ℝ}
    (h : SquareRootErrorBound f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |f x - x| ≤ ε * x := by
  rcases h with ⟨L, C, hL, hC, hbound⟩
  refine Filter.eventually_atTop.mpr
    ⟨Real.exp (max 1 (max L (192 * C / ε))), ?_⟩
  intro x hx
  exact abs_sub_le_of_exp_threshold L C ε x hL hC hε hbound hx

/-- The one-sided estimate used by exponential denominator budgets. -/
theorem eventually_le_linear_of_squareRootErrorBound {f : ℝ → ℝ}
    (h : SquareRootErrorBound f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, f x ≤ (1 + ε) * x := by
  filter_upwards [eventually_abs_sub_le_of_squareRootErrorBound h ε hε] with x hx
  have hsub : f x - x ≤ ε * x := (le_abs_self (f x - x)).trans hx
  calc
    f x = (f x - x) + x := by ring
    _ ≤ ε * x + x := by
      simpa only [add_comm] using (add_le_add_right hsub x)
    _ = (1 + ε) * x := by ring

end Zeta3Native.ExplicitEnvelope
