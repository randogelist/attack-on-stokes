import OddZetaConditional.Zeta3Native.FiniteArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Native finite prime-power budgets control the Beukers denominator

The logarithmic identity is supplied by the finite arithmetic proof in this
package. The input is the literal Mangoldt sum, and the denominator is the
finite LCM defined in FiniteDenominator. No Chebyshev or PNT provider is imported.
-/

open Filter

namespace Zeta3Native.NativeLCMArithmetic

/-- A literal finite prime-power budget controls each natural power of the LCM. -/
theorem denominator_pow_le_pow_of_psi_budget
    (n k : ℕ) {a c : ℝ} (ha : 0 < a)
    (hbudget : (k : ℝ) * c ≤ Real.log a)
    (hpsi : FiniteArithmetic.psi (n : ℝ) ≤ c * (n : ℝ)) :
    (denominator n : ℝ) ^ k ≤ a ^ n := by
  have hd : 0 < (denominator n : ℝ) :=
    Nat.cast_pos.mpr (denominator_pos n)
  apply (Real.log_le_log_iff (pow_pos hd k) (pow_pos ha n)).mp
  simp only [Real.log_pow, FiniteArithmetic.log_denominator_eq_psi]
  calc
    (k : ℝ) * FiniteArithmetic.psi (n : ℝ)
        ≤ (k : ℝ) * (c * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpsi (Nat.cast_nonneg k)
    _ = ((k : ℝ) * c) * (n : ℝ) := by ring
    _ ≤ Real.log a * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n)
    _ = (n : ℝ) * Real.log a := by ring

/-- The cubic instance used by the retained integer linear forms. -/
theorem denominator_cube_le_pow_of_psi_budget
    (n : ℕ) {a c : ℝ} (ha : 0 < a)
    (hbudget : 3 * c ≤ Real.log a)
    (hpsi : FiniteArithmetic.psi (n : ℝ) ≤ c * (n : ℝ)) :
    (denominator n : ℝ) ^ 3 ≤ a ^ n :=
  denominator_pow_le_pow_of_psi_budget n 3 ha
    (by simpa only [Nat.cast_ofNat] using hbudget) hpsi

/-- Eventual finite-sum budgets supply eventual denominator bounds. -/
theorem eventually_denominator_cube_le_pow_of_psi_budget
    {a c : ℝ} (ha : 0 < a) (hbudget : 3 * c ≤ Real.log a)
    (hpsi : ∀ᶠ n : ℕ in atTop,
      FiniteArithmetic.psi (n : ℝ) ≤ c * (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, (denominator n : ℝ) ^ 3 ≤ a ^ n :=
  hpsi.mono fun n hn ↦ denominator_cube_le_pow_of_psi_budget n ha hbudget hn

end Zeta3Native.NativeLCMArithmetic
