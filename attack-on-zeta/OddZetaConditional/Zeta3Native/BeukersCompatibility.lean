import OddZetaConditional.Zeta3Native.BeukersSource.Denominator
import OddZetaConditional.Zeta3Native.FiniteArithmetic
import Mathlib.NumberTheory.Chebyshev

/-!
# Legacy finite-arithmetic compatibility

This separate adapter retains the exact Mathlib `Nat.lcmUpto` identification.
It also identifies the native finite Mangoldt sum with Mathlib's Chebyshev psi.
The selected Beukers source and receiver use finite arithmetic directly.
-/

namespace Zeta3Beukers

/-- The retained denominator is definitionally Mathlib's native `Nat.lcmUpto`. -/
theorem denominator_eq_lcmUpto (n : ℕ) :
    d (Finset.Icc 1 n) = Nat.lcmUpto n := rfl

end Zeta3Beukers

namespace Zeta3Native

theorem denominator_eq_mathlib (n : ℕ) : denominator n = Nat.lcmUpto n := rfl

theorem FiniteArithmetic.psi_eq_chebyshev (x : ℝ) :
    FiniteArithmetic.psi x = Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  rfl

end Zeta3Native
