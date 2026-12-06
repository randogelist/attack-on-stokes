import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite least-common-multiple denominator

The Beukers denominator is defined directly by the finite LCM of the integers
from one to `n`. This elementary interface imports no Chebyshev function or
prime-counting estimate.
-/

namespace Zeta3Native

/-- The least common multiple of the integers from one to `n`. -/
def denominator (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

theorem denominator_pos (n : ℕ) : 0 < denominator n := by
  apply Nat.pos_of_ne_zero
  simp [denominator]

end Zeta3Native
