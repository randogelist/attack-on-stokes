import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Ring

/-!
# Trivial zeros on the two sampling grids

The even grid kills the reflected factor. The odd grid kills the positive
factor once its translated argument is a strictly negative even integer.
-/

open Filter

namespace OZDI.FixedPair

theorem neg_samples (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      riemannZeta (-(2 * (k : ℂ)) + -(2 * (m : ℂ))) / (-(2 * (m : ℂ))) = 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hz : riemannZeta (-(2 * (k : ℂ)) + -(2 * (m : ℂ))) = 0 := by
    refine (congrArg riemannZeta ?_).trans
      (riemannZeta_neg_two_mul_nat_add_one (k + m - 1))
    have hkm : 1 ≤ k + m := by omega
    rw [Nat.cast_sub hkm]
    push_cast
    ring
  rw [hz, zero_div]

theorem odd_samples (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      riemannZeta (2 * (k : ℂ) + 1 - (2 * (m : ℂ) + 1)) = 0 := by
  filter_upwards [eventually_gt_atTop k] with m hm
  refine (congrArg riemannZeta ?_).trans
    (riemannZeta_neg_two_mul_nat_add_one (m - k - 1))
  have hmk : 1 ≤ m - k := Nat.sub_pos_of_lt hm
  rw [Nat.cast_sub hmk, Nat.cast_sub hm.le]
  push_cast
  ring

end OZDI.FixedPair
