-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
module

public import BitwiseAP.Coupling.Parameters
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Total charge for successive count gaps. -/

namespace BitwiseAP.Fuse.Linear

open Finset

private theorem prefix_val (k : ℕ) :
    (∑ i ∈ range k, padicValNat 2 (i + 1)) = padicValNat 2 k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), Nat.add_comm]

/-- A complete descent through gaps k down to 1 costs at most 6k. -/
public theorem fee_sum (k : ℕ) : (∑ i ∈ range k, (fee (i + 1) + 1)) ≤ 6 * k := by
  simp only [fee, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, prefix_val]
  have := padicValNat_factorial_le 2 k
  omega

end BitwiseAP.Fuse.Linear
