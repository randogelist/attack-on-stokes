import KTheta6N.Spine.S2Shifted

/-!
Candidate proof of the shifted denominator identity.  This file has not
been compiled: it requires verification with the pinned Lean/Mathlib build.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.SmallStep3.Shifted

noncomputable section

/-- Products of the symmetric factors are two descending factorials. -/
theorem symmetric_product (k x : ℕ) (hx : k < x) :
    (∏ j ∈ Icc 1 k, (((x : ℚ) - j) * ((x : ℚ) + j))) =
      (((x - 1).descFactorial k : ℕ) : ℚ) *
        (((x + k).descFactorial k : ℕ) : ℚ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hkx : k < x := by omega
    have hi : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hi, Finset.prod_insert hnot, ih x hkx]
    have h1 : 1 ≤ x := by omega
    have hk : k ≤ x - 1 := by omega
    have hc : (((x - 1 - k : ℕ) : ℚ)) = (x : ℚ) - ((k + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hk, Nat.cast_sub h1]
      push_cast
      ring
    rw [Nat.descFactorial_succ]
    have hadd : x + (k + 1) = (x + k) + 1 := by omega
    rw [hadd, Nat.succ_descFactorial_succ]
    push_cast
    rw [hc]
    push_cast
    ring

/-- The signed-pole denominator at a natural point beyond all its poles. -/
theorem piPl_eval_of_lt (k x : ℕ) (hx : k < x) :
    (Apery.piPl (Apery.PlK k)).eval (x : ℚ) =
      ((k.factorial : ℚ)^2) * (((x - 1).choose k : ℕ) : ℚ) *
        (((x + k).choose k : ℕ) : ℚ) := by
  have hproduct : (Apery.piPl (Apery.PlK k)).eval (x : ℚ) =
      ∏ j ∈ Icc 1 k, (((x : ℚ) - j) * ((x : ℚ) + j)) := by
    unfold Apery.piPl
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Apery.prod_PlK]
    simp only [Int.cast_natCast, Int.cast_neg, sub_neg_eq_add]
  rw [hproduct, symmetric_product k x hx]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

/-- Candidate discharge of the shifted-denominator premise. -/
theorem shiftedDenominatorIdentity (n m : ℕ) :
    SmallStep2.Shifted.ShiftedDenominatorIdentity n m := by
  unfold SmallStep2.Shifted.ShiftedDenominatorIdentity
  apply piPl_eval_of_lt
  simp only [SmallStep2.Shifted.shiftedNode]
  omega

end
end KTheta.SmallStep3.Shifted
