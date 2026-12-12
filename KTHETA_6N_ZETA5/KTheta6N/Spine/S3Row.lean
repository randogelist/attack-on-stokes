import KTheta6N.Spine.S2Values
import KTheta6N.Spine.P10Small

/-!
Candidate progress on the nonzero-row binomial identity. The conversion to
natural binomial coefficients and the lower-index case are stated separately.
This file has not been compiled or audited locally.
-/

open Polynomial

noncomputable section
namespace KTheta.SmallStep3.Row

/-- Express the two polynomial binomial values as natural binomial coefficients. -/
theorem rowBinomial_iff_choose (i a : ℕ) (hi : 0 < i) :
    SmallStep2.Values.RowBinomial i a ↔
      (Phase3Small.q i).eval (-(a : ℚ)^2) =
        ((i+a).choose (2*i) : ℚ) + ((i+a-1).choose (2*i) : ℚ) := by
  have hsum : 1 ≤ i+a := by omega
  have hcast1 : (((i : ℤ) + (a : ℤ) : ℤ) : ℚ) = ((i+a : ℕ) : ℚ) := by
    push_cast
    ring
  have hcast2 : (((i : ℤ) + (a : ℤ) - 1 : ℤ) : ℚ) =
      ((i+a-1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hsum]
    push_cast
    ring
  unfold SmallStep2.Values.RowBinomial
  rw [hcast1, hcast2, Apery.bin_eval_nat, Apery.bin_eval_nat]

/-- The row identity holds when the index lies strictly below the row index:
both the row and the two binomial terms then vanish. -/
theorem rowBinomial_of_lt (i a : ℕ) (hi : 0 < i) (ha : a < i) :
    SmallStep2.Values.RowBinomial i a := by
  apply (rowBinomial_iff_choose i a hi).2
  have hzero : (Phase3Small.q i).eval (-(a : ℚ)^2) = 0 := by
    by_cases ha0 : a = 0
    · subst a
      have hi0 : i ≠ 0 := by omega
      simp [Phase3Small.q, Phase3Small.monicRow, hi0]
    · have hz := Phase10Small.monicRow_eval_node_zero i a (by omega) ha
      simp [Phase3Small.q, hz]
  have h1 : i+a < 2*i := by omega
  have h2 : i+a-1 < 2*i := by omega
  rw [hzero, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
  norm_num

end KTheta.SmallStep3.Row
