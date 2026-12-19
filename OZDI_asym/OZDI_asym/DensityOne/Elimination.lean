import OZDI_asym.Spine.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic

/-!
# A finite coefficient estimate for the translated jet tests

The frequency index l denotes the integer l + 1. In a block with start B,
scale each observed value by (n + 1)^(2B) before applying the weights.
The row space calculation supplies the weights. This module handles the
finite sums and their errors once the expansion has been split at n.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- Data for a single frequency n. The vectors v are common to all tests.
The rows and the observed polynomials can vary with the site i. -/
structure Isolation (ι : Type) (n : ℕ) where
  rows : Finset ι
  components : Finset ℕ
  v : ℕ → ℕ → ℂ
  row : ι → ℕ → ℕ → ℂ
  z : ι → ℂ
  w : ℕ → ℂ
  evaluation : ι → ℂ
  remainder : ι → ℂ
  weightCap : ℝ
  evalCap : ℝ
  tailCap : ℝ
  expand : ∀ i ∈ rows, evaluation i =
    (∑ l ∈ Finset.range (n + 1), ∑ j ∈ components, row i l j * v l j) + remainder i
  extract : ∀ l ∈ Finset.range (n + 1), ∀ j ∈ components,
    (∑ i ∈ rows, z i * row i l j) = if l = n then w j else 0
  weight_bound : (∑ i ∈ rows, ‖z i‖) ≤ weightCap
  eval_bound : ∀ i ∈ rows, ‖evaluation i‖ ≤ evalCap
  tail_bound : ∀ i ∈ rows, ‖remainder i‖ ≤ tailCap
  eval_nonneg : 0 ≤ evalCap
  tail_nonneg : 0 ≤ tailCap

namespace Isolation

variable {ι : Type} {n : ℕ} (s : Isolation ι n)

/-- Pair the common row with the coefficient at the selected frequency. -/
def target : ℂ := ∑ j ∈ s.components, s.w j * s.v n j

/-- Earlier frequencies disappear after summation over the sites. -/
theorem weighted :
    (∑ i ∈ s.rows, s.z i * (s.evaluation i - s.remainder i)) = s.target := by
  have hn : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  calc
    _ = ∑ i ∈ s.rows, ∑ l ∈ Finset.range (n + 1), ∑ j ∈ s.components,
        s.z i * (s.row i l j * s.v l j) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [s.expand i hi, add_sub_cancel_right]
      simp only [Finset.mul_sum]
    _ = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ s.components,
        (∑ i ∈ s.rows, s.z i * s.row i l j) * s.v l j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]
    _ = s.target := by
      rw [Finset.sum_eq_single_of_mem n hn]
      · unfold target
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [s.extract n hn j hj, if_pos rfl]
      · intro l hl hne
        refine Finset.sum_eq_zero ?_
        intro j hj
        rw [s.extract l hl j hj, if_neg hne, zero_mul]

/-- The two sources of error share the same sum of absolute weights. -/
theorem bound : ‖s.target‖ ≤ s.weightCap * (s.evalCap + s.tailCap) := by
  rw [← s.weighted]
  calc
    _ ≤ ∑ i ∈ s.rows, ‖s.z i * (s.evaluation i - s.remainder i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s.rows, ‖s.z i‖ * (s.evalCap + s.tailCap) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (s.eval_bound i hi) (s.tail_bound i hi)))
        (norm_nonneg _)
    _ = (∑ i ∈ s.rows, ‖s.z i‖) * (s.evalCap + s.tailCap) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ s.weightCap * (s.evalCap + s.tailCap) :=
      mul_le_mul_of_nonneg_right s.weight_bound (add_nonneg s.eval_nonneg s.tail_nonneg)

/-- A strict coefficient lower bound rules out this block of observations. -/
theorem impossible (gap : s.weightCap * (s.evalCap + s.tailCap) < ‖s.target‖) :
    False :=
  (not_lt_of_ge s.bound) gap

end Isolation

end Secondgen.Admission.OZDIAsym.DensityOne

end
