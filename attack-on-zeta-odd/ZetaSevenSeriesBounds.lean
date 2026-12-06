import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# A small rational enclosure for the real zeta-seven series

Candidate prepared by static inspection against Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`.
This file has not been compiled or kernel-checked in the assistant workspace.

The only infinite-series estimate is the elementary comparison
`n ^ (-7) <= 6 ^ (-5) * n ^ (-2)` for `n >= 6`, followed by the
finite inverse-square bound from `Mathlib.Analysis.PSeries`.

The resulting enclosure is finite denominator exclusion data. It does not
assert irrationality of zeta seven.
-/

namespace ZetaSevenSeriesBounds

open Finset
open scoped BigOperators

noncomputable def reciprocal (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ (7 : ℕ)

noncomputable def z7Real : ℝ :=
  ∑' n : ℕ, reciprocal n

lemma reciprocal_nonneg (n : ℕ) : 0 ≤ reciprocal n := by
  unfold reciprocal
  positivity

lemma summable_reciprocal : Summable reciprocal := by
  unfold reciprocal
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (7 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hinj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b hab
    change a + 1 = b + 1 at hab
    omega
  have hs := h.comp_injective (i := fun n : ℕ => n + 1) hinj
  change Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (7 : ℕ)) at hs
  simpa only [Nat.cast_add, Nat.cast_one] using hs

private lemma inverse_square_tail_partial_le (N : ℕ) :
    (∑ i ∈ range N, (((i : ℝ) + 6) ^ 2)⁻¹) ≤ (1 : ℝ) / 5 := by
  have hreindex :
      (∑ i ∈ range N, (((i : ℝ) + 6) ^ 2)⁻¹) =
        ∑ j ∈ Ioc 5 (N + 5), ((j : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_bij (fun i _ => i + 6) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at hi
      simp only [mem_Ioc]
      omega
    · intro i hi j hj hij
      omega
    · intro j hj
      simp only [mem_Ioc] at hj
      refine ⟨j - 6, ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro i hi
      simp only [Nat.cast_add, Nat.cast_ofNat]
  calc
    (∑ i ∈ range N, (((i : ℝ) + 6) ^ 2)⁻¹) =
        ∑ j ∈ Ioc 5 (N + 5), ((j : ℝ) ^ 2)⁻¹ := hreindex
    _ ≤ (5 : ℝ)⁻¹ - ((N + 5 : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 5) (n := N + 5)
        (by norm_num) (by omega)
    _ ≤ (5 : ℝ)⁻¹ := sub_le_self _ (by positivity)
    _ = (1 : ℝ) / 5 := by norm_num

private lemma reciprocal_tail_comparison (n : ℕ) :
    reciprocal (n + 5) ≤
      ((1 : ℝ) / 6 ^ 5) * (((n : ℝ) + 6) ^ 2)⁻¹ := by
  have hbase : (6 : ℝ) ≤ (n : ℝ) + 6 :=
    le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpow : (6 : ℝ) ^ 5 ≤ ((n : ℝ) + 6) ^ 5 := by
    gcongr
  have hden :
      (6 : ℝ) ^ 5 * ((n : ℝ) + 6) ^ 2 ≤ ((n : ℝ) + 6) ^ 7 := by
    calc
      (6 : ℝ) ^ 5 * ((n : ℝ) + 6) ^ 2 ≤
          ((n : ℝ) + 6) ^ 5 * ((n : ℝ) + 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = ((n : ℝ) + 6) ^ 7 := by ring
  have heq : reciprocal (n + 5) = 1 / ((n : ℝ) + 6) ^ 7 := by
    norm_num [reciprocal, Nat.cast_add, add_assoc]
  calc
    reciprocal (n + 5) = 1 / ((n : ℝ) + 6) ^ 7 := heq
    _ ≤ 1 / ((6 : ℝ) ^ 5 * ((n : ℝ) + 6) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden
    _ = ((1 : ℝ) / 6 ^ 5) * (((n : ℝ) + 6) ^ 2)⁻¹ := by
      simp only [one_div, mul_inv]

lemma tail_after_five_le :
    (∑' n : ℕ, reciprocal (n + 5)) ≤ (1 : ℝ) / 38880 := by
  have htail : Summable (fun n : ℕ => reciprocal (n + 5)) :=
    (summable_nat_add_iff 5).2 summable_reciprocal
  apply htail.tsum_le_of_sum_range_le
  intro N
  calc
    (∑ i ∈ range N, reciprocal (i + 5)) ≤
        ∑ i ∈ range N, ((1 : ℝ) / 6 ^ 5) * (((i : ℝ) + 6) ^ 2)⁻¹ :=
      Finset.sum_le_sum (fun i _ => reciprocal_tail_comparison i)
    _ = ((1 : ℝ) / 6 ^ 5) *
        (∑ i ∈ range N, (((i : ℝ) + 6) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
    _ ≤ ((1 : ℝ) / 6 ^ 5) * (1 / 5) :=
      mul_le_mul_of_nonneg_left (inverse_square_tail_partial_le N) (by positivity)
    _ = (1 : ℝ) / 38880 := by norm_num

theorem z7Real_bounds :
    (121 : ℝ) / 120 < z7Real ∧ z7Real < (120 : ℝ) / 119 := by
  have hfinite_lower :
      (121 : ℝ) / 120 < ∑ n ∈ range 5, reciprocal n := by
    norm_num [reciprocal, Finset.sum_range_succ]
  have hfinite_upper :
      (∑ n ∈ range 5, reciprocal n) + (1 : ℝ) / 38880 < (120 : ℝ) / 119 := by
    norm_num [reciprocal, Finset.sum_range_succ]
  have hsplit :
      (∑ n ∈ range 5, reciprocal n) + (∑' n : ℕ, reciprocal (n + 5)) =
        z7Real := by
    exact summable_reciprocal.sum_add_tsum_nat_add 5
  constructor
  · calc
      (121 : ℝ) / 120 < ∑ n ∈ range 5, reciprocal n := hfinite_lower
      _ ≤ z7Real := by
        exact Summable.sum_le_tsum (range 5)
          (fun n _ => reciprocal_nonneg n) summable_reciprocal
  · calc
      z7Real = (∑ n ∈ range 5, reciprocal n) +
          (∑' n : ℕ, reciprocal (n + 5)) := hsplit.symm
      _ ≤ (∑ n ∈ range 5, reciprocal n) + (1 : ℝ) / 38880 :=
        add_le_add (le_refl _) tail_after_five_le
      _ < (120 : ℝ) / 119 := hfinite_upper

end ZetaSevenSeriesBounds
