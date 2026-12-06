import ZetaSevenSeriesBounds
import Mathlib.Data.Rat.BigOperators

/-!
# Rational enclosures for the real zeta-seven series

Static candidate targeting Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`.
No local Lean, Lake, or kernel execution was used to prepare this file.

For every positive natural cutoff `N`, the first `N` terms enclose the
series with error at most `1 / (N * (N + 1)^5)`. The proof uses the finite
inverse-square estimate already imported by `ZetaSevenSeriesBounds`.

`partialSumQ` and `tailBoundQ` are rational data. The final theorem casts
their two endpoints to the real numbers; it supplies an enclosure, not an
irrationality assertion or an assertion that denominator certificates are
cofinal.
-/

namespace ZetaSevenTailEnclosure

open Finset ZetaSevenSeriesBounds
open scoped BigOperators

noncomputable def partialSum (N : ℕ) : ℝ :=
  ∑ n ∈ range N, reciprocal n

noncomputable def tailBound (N : ℕ) : ℝ :=
  1 / ((N : ℝ) * ((N : ℝ) + 1) ^ (5 : ℕ))

def partialSumQ (N : ℕ) : ℚ :=
  ∑ n ∈ range N, 1 / ((n : ℚ) + 1) ^ (7 : ℕ)

def tailBoundQ (N : ℕ) : ℚ :=
  1 / ((N : ℚ) * ((N : ℚ) + 1) ^ (5 : ℕ))

@[simp] lemma cast_partialSumQ (N : ℕ) :
    (partialSumQ N : ℝ) = partialSum N := by
  simp [partialSumQ, partialSum, reciprocal]

@[simp] lemma cast_tailBoundQ (N : ℕ) :
    (tailBoundQ N : ℝ) = tailBound N := by
  simp [tailBoundQ, tailBound]

lemma partialSumQ_succ (N : ℕ) :
    partialSumQ (N + 1) =
      partialSumQ N + 1 / ((N : ℚ) + 1) ^ (7 : ℕ) := by
  exact Finset.sum_range_succ
    (fun n : ℕ => 1 / ((n : ℚ) + 1) ^ (7 : ℕ)) N

lemma summable_tail (N : ℕ) :
    Summable (fun n : ℕ => reciprocal (n + N)) := by
  have hinj : Function.Injective (fun n : ℕ => n + N) := by
    intro a b hab
    change a + N = b + N at hab
    omega
  have hs := summable_reciprocal.comp_injective
    (i := fun n : ℕ => n + N) hinj
  change Summable (fun n : ℕ => reciprocal (n + N)) at hs
  exact hs

private lemma inverse_square_tail_partial_le (N K : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ range K, (((i + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) ≤
      (1 : ℝ) / (N : ℝ) := by
  have hreindex :
      (∑ i ∈ range K, (((i + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) =
        ∑ j ∈ Ioc N (K + N), ((j : ℝ) ^ (2 : ℕ))⁻¹ := by
    refine Finset.sum_bij (fun i _ => i + N + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at hi
      simp only [mem_Ioc]
      omega
    · intro i hi j hj hij
      omega
    · intro j hj
      simp only [mem_Ioc] at hj
      refine ⟨j - (N + 1), ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro i hi
      rfl
  calc
    (∑ i ∈ range K, (((i + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) =
        ∑ j ∈ Ioc N (K + N), ((j : ℝ) ^ (2 : ℕ))⁻¹ := hreindex
    _ ≤ (N : ℝ)⁻¹ - ((K + N : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub (α := ℝ) (k := N) (n := K + N)
        (by omega) (by omega)
    _ ≤ (N : ℝ)⁻¹ := sub_le_self _ (by positivity)
    _ = (1 : ℝ) / (N : ℝ) := by simp only [one_div]

private lemma reciprocal_tail_comparison (N n : ℕ) :
    reciprocal (n + N) ≤
      ((1 : ℝ) / ((N : ℝ) + 1) ^ (5 : ℕ)) *
        (((n + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
  have hbase : (N : ℝ) + 1 ≤ ((n + N + 1 : ℕ) : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hpow :
      ((N : ℝ) + 1) ^ (5 : ℕ) ≤
        ((n + N + 1 : ℕ) : ℝ) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hbase 5
  have hden :
      ((N : ℝ) + 1) ^ (5 : ℕ) *
          ((n + N + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        ((n + N + 1 : ℕ) : ℝ) ^ (7 : ℕ) := by
    calc
      ((N : ℝ) + 1) ^ (5 : ℕ) *
          ((n + N + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          ((n + N + 1 : ℕ) : ℝ) ^ (5 : ℕ) *
            ((n + N + 1 : ℕ) : ℝ) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = ((n + N + 1 : ℕ) : ℝ) ^ (7 : ℕ) := by ring
  have heq :
      reciprocal (n + N) =
        1 / ((n + N + 1 : ℕ) : ℝ) ^ (7 : ℕ) := by
    simp only [reciprocal, Nat.cast_add, Nat.cast_one]
  calc
    reciprocal (n + N) =
        1 / ((n + N + 1 : ℕ) : ℝ) ^ (7 : ℕ) := heq
    _ ≤ 1 / (((N : ℝ) + 1) ^ (5 : ℕ) *
        ((n + N + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    _ = ((1 : ℝ) / ((N : ℝ) + 1) ^ (5 : ℕ)) *
        (((n + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
      simp only [one_div, mul_inv]

lemma tail_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, reciprocal (n + N)) ≤ tailBound N := by
  have htail : Summable (fun n : ℕ => reciprocal (n + N)) :=
    summable_tail N
  apply htail.tsum_le_of_sum_range_le
  intro K
  calc
    (∑ i ∈ range K, reciprocal (i + N)) ≤
        ∑ i ∈ range K, ((1 : ℝ) / ((N : ℝ) + 1) ^ (5 : ℕ)) *
          (((i + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
      Finset.sum_le_sum (fun i _ => reciprocal_tail_comparison N i)
    _ = ((1 : ℝ) / ((N : ℝ) + 1) ^ (5 : ℕ)) *
        (∑ i ∈ range K, (((i + N + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
      rw [Finset.mul_sum]
    _ ≤ ((1 : ℝ) / ((N : ℝ) + 1) ^ (5 : ℕ)) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (inverse_square_tail_partial_le N K hN) (by positivity)
    _ = tailBound N := by
      simp only [tailBound, one_div, mul_inv]
      ring

lemma partialSum_le (N : ℕ) : partialSum N ≤ z7Real := by
  exact Summable.sum_le_tsum (range N)
    (fun n _ => reciprocal_nonneg n) summable_reciprocal

theorem z7Real_enclosure_real (N : ℕ) (hN : 1 ≤ N) :
    partialSum N ≤ z7Real ∧ z7Real ≤ partialSum N + tailBound N := by
  have hsplit :
      partialSum N + (∑' n : ℕ, reciprocal (n + N)) = z7Real := by
    exact summable_reciprocal.sum_add_tsum_nat_add N
  refine ⟨partialSum_le N, ?_⟩
  calc
    z7Real = partialSum N + (∑' n : ℕ, reciprocal (n + N)) := hsplit.symm
    _ ≤ partialSum N + tailBound N :=
      add_le_add (le_refl _) (tail_le N hN)

theorem z7Real_enclosure (N : ℕ) (hN : 1 ≤ N) :
    (partialSumQ N : ℝ) ≤ z7Real ∧
      z7Real ≤ ((partialSumQ N + tailBoundQ N : ℚ) : ℝ) := by
  simpa only [Rat.cast_add, cast_partialSumQ, cast_tailBoundQ] using
    z7Real_enclosure_real N hN

end ZetaSevenTailEnclosure
