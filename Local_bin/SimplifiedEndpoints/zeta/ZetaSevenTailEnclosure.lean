import ZetaSevenSeriesBounds
import Mathlib.Data.Rat.BigOperators

/-!
# Rational enclosures for the real zeta-seven series

The rational partial sum and tail bound make the arbitrary-cutoff estimate
from `ZetaSevenSeriesBounds` available to the finite certificate checker.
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
    Summable (fun n : ℕ => reciprocal (n + N)) :=
  (summable_nat_add_iff N).2 summable_reciprocal

lemma tail_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, reciprocal (n + N)) ≤ tailBound N :=
  ZetaNatSeries.tail_from_cutoff_le 5 N hN

lemma partialSum_le (N : ℕ) : partialSum N ≤ z7Real := by
  exact Summable.sum_le_tsum (range N)
    (fun n _ => reciprocal_nonneg n) summable_reciprocal

theorem z7Real_enclosure_real (N : ℕ) (hN : 1 ≤ N) :
    partialSum N ≤ z7Real ∧ z7Real ≤ partialSum N + tailBound N :=
  ZetaNatSeries.enclosure_at 5 N hN

theorem z7Real_enclosure (N : ℕ) (hN : 1 ≤ N) :
    (partialSumQ N : ℝ) ≤ z7Real ∧
      z7Real ≤ ((partialSumQ N + tailBoundQ N : ℚ) : ℝ) := by
  simpa only [Rat.cast_add, cast_partialSumQ, cast_tailBoundQ] using
    z7Real_enclosure_real N hN

end ZetaSevenTailEnclosure
