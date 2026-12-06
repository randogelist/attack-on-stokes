import Intermediate.Core
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! E03: actual series support and tail structure, independent of arithmetic. -/
namespace IrrationalityOperator.Intermediate
open BigOperators

theorem partialSum_eq_sum (A B : ℕ → ℕ) (n : ℕ) :
    partialSum A B n = ∑ j ∈ Finset.range n, seriesTerm A B j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, Finset.sum_range_succ, ih]

theorem E03_cofinal_support_positive_tail (A B : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (hs : Summable (seriesTerm A B))
    (hA : CofinalSupport A) : PositiveTail A B (seriesValue A B) := by
  intro n
  let f : ℕ → ℝ := seriesTerm A B
  have hs' : Summable f := hs
  have ht : Summable (fun k : ℕ => f (k+n)) :=
    (summable_nat_add_iff n).2 hs'
  obtain ⟨j, hj, hAj⟩ := hA n
  have ha : 0 < (A j : ℝ) := by exact_mod_cast hAj
  have hb : 0 < (B j : ℝ) := by exact_mod_cast (hB j)
  have hp : 0 < f j := div_pos ha hb
  have hnonneg : ∀ k : ℕ, 0 ≤ f (k+n) := by
    intro k
    change 0 ≤ (A (k+n) : ℝ) / (B (k+n) : ℝ)
    positivity
  have hp' : 0 < f ((j-n)+n) := by
    simpa only [Nat.sub_add_cancel hj] using hp
  have hpt : 0 < ∑' k : ℕ, f (k+n) := ht.tsum_pos hnonneg (j-n) hp'
  have hsplit : partialSum A B n + (∑' k : ℕ, f (k+n)) =
      seriesValue A B := by
    rw [partialSum_eq_sum]
    exact hs'.sum_add_tsum_nat_add n
  rw [← hsplit]
  simpa only [add_sub_cancel_left] using hpt

theorem E03_eventually_zero_exact_prefix (A B : ℕ → ℕ)
    (hz : EventuallyZero A) : ExactPrefix A B (seriesValue A B) := by
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  rw [partialSum_eq_sum]
  unfold seriesValue
  apply tsum_eq_sum
  intro j hj
  have hj' : n ≤ j := le_of_not_gt (fun hlt => hj (Finset.mem_range.mpr hlt))
  simp [seriesTerm, hn j hj']

theorem E03_not_cofinal_eventually_zero (A : ℕ → ℕ)
    (h : ¬ CofinalSupport A) : EventuallyZero A := by
  classical
  by_contra hn
  apply h
  intro n
  by_contra hnone
  apply hn
  refine ⟨n, ?_⟩
  intro j hj
  by_contra hne
  exact hnone ⟨j, hj, Nat.pos_of_ne_zero hne⟩

end IrrationalityOperator.Intermediate
