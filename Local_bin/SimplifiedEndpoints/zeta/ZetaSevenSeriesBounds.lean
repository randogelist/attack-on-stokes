import ZetaNatSeries

/-!
# Bounds for the reciprocal seventh-power series

At a positive cutoff `N`, comparison with the inverse-square tail bounds the
remaining sum by `1 / (N * (N + 1)^5)`. The five-term Farey enclosure uses
this estimate at `N = 5`.
-/

namespace ZetaSevenSeriesBounds

open Finset
open scoped BigOperators

noncomputable def reciprocal (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ (7 : ℕ)

noncomputable def z7Real : ℝ :=
  ∑' n : ℕ, reciprocal n

lemma reciprocal_nonneg (n : ℕ) : 0 ≤ reciprocal n := by
  rw [reciprocal]
  exact ZetaNatSeries.reciprocal_nonneg 5 n

lemma summable_reciprocal : Summable reciprocal :=
  ZetaNatSeries.summable_reciprocal 5

lemma tail_after_five_le :
    (∑' n : ℕ, reciprocal (n + 5)) ≤ (1 : ℝ) / 38880 := by
  have h := ZetaNatSeries.tail_from_cutoff_le 5 5 (by decide)
  norm_num at h
  exact h

theorem z7Real_bounds :
    (121 : ℝ) / 120 < z7Real ∧ z7Real < (120 : ℝ) / 119 := by
  have ⟨hl, hu⟩ := ZetaNatSeries.enclosure_at 5 5 (by decide)
  refine ⟨lt_of_lt_of_le ?_ hl, lt_of_le_of_lt hu ?_⟩ <;>
    norm_num [ZetaNatSeries.reciprocal, Finset.sum_range_succ]

end ZetaSevenSeriesBounds
