import Intermediate.Edge12
import Intermediate.Bridge10
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Set.Finite.Basic

/-! B12 joins E12's strict summand comparison to B10's summability.
The resulting strictly decreasing sequence has an infinite range of
distinct irrational values. Native build evidence is separate from
this source. -/

namespace IrrationalityOperator.Intermediate

/-- Larger integer bases give strictly smaller cubic series values. -/
theorem B12_cubic_value_strictAnti (b c : ℕ) (hb : 2 ≤ b) (hbc : b < c) :
    cubicValue c < cubicValue b := by
  have hc : 2 ≤ c := le_trans hb hbc.le
  unfold cubicValue seriesValue
  exact hasSum_lt
    (fun j => (E12_cubic_term_lt b c j hb hbc).le)
    (E12_cubic_term_lt b c 0 hb hbc)
    (B10_cubic_summable c hc).hasSum (B10_cubic_summable b hb).hasSum

/-- Index k selects base k+2, so the complete indexed family strictly decreases. -/
theorem B12_cubic_family_strictAnti : StrictAnti cubicFamilyItem := by
  intro i j hij
  change cubicValue (j + 2) < cubicValue (i + 2)
  exact B12_cubic_value_strictAnti (i + 2) (j + 2)
    (Nat.le_add_left 2 i) (Nat.add_lt_add_right hij 2)

/-- No two indices represent the same irrational number. -/
theorem B12_cubic_family_injective : Function.Injective cubicFamilyItem :=
  B12_cubic_family_strictAnti.injective

/-- This is an infinite set of distinct values, not only an infinite list of parameters. -/
theorem B12_cubic_family_infinite : Set.Infinite (Set.range cubicFamilyItem) :=
  Set.infinite_range_of_injective B12_cubic_family_injective

theorem B12_cubic_family_irrational (k : ℕ) : Irrational (cubicFamilyItem k) := by
  exact B10_cubic_irrational (k + 2) (Nat.le_add_left 2 k)

/-- Every value in the infinite range is irrational. -/
theorem B12_cubic_infinite_irrational_family :
    Set.Infinite (Set.range cubicFamilyItem) ∧
      ∀ x ∈ Set.range cubicFamilyItem, Irrational x := by
  refine ⟨B12_cubic_family_infinite, ?_⟩
  rintro x ⟨k, rfl⟩
  exact B12_cubic_family_irrational k

end IrrationalityOperator.Intermediate
