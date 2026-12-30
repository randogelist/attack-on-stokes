import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Positive.Trimmed.Bound

/-!
The same ordinary prefix limit as CollatzDeltaOne.prefix_limit, now
with a strict rational lower bound. DensityCounts.count uses an exclusive
upper endpoint, so X+1 counts precisely the positive starts through X.
-/
namespace CollatzDeltaOne.Positive.Trimmed
open Filter Topology
set_option autoImplicit false

theorem positive_prefix_limit :
    0 < Effective.denominator ∧
    ∃! δ : ℝ, 1 / (Effective.denominator : ℝ) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,ht⟩ := CollatzDeltaOne.prefix_limit
  obtain ⟨_,a,ha,_,hm⟩ := Effective.main
  have he : a = δ := tendsto_nhds_unique hm ht
  have hl := (Effective.reciprocal_lt_floor.trans_le ha).trans_eq he
  refine ⟨Effective.denominator_pos, δ, ⟨hl,hu,ht⟩, ?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2 ht

theorem prefix_count :
    ∀ᶠ X : ℕ in atTop,
      X < Effective.denominator * DensityCounts.count (CollatzDensity.Predecessor 1) (X+1) := by
  filter_upwards [Effective.ordinary_witnesses] with X hw
  obtain ⟨T,ht⟩ := hw
  exact ht.trans_le (Nat.mul_le_mul_left _ (FixedNaturalDensity.witnessed_le_count X T))

#print axioms CollatzDeltaOne.prefix_limit
#print axioms positive_prefix_limit
#print axioms prefix_count

end CollatzDeltaOne.Positive.Trimmed
