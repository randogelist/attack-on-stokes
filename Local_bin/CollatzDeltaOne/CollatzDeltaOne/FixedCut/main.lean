import CollatzDeltaOne.FixedCut.Spine.Threshold

namespace CollatzDeltaOne.FixedCut
open Filter Topology
set_option autoImplicit false

/-- The density and its threshold tests have no additional hypothesis.
The last conjunct records the sufficient two-node estimate separately. -/
theorem main :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      (∀ b : ℝ, b ≤ δ ↔ Reaches Inverse.mass (b * drift)) ∧
      (Reaches splitWeight (21 / 80 * kappa) → 21 / 20 * lower ≤ δ) := by
  obtain ⟨δ,hn,hu,ht,hb⟩ := thresholds
  refine ⟨δ,hn,hu,ht,hb,?_⟩
  intro h
  obtain ⟨d,hd,_,hs⟩ := improved h
  exact hd.trans_eq (tendsto_nhds_unique hs ht)

#print axioms two
#print axioms of_nodes
#print axioms main

end CollatzDeltaOne.FixedCut
