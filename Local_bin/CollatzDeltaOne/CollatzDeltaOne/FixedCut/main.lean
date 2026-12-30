import CollatzDeltaOne.FixedCut.Spine.Full

namespace CollatzDeltaOne.FixedCut
open Filter Topology
set_option autoImplicit false

/-- The density and its threshold tests have no additional hypothesis.
The last conjunct records the sufficient two-node estimate separately. -/
theorem main :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      (∀ b : ℝ, b ≤ δ ↔ Reaches Inverse.mass (b * drift)) ∧
      (δ = 1 ↔ FullTest) ∧
      (Reaches splitWeight (21 / 80 * kappa) → 21 / 20 * lower ≤ δ) := by
  obtain ⟨δ,hn,hu,ht,hb⟩ := thresholds
  have h1 : δ = 1 ↔ FullTest := by
    rw [full_test_iff, ← one_mul drift, ← hb 1]
    exact ⟨fun h => h.ge, fun h => le_antisymm hu h⟩
  refine ⟨δ,hn,hu,ht,hb,h1,?_⟩
  intro h
  obtain ⟨d,hd,_,hs⟩ := improved h
  exact hd.trans_eq (tendsto_nhds_unique hs ht)

#print axioms two
#print axioms of_nodes
#print axioms density_one_iff
#print axioms main

end CollatzDeltaOne.FixedCut
