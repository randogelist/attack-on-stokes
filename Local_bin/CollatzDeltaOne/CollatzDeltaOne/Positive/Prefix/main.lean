import CollatzDeltaOne.Positive.Prefix.Spine.Fixed
import CollatzDeltaOne.Positive.main

/-!
The same denominator is used at every prefix, and for each finite horizon
all its shorter prefixes use the same search time. This does not give a
numerical value of the denominator or a bound on the search time.
-/
namespace CollatzDeltaOne.Positive.Prefix
open Filter Topology
set_option autoImplicit false

theorem main :
    ∃ K : ℕ, 0 < K ∧
      (∀ X : ℕ, X ≤ K * DensityCounts.count (CollatzDensity.Predecessor 1) (X+1)) ∧
      (∀ X : ℕ, ∃ T : ℕ, ∀ Y : ℕ, Y ≤ X → Y ≤ K * (witnessed Y T).card) ∧
      (∀ j : ℕ, ∃ T : ℕ, checkAt K j T = true) ∧
      ∃ δ : ℝ, 0 < δ ∧ 1 / (K : ℝ) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hd,hu,ht⟩ := CollatzDeltaOne.Positive.main
  have ht' : Tendsto share atTop (𝓝 δ) := ht
  obtain ⟨K,hK,hc⟩ := uniform_count hd ht'
  have hw := (counts_iff_common K).mp hc
  have hj := dyadic_of_common hw
  have hl := reciprocal_of_cofinal ht' hK (fun J => ⟨J,le_rfl,hj J⟩)
  exact ⟨K,hK,hc,hw,hj,δ,hd,hl,hu,ht'⟩

theorem fixed_positive :
    ∃! δ : ℝ, 0 < δ ∧ FixedNaturalDensity.LimitAt δ ∧
      ∀ a : ℝ, a ≤ δ ↔ RationalTests a := by
  obtain ⟨δ,⟨hd,hb⟩,hu⟩ := fixed_limit
  have hp := (FixedNaturalDensity.positive_iff_limit hd.2.2.1 hd.2.1).mp
    CollatzDeltaOne.Positive.main
  refine ⟨δ,⟨hp,hd,hb⟩,?_⟩
  intro b h
  exact hu b h.2

#print axioms CollatzDeltaOne.Positive.Prefix.main
#print axioms CollatzDeltaOne.Positive.Prefix.fixed_positive

end CollatzDeltaOne.Positive.Prefix
