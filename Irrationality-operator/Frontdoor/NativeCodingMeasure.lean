import Frontdoor.CodingMeasureEdge
import Frontdoor.PrefixGridEdge

/-!
# FRONTDOOR: the coding measure satisfies the interval grid estimate

The product-measure edge gives exact finite cylinder masses. The finite
prefix grid edge bounds how many prefix intervals can meet a prescribed
real interval. Every code in that real interval belongs to one of these
cylinders, so finite subadditivity combines the two inputs directly.

This bridge uses the actual family and the actual uniform coding measure.
It assumes neither an infinite-code injectivity theorem nor a Hausdorff
dimension or measure conclusion. Native verification is separate.
-/

noncomputable section

open MeasureTheory

namespace NumberTheory.Frontdoor

theorem codeValue_mem_prefixInterval
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (n : ℕ) (u : DigitCode b s) :
    codeValue b s u ∈ prefixInterval b s n (codePrefix b s n u) := by
  apply value_mem_prefixInterval_of_agreement b hb s hs ht
    (codeDigits b s u) (codeDigits_admissible b s u) n (codePrefix b s n u)
  intro j hj
  simp only [prefixDigitStream, dif_pos hj, codePrefix, codeDigits]

theorem codingMeasure_grid_bound
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (n : ℕ) (a z : ℝ) (haz : a ≤ z) :
    codingMeasure b hb s (Set.Icc a z) ≤
      ENNReal.ofReal
        (((z - a) * (denom b n : ℝ) + 2) / (prefixCount b s n : ℝ)) := by
  classical
  have hcover : codeValue b s ⁻¹' Set.Icc a z ⊆
      ⋃ d ∈ intersectingPrefixes b s n a z, codeCylinder b s n d := by
    intro u hu
    let d : PrefixDigits b s n := codePrefix b s n u
    have hd : d ∈ intersectingPrefixes b s n a z := by
      apply (mem_intersectingPrefixes b s n a z d).2
      exact ⟨codeValue b s u, codeValue_mem_prefixInterval b hb s hs ht n u, hu⟩
    refine Set.mem_iUnion.2 ⟨d, Set.mem_iUnion.2 ⟨hd, ?_⟩⟩
    intro j
    rfl
  rw [codingMeasure,
    Measure.map_apply (measurable_codeValue b hb s) measurableSet_Icc]
  calc
    codeLaw b hb s (codeValue b s ⁻¹' Set.Icc a z) ≤
        codeLaw b hb s
          (⋃ d ∈ intersectingPrefixes b s n a z, codeCylinder b s n d) :=
      measure_mono hcover
    _ ≤ ENNReal.ofReal
        (((intersectingPrefixes b s n a z).card : ℝ) /
          (prefixCount b s n : ℝ)) :=
      codeLaw_prefix_union_le b hb s n (intersectingPrefixes b s n a z)
    _ ≤ ENNReal.ofReal
        (((z - a) * (denom b n : ℝ) + 2) / (prefixCount b s n : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right
        (intersectingPrefixes_card_le b hb s n a z haz)
        (prefixCount_cast_positive b hb s n).le

/-- A probability measure of full mass on the concrete family, with the
grid bound at every prefix level. -/
theorem exists_probability_measure_grid
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (H b s) = 1 ∧
      ∀ n : ℕ, ∀ a z : ℝ, a ≤ z →
        ν (Set.Icc a z) ≤ ENNReal.ofReal
          (((z - a) * (denom b n : ℝ) + 2) / (prefixCount b s n : ℝ)) := by
  exact ⟨codingMeasure b hb s, inferInstance, codingMeasure_H b hb s,
    codingMeasure_grid_bound b hb s hs ht⟩

end NumberTheory.Frontdoor
