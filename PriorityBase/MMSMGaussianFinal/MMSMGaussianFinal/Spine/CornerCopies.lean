import MMSMGaussianFinal.Spine.Response

/-! Complete resampling uses eight copies of the same three-coordinate law. -/

open MeasureTheory Set GGHGaussianEmporer
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u

variable {E : Type u} [MeasurableSpace E]

private def copyTriple (a b c : Bool) (z : Six E) : Triple E :=
  ((if a then z.2.1 else z.1.1), (if b then z.2.2.1 else z.1.2.1),
    (if c then z.2.2.2 else z.1.2.2))

/-- In the inverse image of a rectangle each constraint falls on exactly
one of two independent triples. The unused coordinates have mass one. -/
private theorem copyTriple_preserving (μ : Measure E) [IsProbabilityMeasure μ]
    (a b c : Bool) :
    MeasurePreserving (copyTriple a b c) (sixLaw μ) (threeLaw μ) := by
  have hm : Measurable (copyTriple (E := E) a b c) := by
    unfold copyTriple
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · cases a
      · exact measurable_fst.comp measurable_fst
      · exact measurable_fst.comp measurable_snd
    · cases b
      · exact measurable_fst.comp (measurable_snd.comp measurable_fst)
      · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
    · cases c
      · exact measurable_snd.comp (measurable_snd.comp measurable_fst)
      · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine ⟨hm, ?_⟩
  unfold sixLaw threeLaw
  symm
  apply Measure.ext_prod₃
  intro s t r hs ht hr
  rw [Measure.map_apply hm (hs.prod (ht.prod hr))]
  let L (i : Bool) (S : Set E) := if i then Set.univ else S
  let R (i : Bool) (S : Set E) := if i then S else Set.univ
  have split_mem (i : Bool) (S : Set E) (x y : E) :
      (if i then y else x) ∈ S ↔ x ∈ L i S ∧ y ∈ R i S := by
    cases i <;> simp [L, R]
  have split_mass (i : Bool) (S : Set E) : μ (L i S) * μ (R i S) = μ S := by
    cases i <;> simp [L, R]
  have pre : copyTriple a b c ⁻¹' (s ×ˢ t ×ˢ r) =
      (L a s ×ˢ L b t ×ˢ L c r) ×ˢ (R a s ×ˢ R b t ×ˢ R c r) := by
    ext z
    change ((if a then z.2.1 else z.1.1) ∈ s ∧
      (if b then z.2.2.1 else z.1.2.1) ∈ t ∧
      (if c then z.2.2.2 else z.1.2.2) ∈ r) ↔
      (z.1.1 ∈ L a s ∧ z.1.2.1 ∈ L b t ∧ z.1.2.2 ∈ L c r) ∧
      (z.2.1 ∈ R a s ∧ z.2.2.1 ∈ R b t ∧ z.2.2.2 ∈ R c r)
    rw [split_mem, split_mem, split_mem]
    simp only [and_assoc, and_left_comm, and_comm]
  rw [pre]
  simp only [Measure.prod_prod]
  rw [← split_mass a s, ← split_mass b t, ← split_mass c r]
  ac_rfl

/-- Null mixture failure forces a zero complete-resampling response.
No stationarity, measurability of the failure set or rotation bound is needed. -/
theorem response_zero_of_failure_null [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) [IsProbabilityMeasure μ] (D : Set E)
    (hf : threeLaw μ (failure D) = 0) : response μ D 1 = 0 := by
  have hall : ∀ᵐ z ∂sixLaw μ, ∀ a b c : Bool, copyTriple a b c z ∉ failure D := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun c => ?_
    have hn : sixLaw μ (copyTriple a b c ⁻¹' failure D) = 0 :=
      (copyTriple_preserving μ a b c).quasiMeasurePreserving.preimage_null hf
    exact measure_eq_zero_iff_ae_notMem.mp hn
  unfold response
  calc
    _ = ∫ _ : Six E, (0 : ℝ) ∂sixLaw μ := by
      apply integral_congr_ae
      filter_upwards [hall] with z hz
      have h₀ (a b : Bool) : corner D 1 0 z a b = 0 := by
        unfold corner
        apply if_neg
        exact hz a b false
      have h₁ (a b : Bool) : corner D 1 1 z a b = 0 := by
        unfold corner
        apply if_neg
        exact hz a b true
      change ((path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)) ^ 2 = 0
      simp [path, Rotation.rect, h₀, h₁]
    _ = 0 := by simp

end MMSMGaussianFinal
