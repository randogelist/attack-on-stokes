import MMSMGaussianFinal.Spine.Response

/-!
Complete resampling uses only the two endpoint projections. Measurability
of the failure event therefore suffices even without measurable vector-space
operations on the data space.
-/

open MeasureTheory GGHGaussianEmporer
open scoped Classical
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u
variable {E : Type u} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]

private theorem endpoint_corner_measurable (D : Set E)
    (hf : MeasurableSet (failure D)) (j : ℕ) (hj : j = 0 ∨ j = 1) (a b : Bool) :
    Measurable (fun z : Six E => (corner D 1 j z a b : ℝ)) := by
  let f : Six E → Triple E := fun z =>
    ((if a then z.2.1 else z.1.1), (if b then z.2.2.1 else z.1.2.1),
      rotate 1 j z.1.2.2 z.2.2.2)
  have h₁ : Measurable (fun z : Six E => z.1) := measurable_fst
  have h₂ : Measurable (fun z : Six E => z.2) := measurable_snd
  have ha : Measurable (fun z : Six E => if a then z.2.1 else z.1.1) := by
    cases a
    · exact measurable_fst.comp h₁
    · exact measurable_fst.comp h₂
  have hb : Measurable (fun z : Six E => if b then z.2.2.1 else z.1.2.1) := by
    cases b
    · exact measurable_fst.comp (measurable_snd.comp h₁)
    · exact measurable_fst.comp (measurable_snd.comp h₂)
  have hc : Measurable (fun z : Six E => rotate 1 j z.1.2.2 z.2.2.2) := by
    rcases hj with rfl | rfl
    · exact measurable_snd.comp (measurable_snd.comp h₁)
    · exact measurable_snd.comp (measurable_snd.comp h₂)
  have hm : Measurable f := ha.prodMk (hb.prodMk hc)
  have he : (fun z : Six E => (corner D 1 j z a b : ℝ)) =
      (f ⁻¹' failure D).indicator (fun _ : Six E => (1 : ℝ)) := by
    funext z
    change (↑(if f z ∈ failure D then (1 : ℤ) else 0) : ℝ) = _
    by_cases hz : f z ∈ failure D <;> simp [Set.indicator, Set.mem_preimage, hz]
  rw [he]
  exact measurable_const.indicator (hf.preimage hm)

private theorem endpoint_path_measurable (D : Set E)
    (hf : MeasurableSet (failure D)) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    Measurable (fun z : Six E => (path D 1 j z : ℝ)) := by
  have h := endpoint_corner_measurable D hf j hj
  simp only [path, Rotation.rect, Int.cast_add, Int.cast_sub]
  exact (((h false false).sub (h true false)).sub (h false true)).add (h true true)

theorem complete_measurable (D : Set E) (hf : MeasurableSet (failure D)) :
    Measurable (stepCost D 1 0) := by
  have h := (endpoint_path_measurable D hf 1 (Or.inr rfl)).sub
    (endpoint_path_measurable D hf 0 (Or.inl rfl))
  change Measurable (fun z : Six E => ((path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)) ^ 2)
  simp only [pow_two]
  exact h.mul h

/-- Every rectangle lies in [-2, 2], so the squared endpoint gap is at most 16. -/
theorem complete_mem_Icc (D : Set E) (z : Six E) :
    stepCost D 1 0 z ∈ Set.Icc (0 : ℝ) 16 := by
  have hr (j : ℕ) : -2 ≤ path D 1 j z ∧ path D 1 j z ≤ 2 :=
    Rotation.rect_bounds _ (corner_binary D 1 j z)
  have hi : |path D 1 1 z - path D 1 0 z| ≤ (4 : ℤ) := by
    have h₁ := hr 1
    have h₀ := hr 0
    apply abs_le.mpr
    omega
  have h : |(path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)| ≤ 4 := by
    have hc : ((|path D 1 1 z - path D 1 0 z| : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) :=
      Int.cast_le.mpr hi
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_four] using hc
  change ((path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)) ^ 2 ∈ Set.Icc (0 : ℝ) 16
  refine ⟨sq_nonneg _, ?_⟩
  calc
    _ = |(path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)| *
        |(path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)| := by rw [← pow_two, sq_abs]
    _ ≤ 4 * 4 := mul_self_le_mul_self (abs_nonneg _) h
    _ = 16 := by norm_num

theorem complete_integrable (μ : Measure E) [IsProbabilityMeasure μ] (D : Set E)
    (hf : MeasurableSet (failure D)) : Integrable (stepCost D 1 0) (sixLaw μ) := by
  letI : IsFiniteMeasure (sixLaw μ) := by
    unfold sixLaw threeLaw
    infer_instance
  exact Integrable.of_mem_Icc 0 16 (complete_measurable D hf).aemeasurable
    (Filter.Eventually.of_forall (complete_mem_Icc D))

end MMSMGaussianFinal
