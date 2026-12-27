import MMSMGaussianFinal.Spine.Response

/-! Complete resampling detects the failure event when the complement
has positive mass. Only the original corner contributes on the rectangle
where all three fresh coordinates lie outside the event. -/

open MeasureTheory GGHGaussianEmporer Set
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u

variable {E : Type u} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]

private theorem stepCost_on_rectangle (D : Set E) (z : Six E)
    (hf : z.1 ∈ failure D) (hx : z.2.1 ∉ D)
    (hy : z.2.2.1 ∉ D) (ht : z.2.2.2 ∉ D) :
    stepCost D 1 0 z = 1 := by
  change z.1.1 ∈ D ∧ z.1.2.1 ∈ D ∧ z.1.2.2 ∈ D ∧
    GGHGaussianEmporer.Algebra.mix z.1.1 z.1.2.1 z.1.2.2 ∉ D at hf
  obtain ⟨ha, hb, hc, hm⟩ := hf
  have hfirst : path D 1 0 z = 1 := by
    simp [path, Rotation.rect, corner, rotate, failure, ha, hb, hc, hm, hx, hy]
  have hlast : path D 1 1 z = 0 := by
    simp [path, Rotation.rect, corner, rotate, failure, ht]
  change ((path D 1 1 z : ℝ) - (path D 1 0 z : ℝ)) ^ 2 = 1
  rw [hlast, hfirst]
  norm_num

/-- No stationarity or mass comparison is needed for this implication.
The product formula applies even if the rectangle is not measurable. -/
theorem failure_null_of_response_zero (μ : Measure E) [IsProbabilityMeasure μ]
    (D : Set E) (hint : Integrable (stepCost D 1 0) (sixLaw μ))
    (hv : response μ D 1 = 0) (hbad : μ Dᶜ ≠ 0) :
    threeLaw μ (failure D) = 0 := by
  have hnn : 0 ≤ stepCost D 1 0 := by
    intro z
    unfold stepCost Rotation.cost
    exact sq_nonneg _
  have hae : ∀ᵐ z ∂(sixLaw μ), stepCost D 1 0 z = 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp hv
  have hnull : sixLaw μ {z | stepCost D 1 0 z ≠ 0} = 0 := ae_iff.mp hae
  have hrect : sixLaw μ (failure D ×ˢ (Dᶜ ×ˢ (Dᶜ ×ˢ Dᶜ))) = 0 := by
    refine measure_mono_null ?_ hnull
    intro z hz
    change stepCost D 1 0 z ≠ 0
    rw [stepCost_on_rectangle D z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    exact one_ne_zero
  unfold sixLaw threeLaw at hrect
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod] at hrect
  exact (mul_eq_zero.mp hrect).resolve_right (mul_ne_zero hbad (mul_ne_zero hbad hbad))

end MMSMGaussianFinal
