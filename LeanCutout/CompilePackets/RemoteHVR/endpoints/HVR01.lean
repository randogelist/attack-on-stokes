import RH_HilbertLimit.TwoRoutes.MeasureResolvent

open MeasureTheory RH_HilbertLimit RH_HilbertLimit.TwoRoutes.MeasureResolvent

#check (@RH_HilbertLimit.TwoRoutes.nativeRH_of_actual_hausdorff_moments :
  ∀ (σ : Measure UnitInterval) [IsFiniteMeasure σ],
    (∀ n : ℕ, (∫ q, (q : ℝ) ^ n ∂σ) = actualNormalizedMoment n) → _root_.RiemannHypothesis)
#print axioms RH_HilbertLimit.TwoRoutes.nativeRH_of_actual_hausdorff_moments
