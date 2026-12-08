import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FUNCTION_SPECIALISATION_uncompiled

/-! Existing WX07 scalar-to-function receiver, moved without proof changes.
This bridge does not prove the independent WX08 Hausdorff transfer. -/
noncomputable section
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

/-- Scalar avoidance at every rational finite test excludes every
denominator-cleared functional polynomial relation. -/
theorem function_independent_of_scalar_good
    (P : PrimeFamily) (ν : PrimeIndex P → MeasureTheory.Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s)
    (W7 : WX_FUNCTION_SPECIALISATION)
    (hgood : ∀ T : ScalarTest P, scalarEval P ν b s c T ≠ 0) :
    FunctionIndependent P (responseFamily P ν b s c) := by
  intro d v hv Q hQ
  obtain ⟨x, q, hx, hq, hread⟩ := W7 d Q hQ
  refine ⟨x, hx, ?_⟩
  let y : Fin d → ℂ := fun i =>
    responseFamily P ν b s c (v i) (x : ℂ)
  intro hzero
  apply hgood (⟨d, ⟨v, hv⟩, ⟨x, hx⟩, ⟨q, hq⟩⟩ : ScalarTest P)
  change evalQPoly q y = 0
  exact (hread y).symm.trans hzero

end NumberTheory.FrontdoorSpecialisation1
