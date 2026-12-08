import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.Input_uncompiled

/-!
WX07: specialize the denominator-cleared polynomial in z and the finitely
many prime responses at a rational point x > 1. This is an explicit
technical hypothesis until its polynomial proof is supplied.
-/
noncomputable section
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

def WX_FUNCTION_SPECIALISATION : Prop :=
  ∀ (d : ℕ) (Q : QPoly (Option (Fin d))), Q ≠ 0 →
    ∃ (x : ℚ) (q : QPoly (Fin d)), 1 < x ∧ q ≠ 0 ∧
      ∀ y : Fin d → ℂ,
        evalQPoly Q (fun
          | none => (x : ℂ)
          | some i => y i) = evalQPoly q y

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
