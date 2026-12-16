import CX_01_OZDI.Spine.RR14_AxisDerivative

noncomputable section
namespace CX01OZDI

-- Candidate: restrict the complex Fréchet derivative to real scalars,
-- compose with the real-axis inclusion and imaginary projection.
theorem rr_scalar_chain (f : ℂ → ℂ) (x : ℝ) (d : ℂ)
    (hf : HasDerivAt f d (x : ℂ)) :
    HasDerivAt (fun t : ℝ => (f (t : ℂ)).im) d.im x := by
  have hinc : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
    exact?
  have hfr := hf.hasFDerivAt.restrictScalars ℝ
  have hc := hfr.comp x hinc.hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp x hc
  convert hi.hasDerivAt using 1 <;> simp

-- The remaining contract concerns holomorphicity and the native
-- iterated derivative successor identity, not the scalar chain rule.
def RRNativeComplexStep : Prop :=
  ∀ m : ℕ, ∀ x : ℝ, 1 < x →
    HasDerivAt (iteratedDeriv m riemannZeta)
      (iteratedDeriv (m + 1) riemannZeta (x : ℂ)) (x : ℂ)

theorem rr_scalar_of_complex_step (h : RRNativeComplexStep) :
    RRAxisScalarDerivative := by
  intro m x hx
  exact rr_scalar_chain _ x _ (h m x hx)

end CX01OZDI
