import CX_01_OZDI.Spine.RR15_ChainRule

noncomputable section
namespace CX01OZDI

-- Candidate API discharge; exact? must be resolved on the authorized worker.
theorem rr_iterated_zeta_differentiable (m : ℕ) (x : ℝ)
    (hx : 1 < x) :
    DifferentiableAt ℂ (iteratedDeriv m riemannZeta) (x : ℂ) := by
  have hz : (1 : ℝ) < (x : ℂ).re := by simpa using hx
  have hn : (x : ℂ) ≠ 1 := by
    intro he
    rw [he] at hz
    norm_num at hz
  have ha : AnalyticAt ℂ riemannZeta (x : ℂ) :=
    analyticOn_riemannZeta _ (by simpa using hn)
  have hi : AnalyticAt ℂ (iteratedDeriv m riemannZeta) (x : ℂ) := by
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  exact hi.differentiableAt

theorem rr_native_complex_step : RRNativeComplexStep := by
  intro m x hx
  have hd := (rr_iterated_zeta_differentiable m x hx).hasDerivAt
  rw [iteratedDeriv_succ]
  exact hd

end CX01OZDI
