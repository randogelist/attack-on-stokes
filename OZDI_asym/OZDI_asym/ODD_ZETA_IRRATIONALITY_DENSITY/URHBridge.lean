import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWeight
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHContinuation

/-! A quarter of additional Newton convergence suffices for right zero exclusion. -/

noncomputable section

namespace Secondgen.Admission.OddURH

def Quarter (f : ℕ → ℂ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → x < 5/4 → Summable (fun k => ‖basis (x:ℂ) k * delta f k‖)

theorem control_complete {F : ℂ → ℂ} (hf : HasInverseSeries F)
    (hq : Quarter (samples F)) : Control (samples F) (5/4) := by
  intro x hx hx'
  rcases lt_or_ge x 1 with h | h
  · exact control_one hf x hx h
  · exact hq x h hx'

theorem right_of_quarter {F : ℂ → ℂ} (hf : HasInverseSeries F)
    (hn : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    (hd : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (hq : Quarter (samples F)) {s : ℂ} (hs : 1/2 < s.re) (hne : s ≠ 1) :
    F s ≠ 0 := by
  have ha := newton_diff (delta (samples F)) (by norm_num : (0:ℝ) < 5/4)
    (control_complete hf hq)
  refine right_zero_free hd ha ?_ hs hne
  intro x hx hx'
  rw [(inverse_interpolate hf hx hx').tsum_eq]
  apply mul_inv_cancel₀
  apply hn
  simp
  <;> linarith

theorem zeta_control_one : Control (samples riemannZeta) 1 :=
  control_one (F := riemannZeta) zeta_reciprocal

theorem zeta_of_quarter (h : Quarter (samples riemannZeta)) : RiemannHypothesis :=
  zeta_RH fun _ hs hn => right_of_quarter (F := riemannZeta) zeta_reciprocal
    (fun _ => riemannZeta_ne_zero_of_one_lt_re)
    (fun _ _ h1 => differentiableAt_riemannZeta h1) h hs hn

theorem dirichlet_control_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Control (samples χ.LFunction) 1 :=
  control_one (F := χ.LFunction) (dirichlet_reciprocal χ)

theorem dirichlet_right {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hq : Quarter (samples χ.LFunction)) {s : ℂ} (hs : 1/2 < s.re) (hne : s ≠ 1) :
    χ.LFunction s ≠ 0 := by
  refine right_of_quarter (F := χ.LFunction) (dirichlet_reciprocal χ) ?_ ?_ hq hs hne
  · intro z hz
    rw [χ.LFunction_eq_LSeries hz]
    exact χ.LSeries_ne_zero_of_one_lt_re hz
  · exact fun z _ hz => χ.differentiableAt_LFunction z (Or.inl hz)

#print axioms zeta_control_one
#print axioms dirichlet_control_one
#print axioms zeta_of_quarter
#print axioms dirichlet_right

end Secondgen.Admission.OddURH

end
