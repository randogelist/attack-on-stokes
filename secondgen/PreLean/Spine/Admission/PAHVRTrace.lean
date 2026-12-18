import PreLean.Spine.Admission.PAHVRGerm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Principal AHVR trace on the real axis

The Poisson identity counts occurrences with their multiplicities. Once the
trace agrees with the analytic Euler germ on an interval, its derivatives
follow by restriction to the real axis.
-/

noncomputable section

namespace Secondgen.Admission

open Filter AHVR.PrimeReconstruction
open scoped Topology

private theorem principal_response_real (x : ℝ) :
    ((AHVR.characterResponse (1 : DirichletCharacter ℂ 1) (x : ℂ)).re : ℂ) =
      AHVR.characterResponse (1 : DirichletCharacter ℂ 1) (x : ℂ) := by
  have he := AHVR.Character.completion_inverse_eq_conjugate (1 : DirichletCharacter ℂ 1)
  rw [inv_one] at he
  have h₀ := congrFun he (x : ℂ)
  have h₁ := congrFun (congrArg (fun f : ℂ → ℂ => deriv f) he) (x : ℂ)
  simp only [deriv_conj_conj, Function.comp_apply, Complex.conj_ofReal] at h₀ h₁
  apply Complex.conj_eq_iff_re.mp
  unfold AHVR.characterResponse
  rw [map_div₀, ← h₁, ← h₀]

def ahvrTrace {ι : Type} (γ : ι → ℝ) (x : ℝ) : ℂ :=
  ((∑' j, (x - 1 / 2) / ((γ j) ^ 2 + (x - 1 / 2) ^ 2) : ℝ) : ℂ)

theorem ahvrTrace_eq_response {ι : Type} {γ : ι → ℝ}
    (W : AHVR.CharacterWitness (1 : DirichletCharacter ℂ 1) ι γ)
    {x : ℝ} (hx : 1 < x) :
    ahvrTrace γ x = AHVR.characterResponse (1 : DirichletCharacter ℂ 1) (x : ℂ) := by
  have h := (poissonIdentity_of_characterWitness W 0 (x - 1 / 2) (by linarith)).tsum_eq
  have hc : AHVR.chart (x - 1 / 2) 0 = (x : ℂ) := by
    apply Complex.ext
    · change 1 / 2 + (x - 1 / 2) = x
      ring
    · rfl
  simp only [hc, zero_sub, neg_sq] at h
  unfold ahvrTrace
  rw [h]
  exact principal_response_real x

private theorem principal_germ_analytic {x : ℝ} (hx : 1 < x) :
    AnalyticAt ℂ (eulerGermValue (1 : DirichletCharacter ℂ 1)) (x : ℂ) := by
  have hc := (AHVR.Character.completion_differentiable
    (1 : DirichletCharacter ℂ 1)).analyticAt (x : ℂ)
  have ha : AnalyticAt ℂ (AHVR.characterResponse (1 : DirichletCharacter ℂ 1)) (x : ℂ) :=
    hc.deriv.div hc (AHVR.Character.completion_ne_zero_right _ (by
      change (1 / 2 : ℝ) < x
      linarith))
  have hu : {z : ℂ | 1 < z.re} ∈ 𝓝 (x : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx
  apply ha.congr
  filter_upwards [hu] with z hz
  exact (eulerGermValue_eq_response _ DirichletCharacter.isPrimitive_one_level_one hz).symm

theorem ahvrTrace_jet {ι : Type} {γ : ι → ℝ}
    (W : AHVR.CharacterWitness (1 : DirichletCharacter ℂ 1) ι γ)
    (m : ℕ) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv m (ahvrTrace γ) x =
      iteratedDeriv m (eulerGermValue (1 : DirichletCharacter ℂ 1)) (x : ℂ) := by
  induction m generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (ahvrTrace_eq_response W hx).trans
      (eulerGermValue_eq_response _ DirichletCharacter.isPrimitive_one_level_one
        (z := (x : ℂ)) hx).symm
  | succ m ih =>
    have h : iteratedDeriv m (ahvrTrace γ) =ᶠ[𝓝 x]
        (fun y : ℝ => iteratedDeriv m (eulerGermValue (1 : DirichletCharacter ℂ 1)) (y : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih (x := y) hy
    have ha : AnalyticAt ℂ (iteratedDeriv m (eulerGermValue
        (1 : DirichletCharacter ℂ 1))) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (principal_germ_analytic hx).iterated_deriv m
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h.deriv_eq]
    exact ha.differentiableAt.hasDerivAt.comp_ofReal.deriv

end Secondgen.Admission
