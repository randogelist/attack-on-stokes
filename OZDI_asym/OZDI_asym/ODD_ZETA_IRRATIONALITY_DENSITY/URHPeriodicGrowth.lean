import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An entire periodic function of polynomial growth is constant

Cauchy's estimate with radius 1 + ‖z‖ lowers the growth degree by one.
After induction, periodicity rules out a nonzero constant derivative.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem next_period {G : ℂ → ℂ}
    (hp : Function.Periodic G 1) : Function.Periodic (deriv G) 1 := by
  intro z
  rw [← deriv_comp_add_const, show (fun w : ℂ => G (w+1)) = G from funext hp]

private theorem next_growth {G : ℂ → ℂ} (ha : Differentiable ℂ G)
    {C : ℝ} (hc : 0 ≤ C) (n : ℕ)
    (hg : ∀ z, ‖G z‖ ≤ C * (1 + ‖z‖)^(n+1)) (z : ℂ) :
    ‖deriv G z‖ ≤ (C * 2^(n+1)) * (1 + ‖z‖)^n := by
  let R := 1 + ‖z‖
  have hr : 0 < R := by unfold R; positivity
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere z R) :
      ‖G w‖ ≤ C * (2 * R)^(n+1) := by
    have hu : ‖w-z‖ = R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
    have hw' : ‖w‖ ≤ ‖w-z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w-z) z
    have hb : 1 + ‖w‖ ≤ 2 * R := by
      rw [hu] at hw'
      unfold R at *
      linarith
    exact (hg w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hc)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ha.diffContOnCl
    hcircle).trans_eq ?_
  rw [mul_pow, pow_succ R, div_eq_iff hr.ne']
  change C * (2^(n+1) * (R^n * R)) = C * 2^(n+1) * R^n * R
  ring

private theorem periodic_affine {G : ℂ → ℂ} (ha : Differentiable ℂ G)
    (hp : Function.Periodic G 1) (hd : ∀ z, deriv G z = deriv G 0) :
    ∀ z, G z = G 0 := by
  let f := fun z : ℂ => G z - z * deriv G 0
  have hf (z : ℂ) : HasDerivAt f 0 z := by
    have hh := (ha z).hasDerivAt.sub ((hasDerivAt_id' z).mul_const (deriv G 0))
    rw [one_mul, hd z, sub_self] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (f := f) (fun z => (hf z).differentiableAt)
    (fun z => (hf z).deriv)
  have he' : G 1 = G 0 := by simpa using hp 0
  have hz : deriv G 0 = 0 := by
    have h := he 1 0
    simpa [f, he'] using h
  intro z
  simpa only [f, hz, mul_zero, sub_zero] using he z 0

theorem periodic_polynomial_constant (n : ℕ) {G : ℂ → ℂ} (ha : Differentiable ℂ G)
    (hp : Function.Periodic G 1) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ z, ‖G z‖ ≤ C * (1 + ‖z‖)^n) : ∀ z, G z = G 0 := by
  induction n generalizing G C with
  | zero =>
    have hb : Bornology.IsBounded (Set.range G) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨z,rfl⟩
      simpa using hg z
    exact fun z => ha.apply_eq_apply_of_bounded hb z 0
  | succ n ih =>
    exact periodic_affine ha hp (ih ha.deriv (next_period hp) (by positivity)
      (next_growth ha hc n hg))

#print axioms periodic_polynomial_constant

end Secondgen.Admission.OddURH

end
