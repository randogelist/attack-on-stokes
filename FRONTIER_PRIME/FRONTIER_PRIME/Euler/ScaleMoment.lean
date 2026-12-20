import FRONTIER_PRIME.Euler.KernelMoments

/-! A logarithmic translation reduces each radial Gaussian moment to the
gamma kernel moment. -/

namespace FrontierPrime.Expanded

open MeasureTheory
set_option autoImplicit false

noncomputable def radialTerm (D R t : ℝ) : ℝ :=
  Real.exp (-Real.pi * (Real.exp (t / D) * R) ^ 2)

noncomputable def radialMoment (D R x : ℝ) : ℝ :=
  D / 2 * Real.Gamma (D / 2 * x) * Real.exp (-(D / 2 * Real.log (Real.pi * R ^ 2)) * x)

theorem radial_moment {D R x : ℝ} (hd : 0 < D) (hr : 0 < R) (hx : 2 ≤ x) :
    Integrable (fun t => radialTerm D R t * Real.exp (x * t)) ∧
      (∫ t, radialTerm D R t * Real.exp (x * t)) = radialMoment D R x := by
  let b := D / 2
  let a := b * Real.log (Real.pi * R ^ 2)
  let f (t : ℝ) := gammaKernel b t * Real.exp (x * t)
  have hb : 0 < b := half_pos hd
  obtain ⟨hi, he⟩ := kernel_moment hb hx
  rw [Complex.Gamma_ofReal] at he
  have hf : (∫ t, f t) = Real.Gamma (b * x) := Complex.ofReal_injective he
  have hk (t : ℝ) : radialTerm D R t = b * gammaKernel b (t + a) := by
    have harg : (t + a) / b = t / D + t / D + Real.log (Real.pi * R ^ 2) := by
      unfold a b
      field_simp <;> ring
    have hexp : Real.exp ((t + a) / b) = Real.pi * (Real.exp (t / D) * R) ^ 2 := by
      rw [harg, Real.exp_add, Real.exp_add,
        Real.exp_log (show 0 < Real.pi * R ^ 2 by positivity)]
      ring
    unfold radialTerm gammaKernel
    rw [hexp, ← mul_assoc b, mul_inv_cancel₀ hb.ne', one_mul, neg_mul]
  have htrans : (fun t => radialTerm D R t * Real.exp (x * t)) =
      (fun t => (b * Real.exp (-a * x)) * f (t + a)) := by
    funext t
    have h : Real.exp (x * t) = Real.exp (-a * x) * Real.exp (x * (t + a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold f
    rw [hk, h]
    ring
  rw [htrans]
  refine ⟨(hi.comp_add_right a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self f a, hf]
  change _ = b * Real.Gamma (b * x) * Real.exp (-a * x)
  ring

end FrontierPrime.Expanded
