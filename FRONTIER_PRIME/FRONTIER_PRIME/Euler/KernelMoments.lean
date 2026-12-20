import FRONTIER_PRIME.Euler.MomentLaw

/-! The substitution u = exp(t / b) puts the real gamma integral on the
whole real line with a nonnegative density independent of the moment. -/

namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

noncomputable def gammaKernel (b t : ℝ) : ℝ :=
  b⁻¹ * Real.exp (-Real.exp (t / b))

theorem kernel_measurable (b : ℝ) : Measurable (gammaKernel b) := by
  unfold gammaKernel
  simp only [div_eq_mul_inv]
  fun_prop

theorem kernel_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ gammaKernel b t :=
  mul_nonneg (inv_nonneg.mpr hb.le) (Real.exp_pos _).le

theorem kernel_moment {b x : ℝ} (hb : 0 < b) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => gammaKernel b t * Real.exp (x * t)) ∧
      ((∫ t : ℝ, gammaKernel b t * Real.exp (x * t) : ℝ) : ℂ) =
        Complex.Gamma (((b * x : ℝ) : ℂ)) := by
  have hbx : 0 < b * x := mul_pos hb (by linarith only [hx])
  let φ : ℝ → ℝ := fun t => Real.exp (t / b)
  let d : ℝ → ℝ := fun t => φ t * (1 / b)
  let g : ℝ → ℝ := fun u => Real.exp (-u) * u ^ (b * x - 1)
  have hd : ∀ t ∈ Set.univ, HasDerivWithinAt φ (d t) Set.univ t :=
    fun t _ => ((hasDerivAt_id' t).div_const b).exp.hasDerivWithinAt
  have hm : MonotoneOn φ Set.univ := by
    intro t _ u _ h
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h hb.le)
  have him : φ '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro ⟨t, _, rfl⟩
      exact Real.exp_pos _
    · intro hu
      refine ⟨Real.log u * b, Set.mem_univ _, ?_⟩
      change Real.exp (Real.log u * b / b) = u
      rw [mul_div_cancel_right₀ _ hb.ne', Real.exp_log (Set.mem_Ioi.mp hu)]
  have hsub : (fun t => d t • g (φ t)) = (fun t => gammaKernel b t * Real.exp (x * t)) := by
    funext t
    have hp : φ t * (φ t) ^ (b * x - 1) = Real.exp (x * t) := by
      unfold φ
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      field_simp <;> ring
    change (φ t * (1 / b)) • (Real.exp (-(φ t)) * (φ t) ^ (b * x - 1)) =
      b⁻¹ * Real.exp (-(φ t)) * Real.exp (x * t)
    rw [smul_eq_mul, one_div, ← hp]
    ring
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd hm g
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd hm g
  rw [him, hsub, integrableOn_univ] at hi
  rw [him, hsub, setIntegral_univ] at he
  refine ⟨hi.mp (Real.GammaIntegral_convergent hbx), ?_⟩
  rw [Complex.Gamma_ofReal, Real.Gamma_eq_integral hbx]
  exact congrArg (fun r : ℝ => (r : ℂ)) he.symm

end FrontierPrime.Expanded
