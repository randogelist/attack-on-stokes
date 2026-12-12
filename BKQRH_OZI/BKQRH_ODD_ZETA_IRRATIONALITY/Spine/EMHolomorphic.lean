import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMIntegral

/-!
# Holomorphy of the Euler–Maclaurin remainder integral

For Re w > −2 and x > 16 the integrand is bounded by x⁻¹⁰ / 3.
Differentiation in w introduces a logarithm. The bound log x ≤ x
gives the integrable majorant x⁻⁹ / 3 on the same half-plane.
-/

noncomputable section
namespace BKQ
open MeasureTheory Set Filter
open scoped Topology

private theorem emIntegrand_measurable (w : ℂ) : Measurable (emIntegrand w) := by
  have hb : Continuous emB12 := by unfold emB12; fun_prop
  have hf : Measurable (fun x : ℝ => emB12 (Int.fract x)) :=
    hb.measurable.comp measurable_fract
  exact hf.complex_ofReal.mul (Complex.measurable_ofReal.pow_const (-w - 12 : ℂ))

private theorem em_tail_integrable {q : ℝ} (hq : q < -1) :
    Integrable (fun x : ℝ => (1 / 3 : ℝ) * x ^ q) (volume.restrict (Ioi (16 : ℝ))) := by
  have ht : Integrable (fun x : ℝ => x ^ q) (volume.restrict (Ioi (16 : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt hq (by norm_num : (0 : ℝ) < 16)
  exact ht.const_mul (1 / 3 : ℝ)

private theorem emIntegrand_halfplane_bound (w : ℂ) (hw : -2 < w.re)
    (x : ℝ) (hx : 16 < x) :
    ‖emIntegrand w x‖ ≤ (1 / 3 : ℝ) * x ^ (-10 : ℝ) := by
  have hb := emB12_bound (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hx0 : 0 < x := by linarith
  have he : (-w - 12 : ℂ).re ≤ -10 := by
    rw [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
    linarith
  rw [emIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) he)
    (Real.rpow_nonneg hx0.le _) (by norm_num)

theorem emIntegrand_int (w : ℂ) (hw : -2 < w.re) :
    IntegrableOn (emIntegrand w) (Ioi 16) := by
  refine (em_tail_integrable (by norm_num : (-10 : ℝ) < -1)).mono'
    (emIntegrand_measurable w).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Eventually.of_forall fun x hx => emIntegrand_halfplane_bound w hw x hx

private def emWDeriv (w : ℂ) (x : ℝ) : ℂ :=
  emIntegrand w x * Complex.log (x : ℂ) * (-1)

private theorem emWDeriv_measurable (w : ℂ) : Measurable (emWDeriv w) :=
  ((emIntegrand_measurable w).mul Complex.measurable_ofReal.clog).mul_const (-1 : ℂ)

private theorem emIntegrand_hasDerivAt (w : ℂ) (x : ℝ) (hx : 16 < x) :
    HasDerivAt (fun z : ℂ => emIntegrand z x) (emWDeriv w x) w := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ha : HasDerivAt (fun z : ℂ => -z - 12) (-1) w :=
    (hasDerivAt_id' w).neg.sub_const 12
  have hp := ha.const_cpow (c := (x : ℂ)) (Or.inl hx')
  simpa only [emWDeriv, emIntegrand, mul_assoc] using
    hp.const_mul (emB12 (Int.fract x) : ℂ)

private theorem emWDeriv_bound (w : ℂ) (hw : -2 < w.re) (x : ℝ) (hx : 16 < x) :
    ‖emWDeriv w x‖ ≤ (1 / 3 : ℝ) * x ^ (-9 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [emWDeriv, norm_mul, norm_mul, norm_neg, norm_one, mul_one, ← Complex.ofReal_log hx0.le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ ≤ (1 / 3 : ℝ) * x ^ (-10 : ℝ) * x :=
      mul_le_mul (emIntegrand_halfplane_bound w hw x hx) (Real.log_le_self hx0.le)
        hlog (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_one hx0.ne', show (-10 : ℝ) + 1 = -9 by norm_num]

theorem emIntegral_diff (w : ℂ) (hw : -2 < w.re) : DifferentiableAt ℂ emIntegral w := by
  have ho : IsOpen {z : ℂ | -2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs : {z : ℂ | -2 < z.re} ∈ 𝓝 w := ho.mem_nhds hw
  have hb : ∀ᵐ x ∂volume.restrict (Ioi (16 : ℝ)), ∀ z ∈ {z : ℂ | -2 < z.re},
      ‖emWDeriv z x‖ ≤ (1 / 3 : ℝ) * x ^ (-9 : ℝ) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun x hx z hz => emWDeriv_bound z hz x hx
  have hd : ∀ᵐ x ∂volume.restrict (Ioi (16 : ℝ)), ∀ z ∈ {z : ℂ | -2 < z.re},
      HasDerivAt (fun t : ℂ => emIntegrand t x) (emWDeriv z x) z := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun x hx z _ => emIntegrand_hasDerivAt z x hx
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (16 : ℝ))) (F := emIntegrand) (F' := emWDeriv)
    (bound := fun x : ℝ => (1 / 3 : ℝ) * x ^ (-9 : ℝ)) hs
    (Eventually.of_forall fun z => (emIntegrand_measurable z).aestronglyMeasurable)
    (emIntegrand_int w hw) (emWDeriv_measurable w).aestronglyMeasurable hb
    (em_tail_integrable (by norm_num : (-9 : ℝ) < -1)) hd
  exact h.2.differentiableAt

end BKQ
end
