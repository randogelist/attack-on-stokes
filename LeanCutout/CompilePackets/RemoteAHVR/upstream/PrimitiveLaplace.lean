import ClassCounts

set_option maxHeartbeats 6000000

noncomputable section

namespace NativePrimitiveLaplace

open Set MeasureTheory Filter GRHReorg.SignedLandau
open scoped Topology

/-- Apply Fubini to the region 1 < t ≤ exp(v), v > 0. On this region the
linear growth of the deficit can be absorbed by one exponential in v. -/
theorem primitive_transform (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 < σ)
    (z : ℂ) (hz : 2 < z.re) :
    (∫ v in Ioi (0 : ℝ), ((Real.exp (-v) * primitive M σ v : ℝ) : ℂ) *
      Complex.exp ((1-z) * (v : ℂ))) =
      (∫ t in Ioi (1 : ℝ), ((t / (Nat.totient M : ℝ) - classPsi M t : ℝ) : ℂ) *
        (t : ℂ) ^ (-((z + (σ : ℂ)) + 1))) / z := by
  classical
  let f (t : ℝ) : ℝ := t / (Nat.totient M : ℝ) - classPsi M t
  let k (t : ℝ) : ℝ := f t * t ^ (-1 - σ)
  let K : ℝ := 1 / (Nat.totient M : ℝ) + (Real.log 4 + 4)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : Measurable f :=
    (measurable_id.div_const _).sub (NativeClassEuler.classPsi_measurable M)
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hb (t : ℝ) (ht : 1 < t) : |f t| ≤ K * t := by
    have ht0 : 0 ≤ t := by linarith
    have hphi : 0 ≤ t / (Nat.totient M : ℝ) := by positivity
    calc
      |f t| ≤ |t / (Nat.totient M : ℝ)| + |classPsi M t| := abs_sub _ _
      _ ≤ K * t := by
        rw [abs_of_nonneg hphi, abs_of_nonneg (NativeClassEuler.classPsi_nonneg M t)]
        calc
          _ ≤ t / (Nat.totient M : ℝ) + (Real.log 4 + 4) * t :=
            add_le_add le_rfl (NativeClassEuler.classPsi_le_linear M ht0)
          _ = _ := by dsimp [K]; ring
  let F (v t : ℝ) : ℂ := if t ≤ Real.exp v then
      (k t : ℂ) * Complex.exp (-z * (v : ℂ)) else 0
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ Real.exp p.1 then
      (k p.2 : ℂ) * Complex.exp (-z * (p.1 : ℂ)) else 0)
    apply Measurable.ite (measurableSet_le measurable_snd (Real.measurable_exp.comp measurable_fst))
    · fun_prop
    · exact measurable_const
  have hiV := integrableOn_exp_mul_Ioi (a := 1 - z.re) (by linarith) 0
  have hiT := integrableOn_Ioi_rpow_of_lt (a := -1 - σ) (c := 1) (by linarith) zero_lt_one
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    apply ((Integrable.mul_prod hiV hiT).const_mul K).mono' hFm.aestronglyMeasurable
    rw [Measure.prod_restrict]
    apply ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    change 1 < t at ht
    have ht0 : 0 ≤ t := by linarith
    have hp := Real.rpow_nonneg ht0 (-1 - σ)
    change ‖F v t‖ ≤ K * (Real.exp ((1-z.re) * v) * t ^ (-1-σ))
    by_cases htv : t ≤ Real.exp v
    · simp only [F, if_pos htv, norm_mul, Complex.norm_real, Real.norm_eq_abs, k,
        abs_mul, abs_of_nonneg hp, Complex.norm_exp, neg_mul,
        Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hmajor : |f t| ≤ K * Real.exp v := (hb t ht).trans
        (mul_le_mul_of_nonneg_left htv hK)
      calc
        _ ≤ K * Real.exp v * t ^ (-1 - σ) * Real.exp (-(z.re * v)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmajor hp) (Real.exp_pos _).le
        _ = _ := by
          rw [show (1 - z.re) * v = v + -(z.re * v) by ring, Real.exp_add]
          ring
    · rw [show F v t = 0 by simp [F, htv], norm_zero]
      positivity
  have hinner (v : ℝ) (hv : 0 < v) :
      (∫ t in Ioi (1 : ℝ), F v t) = (primitive M σ v : ℂ) * Complex.exp (-z * (v : ℂ)) := by
    have hind : F v = (Iic (Real.exp v)).indicator (fun t : ℝ ↦
        (k t : ℂ) * Complex.exp (-z * (v : ℂ))) := by
      funext t
      by_cases ht : t ≤ Real.exp v <;> simp [F, indicator, ht]
    rw [hind, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_mul_const,
      primitive, intervalIntegral.integral_of_le (Real.one_le_exp hv.le)]
    exact congrArg (fun a : ℂ ↦ a * Complex.exp (-z * (v : ℂ)))
      (integral_complex_ofReal (f := k) (μ := volume.restrict (Ioc (1 : ℝ) (Real.exp v))))
  have houter (t : ℝ) (ht : 1 < t) :
      (∫ v in Ioi (0 : ℝ), F v t) =
        (f t : ℂ) * (t : ℂ) ^ (-((z + (σ : ℂ)) + 1)) / z := by
    have ht0 : 0 < t := by linarith
    have hind : (fun v ↦ F v t) = (Ici (Real.log t)).indicator
      (fun v : ℝ ↦ (k t : ℂ) * Complex.exp (-z * (v : ℂ))) := by
      funext v
      by_cases hv : Real.log t ≤ v
      · simp [F, indicator, hv, (Real.log_le_iff_le_exp ht0).mp hv]
      · simp [F, indicator, hv, mt (Real.log_le_iff_le_exp ht0).mpr hv]
    have hneg : (-z).re < 0 := by rw [Complex.neg_re]; linarith
    rw [hind, setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ioi.mpr (Real.log_pos ht)), integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_complex_Ioi hneg]
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    simp only [k, Complex.ofReal_mul, Complex.ofReal_cpow ht0.le,
      Complex.ofReal_log ht0.le, Complex.cpow_def_of_ne_zero htC, neg_div_neg_eq]
    rw [show Complex.log (t : ℂ) * (-((z + (σ : ℂ)) + 1)) =
        Complex.log (t : ℂ) * (((-1 - σ : ℝ) : ℂ)) + (-z) * Complex.log (t : ℂ) by
          push_cast; ring, Complex.exp_add]
    ring
  calc
    _ = ∫ v in Ioi (0 : ℝ), ∫ t in Ioi (1 : ℝ), F v t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      change ((Real.exp (-v) * primitive M σ v : ℝ) : ℂ) *
        Complex.exp ((1 - z) * (v : ℂ)) = ∫ t in Ioi (1 : ℝ), F v t
      calc
        _ = (primitive M σ v : ℂ) *
            (Complex.exp (-(v : ℂ)) * Complex.exp ((1 - z) * (v : ℂ))) := by
          rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
          ring
        _ = (primitive M σ v : ℂ) * Complex.exp (-z * (v : ℂ)) := by
          rw [← Complex.exp_add, show -(v : ℂ) + (1 - z) * (v : ℂ) = -z * (v : ℂ) by ring]
        _ = ∫ t in Ioi (1 : ℝ), F v t := (hinner v hv).symm
    _ = ∫ t in Ioi (1 : ℝ), ∫ v in Ioi (0 : ℝ), F v t := integral_integral_swap hFi
    _ = _ := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi houter

end NativePrimitiveLaplace

end

#print axioms NativePrimitiveLaplace.primitive_transform
