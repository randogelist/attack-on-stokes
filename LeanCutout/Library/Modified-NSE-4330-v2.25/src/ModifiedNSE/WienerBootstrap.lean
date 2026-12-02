import SingularClosure.LinearBudget

/-! A scalar differential estimate for a finite weighted Fourier norm. -/

set_option autoImplicit false

namespace ModifiedNSE.WienerBootstrap
noncomputable section

open Set MeasureTheory
open scoped Interval

/-- Viscosity at least C times the initial bound keeps the whole trajectory
below that bound. The factor D may vanish. -/
theorem invariant {X D rate : ℝ → ℝ} {C ν A T : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hsmall : C * A ≤ ν)
    (hX : ContinuousOn X (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hD0 : ∀ t ∈ Icc 0 T, 0 ≤ D t) (hinit : X 0 ≤ A)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt X (rate t) t)
    (hineq : ∀ t ∈ Ioo 0 T, rate t ≤ (C * X t - ν) * D t) :
    ∀ t ∈ Icc 0 T, X t ≤ A := by
  have hlinear (t : ℝ) (ht : t ∈ Ioo 0 T) :
      rate t + 0 * (0 : ℝ) ^ 2 ≤ (C * D t) * (X t - A) := by
    have hd := hD0 t ⟨ht.1.le, ht.2.le⟩
    calc
      _ = rate t := by ring
      _ ≤ (C * X t - ν) * D t := hineq t ht
      _ ≤ (C * X t - C * A) * D t :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall _) hd
      _ = _ := by ring
  have hanti := SingularClosure.linear_dissipation_integrating_factor_antitone
    (y := fun t => X t - A) (z := fun _ => (0 : ℝ)) (d := rate) (a := fun t => C * D t)
    hT (le_refl (0 : ℝ)) (hX.sub continuousOn_const) continuousOn_const
    (continuousOn_const.mul hD) (fun t ht => mul_nonneg hC (hD0 t ht))
    (fun t ht => (hderiv t ht).sub_const A) hlinear
  intro t ht
  have h := hanti (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hb : (X t - A) * Real.exp (-(∫ r in (0 : ℝ)..t, C * D r)) ≤ X 0 - A := by
    simpa only [zero_mul, add_zero, intervalIntegral.integral_same, neg_zero,
      Real.exp_zero, mul_one] using h
  by_contra hn
  have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hn))
    (Real.exp_pos (-(∫ r in (0 : ℝ)..t, C * D r)))
  exact (not_le_of_gt hpos) (hb.trans (sub_nonpos.mpr hinit))

/-- The unused viscosity bounds the accumulated weighted dissipation. -/
theorem accumulation {X D rate : ℝ → ℝ} {C ν A T : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hsmall : C * A ≤ ν)
    (hX : ContinuousOn X (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hD0 : ∀ t ∈ Icc 0 T, 0 ≤ D t) (hinit : X 0 ≤ A)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt X (rate t) t)
    (hineq : ∀ t ∈ Ioo 0 T, rate t ≤ (C * X t - ν) * D t) :
    ∀ t ∈ Icc 0 T, X t + (ν - C * A) * (∫ r in (0 : ℝ)..t, D r) ≤ X 0 := by
  have hbound := invariant hT hC hsmall hX hD hD0 hinit hderiv hineq
  have hlinear (r : ℝ) (hr : r ∈ Ioo 0 T) :
      rate r + (ν - C * A) * Real.sqrt (D r) ^ 2 ≤ 0 * X r := by
    have hm : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le⟩
    rw [Real.sq_sqrt (hD0 r hm), zero_mul]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound r hm) hC) (hD0 r hm)
    nlinarith only [hineq r hr, hh]
  have hanti := SingularClosure.linear_dissipation_integrating_factor_antitone
    (y := X) (z := fun r => Real.sqrt (D r)) (d := rate) (a := fun _ => (0 : ℝ))
    hT (sub_nonneg.mpr hsmall) hX (Real.continuous_sqrt.comp_continuousOn hD)
    continuousOn_const (fun _ _ => le_rfl) hderiv hlinear
  intro t ht
  have h := hanti (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hi : (∫ r in (0 : ℝ)..t, Real.sqrt (D r) ^ 2) = ∫ r in (0 : ℝ)..t, D r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc 0 t := by simpa only [uIcc_of_le ht.1] using hr
    exact Real.sq_sqrt (hD0 r ⟨hr'.1, hr'.2.trans ht.2⟩)
  simpa only [hi, intervalIntegral.integral_same, intervalIntegral.integral_zero,
    mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one] using h

end
end ModifiedNSE.WienerBootstrap
