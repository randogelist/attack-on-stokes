import AHVRPrimeMellin
import AHVRPrimeEuler
import AHVRPrimeGrowth
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Convex

/-! Analytic continuation of the centered prime-counting transform from
the Euler half-plane to the open half-plane right of the critical line. -/

noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace AHVR.PrimeReconstruction

private theorem indicator_mellin_eq (E : ℝ → ℂ) (s : ℂ) :
    mellin ((Ioi (1 : ℝ)).indicator E) (-s) =
      ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-(s + 1)) := by
  have he : -s - 1 = -(s + 1) := by ring
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • (Ioi (1 : ℝ)).indicator E t) =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => E t * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [ht, he, smul_eq_mul, mul_comm]
  rw [mellin, hf, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

private theorem indicator_growth {E : ℝ → ℂ} (L C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ t ∈ Ioi (1 : ℝ), ‖E t‖ ≤ C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ))
    (r : ℝ) (hr : 1 / 2 < r) :
    (Ioi (1 : ℝ)).indicator E =O[atTop] (fun t : ℝ => t ^ r) := by
  have hraw : (Ioi (1 : ℝ)).indicator E =O[atTop]
      (fun t : ℝ => (Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) := by
    apply IsBigO.of_bound (4 * C)
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop |L|] with t ht hlog
    have ht0 := zero_lt_one.trans ht
    have hw := Real.rpow_nonneg ht0.le (1 / 2 : ℝ)
    have hlog' := abs_le.mp hlog
    have hsq : (L + Real.log t) ^ 2 ≤ (2 * Real.log t) ^ 2 :=
      sq_le_sq' (by linarith [hlog'.1, abs_nonneg L]) (by linarith [hlog'.2])
    rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
    calc
      _ ≤ C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ) := hE t ht
      _ ≤ C * (2 * Real.log t) ^ 2 * t ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC) hw
      _ = _ := by ring
  have hlog : (fun t : ℝ => (Real.log t) ^ 2) =O[atTop] (fun t : ℝ => t ^ (r - 1 / 2)) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (sub_pos.mpr hr)).isBigO
  apply hraw.trans
  refine (hlog.mul (isBigO_refl (fun t : ℝ => t ^ (1 / 2 : ℝ)) atTop)).congr'
    (.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (Real.rpow_add ht (r - 1 / 2) (1 / 2)).symm.trans (by rw [sub_add_cancel])

private theorem centered_mellin_differentiableAt {E : ℝ → ℂ} (L C : ℝ)
    (hC : 0 ≤ C) (hm : Measurable E)
    (hE : ∀ t ∈ Ioi (1 : ℝ), ‖E t‖ ≤ C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ =>
      ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-(z + 1))) s := by
  let B := (Ioi (1 : ℝ)).indicator E
  let r := (1 / 2 + s.re) / 2
  have hmajor : ContinuousOn (fun t : ℝ => C * (L + Real.log t)^2 * t ^ (1 / 2 : ℝ))
      (Ioi (0 : ℝ)) := by
    intro t ht
    have hlt : 0 < t := ht
    exact ((continuousAt_const.mul
      ((continuousAt_const.add (Real.continuousAt_log hlt.ne')).pow 2)).mul
      (Real.continuousAt_rpow_const t (1 / 2 : ℝ) (.inl hlt.ne'))).continuousWithinAt
  have hloc : LocallyIntegrableOn B (Ioi (0 : ℝ)) := by
    refine (hmajor.locallyIntegrableOn measurableSet_Ioi).mono
      (hm.indicator measurableSet_Ioi).aestronglyMeasurable (.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [show B t = E t by simp [B, ht], Real.norm_eq_abs]
      exact (hE t ht).trans (le_abs_self _)
    · rw [show B t = 0 by simp [B, ht], norm_zero]
      exact norm_nonneg _
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-r))) := by
    simpa only [neg_neg] using indicator_growth L C hC hE r (by dsimp [r]; linarith)
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-((-s).re - 1))) := by
    apply IsBigO.of_bound 1
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hsmall] with t ht
    have ht' : t ∉ Ioi (1 : ℝ) := fun h => (not_lt_of_ge ht.le) h
    rw [show B t = 0 by simp [B, ht'], norm_zero, one_mul]
    exact norm_nonneg _
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s)
    (a := -r) (b := (-s).re - 1) hloc htop
    (by simp only [Complex.neg_re]; dsimp [r]; linarith) hbot (by linarith)
  have heq : (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-(z + 1))) =
      (fun z : ℂ => mellin B (-z)) :=
    funext fun z => (indicator_mellin_eq E z).symm
  rw [heq]
  exact hd.comp s differentiableAt_id.neg

private theorem correction_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) : AnalyticAt ℂ (completionCorrection χ) s := by
  classical
  let κ : ℂ := if χ.Even then 0 else 1
  have hκ : 0 ≤ κ.re := by dsimp [κ]; split <;> norm_num
  have hpos : 0 < ((s + κ) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    linarith
  have hGamma : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    refine (Complex.differentiableAt_Gamma z (fun n he => ?_)).differentiableWithinAt
    have hn := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at hn
    change 0 < z.re at hz
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hG := hGamma ((s + κ) / 2) hpos
  have hd : AnalyticAt ℂ Complex.digamma ((s + κ) / 2) :=
    hG.deriv.div hG (Complex.Gamma_ne_zero_of_re_pos hpos)
  have harg : AnalyticAt ℂ (fun z : ℂ => (z + κ) / 2) s :=
    (analyticAt_id.add analyticAt_const).div_const
  have hdarg : AnalyticAt ℂ (fun z : ℂ => Complex.digamma ((z + κ) / 2)) s :=
    hd.comp (f := fun z : ℂ => (z + κ) / 2) (x := s) harg
  have hpole : AnalyticAt ℂ (fun z : ℂ => if q = 1 then z⁻¹ else 0) s := by
    by_cases hq : q = 1
    · simp only [if_pos hq]
      exact analyticAt_inv (𝕜 := ℂ) (Complex.ne_zero_of_re_pos (by linarith : 0 < s.re))
    · simpa only [if_neg hq] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) s)
  change AnalyticAt ℂ (fun z : ℂ => (if q = 1 then z⁻¹ else 0) +
    (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 + Complex.digamma ((z + κ) / 2) / 2) s
  exact (hpole.add analyticAt_const).add hdarg.div_const

private theorem fullMellin_eq_of_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (L C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ t ∈ Ioi (1 : ℝ), ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t ^ (1 / 2 : ℝ))
    (hEuler : ∀ z : ℂ, 1 < z.re → fullMellin χ z = completionCorrection χ z - characterResponse χ z)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    fullMellin χ s = completionCorrection χ s - characterResponse χ s := by
  have hm : AnalyticOnNhd ℂ (fullMellin χ) {z : ℂ | (1 / 2 : ℝ) < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    change DifferentiableWithinAt ℂ (fun w : ℂ => principalIndicator q + w *
      ∫ t in Ioi (1 : ℝ), psiError χ t * (t : ℂ) ^ (-(w + 1))) _ z
    exact ((differentiableAt_const (principalIndicator q)).add (differentiableAt_id.mul
      (centered_mellin_differentiableAt L C hC (psiError_measurable χ) hE hz))).differentiableWithinAt
  have hresp : AnalyticOnNhd ℂ (fun z => completionCorrection χ z - characterResponse χ z)
      {z : ℂ | (1 / 2 : ℝ) < z.re} := by
    intro z hz
    have hF := (Character.completion_differentiable χ).analyticAt z
    exact (correction_analyticAt χ hz).sub
      (hF.deriv.div hF (Character.completion_ne_zero_right χ hz))
  have hinit : fullMellin χ =ᶠ[𝓝 (2 : ℂ)] (fun z => completionCorrection χ z - characterResponse χ z) := by
    have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with z hz
    exact hEuler z hz
  exact hm.eqOn_of_preconnected_of_eventuallyEq hresp
    (_root_.convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num) hinit hs

/-- The exact centered transform recovers the logarithmic derivative throughout
the open half-plane, including at 1 for the primitive principal character. -/
theorem fullMellin_eq_correctedResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (L C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ t ∈ Ioi (1 : ℝ), ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    fullMellin χ s = completionCorrection χ s - characterResponse χ s := by
  refine fullMellin_eq_of_euler χ L C hC hE ?_ hs
  intro z hz
  have hr : (1 / 2 : ℝ) < z.re := by linarith
  have hi : IntegrableOn (mellinIntegrand χ z) (Ioi (1 : ℝ)) :=
    mellinIntegrand_integrable_of_sqrtLogSquared L C hr (psiError_measurable χ) hE
  have he := endpoint_tendsto_zero_of_sqrtLogSquared L C (s := z) hr
    ((eventually_gt_atTop (1 : ℝ)).mono (fun x hx => hE x hx))
  have hb : Tendsto (fun X : ℕ => (X : ℂ) ^ (-z) * psiError χ X) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_natCast] using he.comp tendsto_natCast_atTop_atTop
  have hright := fullMellin_eq_euler χ hz hi hb
  rw [hright, characterResponse_euler χ hp hz, neg_div]
  abel

end AHVR.PrimeReconstruction
