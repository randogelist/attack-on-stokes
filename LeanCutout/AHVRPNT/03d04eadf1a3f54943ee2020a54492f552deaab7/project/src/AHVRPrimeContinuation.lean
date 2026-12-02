import Mathlib.Analysis.Analytic.Order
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

/-- A nonzero analytic germ solving a scalar linear ODE cannot vanish at the
base point. At a zero differentiation lowers the order, while multiplication
by an analytic coefficient cannot lower it. -/
private theorem ne_zero_of_deriv_eq_mul {F G : ℂ → ℂ} {s : ℂ}
    (hF : AnalyticAt ℂ F s) (hG : AnalyticAt ℂ G s)
    (hfinite : analyticOrderAt F s ≠ ⊤) (hODE : deriv F =ᶠ[𝓝 s] F * G) : F s ≠ 0 := by
  intro hz
  have hn := hF.analyticOrderAt_ne_zero.mpr hz
  have hcast := (Nat.cast_analyticOrderNatAt hfinite).symm
  cases h : analyticOrderNatAt F s with
  | zero => exact hn (by simpa [h] using hcast)
  | succ n =>
    have ho : analyticOrderAt F s = (n : ℕ∞) + 1 := by simpa [h] using hcast
    have hd := analyticOrderAt_deriv_of_pos hF ho
    have he := analyticOrderAt_congr hODE
    rw [analyticOrderAt_mul hF hG] at he
    have hle : analyticOrderAt F s ≤ analyticOrderAt (deriv F) s := by
      rw [he]; exact le_self_add
    rw [ho, hd] at hle
    exact (not_lt_of_ge hle) (by exact_mod_cast Nat.lt_succ_self n)

/-- On a positive-width vertical line the finite arithmetic approximant varies
continuously with height. In the pole subtraction the integration variable
ranges over [1, X], where the base of the complex power is strictly positive. -/
theorem approxResponse_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℕ} (hX : 2 ≤ X) : Continuous (approxResponse χ X) := by
  have hp : Continuous (responsePoint X) := by
    change Continuous (fun t : ℝ => Complex.mk (1 / 2 + width X) t)
    simp only [Complex.mk_eq_add_mul_I]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc : Continuous (fun t => completionCorrection χ (responsePoint X t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hre : (1 / 2 : ℝ) < (responsePoint X t).re := by
      change 1 / 2 < 1 / 2 + width X
      linarith [width_pos hX]
    exact (correction_analyticAt χ hre).continuousAt.comp hp.continuousAt
  have hs : Continuous (primeSum χ X) := by
    change Continuous (fun s : ℂ => ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n)
    apply continuous_finsetSum
    intro n _
    by_cases hn : n = 0
    · simpa only [hn, LSeries.term_zero] using (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
    · simp only [LSeries.term_of_ne_zero hn]
      have hbase : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact continuous_const.div (continuous_iff_continuousAt.mpr
        (fun _ => continuousAt_const_cpow hbase)) (fun z => Complex.cpow_ne_zero_iff.mpr (.inl hbase))
  let g (z : ℂ) (u : ℝ) : ℂ := ((max 1 u : ℝ) : ℂ) ^ (-z)
  have hg : Continuous g.uncurry := by
    apply (Complex.continuous_ofReal.comp (continuous_const.max continuous_snd)).cpow continuous_fst.neg
    intro x
    exact Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left 1 x.2))
  have hi : Continuous (fun z : ℂ => ∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-z)) := by
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 1 X).congr
    intro z
    apply intervalIntegral.integral_congr
    intro u hu
    have h1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    rw [Set.uIcc_of_le h1] at hu
    simp [g, max_eq_right hu.1]
  have hcorrected : Continuous (correctedPrimeSum χ X) := by
    unfold correctedPrimeSum
    split
    · exact hs.sub hi
    · exact hs.sub continuous_const
  exact Complex.continuous_re.comp (hc.sub (hcorrected.comp hp))

private theorem fullMellin_eq_of_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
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
  let F := Character.completion χ
  let G := fun z => completionCorrection χ z - fullMellin χ z
  let U := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hF (z : ℂ) : AnalyticAt ℂ F z := (Character.completion_differentiable χ).analyticAt z
  have hG : AnalyticOnNhd ℂ G U := fun z hz => (correction_analyticAt χ hz).sub (hm z hz)
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hinit : deriv F =ᶠ[𝓝 (2 : ℂ)] F * G := by
    have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with z hz
    have hn := completion_ne_zero_of_one_lt_re χ hp hz
    change deriv F z = F z * (completionCorrection χ z - fullMellin χ z)
    rw [hEuler z hz, sub_sub_cancel]
    change deriv F z = F z * (deriv F z / F z)
    field_simp [show F z ≠ 0 from hn]
  have hODE : EqOn (deriv F) (F * G) U :=
    (show AnalyticOnNhd ℂ (deriv F) U from fun z _ => (hF z).deriv).eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (hF z).mul (hG z hz)) (_root_.convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
      (z₀ := (2 : ℂ)) (by norm_num [U]) hinit
  have hfinite : analyticOrderAt F s ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s hF).mp ht
    exact Character.completion_one_ne_zero χ (congrFun he 1)
  have hn := ne_zero_of_deriv_eq_mul (hF s) (hG s hs) hfinite
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) hODE)
  change fullMellin χ s = completionCorrection χ s - deriv F s / F s
  rw [hODE hs, Pi.mul_apply, mul_div_cancel_left₀ _ hn]
  simp [G]

/-- The exact centered transform recovers the logarithmic derivative throughout
the open half-plane, including at 1 for the primitive principal character. -/
theorem fullMellin_eq_correctedResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (L C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ t ∈ Ioi (1 : ℝ), ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t ^ (1 / 2 : ℝ))
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    fullMellin χ s = completionCorrection χ s - characterResponse χ s := by
  refine fullMellin_eq_of_euler χ hp L C hC hE ?_ hs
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

/-- The square-root/log-squared PNT for the centered twisted von Mangoldt
count. Writing log q and the small-cutoff constant inside L allows every
fixed conductor, including conductor one. -/
def RawCharacterEstimate {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ∈ Ioi (1 : ℝ),
    ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ)

theorem boundaryPrimeEstimate_of_characterPNT {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (h : RawCharacterEstimate χ) :
    BoundaryPrimeEstimate χ := by
  obtain ⟨L, C, hL, hC, hraw⟩ := h
  intro K hK
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let M : ℝ := 2 + |B|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : ∀ᶠ X : ℕ in atTop,
      ‖psiError χ X‖ ≤ C * (L + Real.log X)^2 * (X : ℝ)^(1/2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    exact hraw X (by change (1 : ℝ) < X; exact_mod_cast (show 1 < X by omega))
  have hT : ∀ᶠ X : ℕ in atTop, ∀ t ∈ Ioi (X : ℝ),
      ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    intro t ht
    exact hraw t (lt_of_le_of_lt (by exact_mod_cast hX : (1 : ℝ) ≤ X) ht)
  let A := C * (L+1)^2
  let D := M*C*(L^2+4*L+5)
  refine ⟨A + D, by dsimp [A, D]; positivity, ?_⟩
  filter_upwards [eventually_mellin_endpoint_bound hL hC hE,
      eventually_scaled_mellin_tail_bound hL hC hM hT,
      eventually_ge_atTop (2 : ℕ), width_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)]
    with X hA hD hX hsmall
  change width X < 1 at hsmall
  intro t ht
  let s := responsePoint X t
  have hσ : s.re = 1/2 + width X := rfl
  have hσpos : (1/2 : ℝ) < s.re := by rw [hσ]; linarith [width_pos hX]
  have hs0 : 0 < s.re := lt_trans (by norm_num) hσpos
  have hsM : ‖s‖ ≤ M := by
    apply (Complex.norm_le_abs_re_add_abs_im s).trans
    rw [abs_of_pos hs0, hσ]
    change 1/2 + width X + |t| ≤ 2 + |B|
    have htB : |t| ≤ B := hB t ht
    linarith only [htB, le_abs_self B, hsmall]
  have hId := fullMellin_eq_correctedResponse χ hp L C hC hraw hσpos
  have hint : IntegrableOn (mellinIntegrand χ s) (Ioi (1 : ℝ)) := by
    exact mellinIntegrand_integrable_of_sqrtLogSquared L C hσpos (psiError_measurable χ) hraw
  have hdecomp := correctedPrimeSum_sub_fullMellin χ (show 1 ≤ X by omega) hs0 hint
  have hreal : approxResponse χ X t - exactResponse χ X t =
      -(correctedPrimeSum χ X s - fullMellin χ s).re := by
    change (completionCorrection χ s - correctedPrimeSum χ X s).re -
      (characterResponse χ s).re = _
    rw [hId]
    simp only [Complex.sub_re]
    ring
  rw [hreal, abs_neg]
  calc
    _ ≤ ‖correctedPrimeSum χ X s - fullMellin χ s‖ := Complex.abs_re_le_norm _
    _ ≤ ‖(X : ℂ)^(-s) * psiError χ X‖ +
        ‖s * ∫ u in Ioi (X : ℝ), mellinIntegrand χ s u‖ := by
      rw [hdecomp]
      exact norm_sub_le _ _
    _ ≤ A * primeTailRate 5 X + D * primeTailRate 5 X :=
      add_le_add (hA s hσ) (hD s hσ hsM)
    _ = _ := (add_mul _ _ _).symm

end AHVR.PrimeReconstruction
