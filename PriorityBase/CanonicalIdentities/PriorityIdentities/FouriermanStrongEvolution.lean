import PriorityIdentities.FouriermanHeatGenerator

namespace Mejor.Fourierman
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
variable {d : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)
local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Projected convection with no heat lag. -/
def fouriermanBareConvection (F H : Lp V 1 μ) (x : G) : V :=
  ∫ y, (Complex.I * inner ℂ (wave x) (F y)) • (ℂ ∙ wave x)ᗮ.starProjection (H (x-y)) ∂μ

omit [μ.IsAddRightInvariant] in
include hw in
theorem fourierman_bare_measurable (F H : Lp V 1 μ) :
    StronglyMeasurable (fouriermanBareConvection μ wave F H) := by
  apply StronglyMeasurable.integral_prod_right' (f := fun z : G × G =>
    (Complex.I * inner ℂ (wave z.1) (F z.2)) • (ℂ ∙ wave z.1)ᗮ.starProjection (H (z.1-z.2)))
  simp_rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton]
  apply Measurable.stronglyMeasurable
  fun_prop (disch := exact (Lp.stronglyMeasurable _).measurable)

private theorem lag_eq (F H : Lp V 1 μ) {b : ℝ} (hb : 0 < b) :
    ⇑(fouriermanHeatL1Bilinear μ wave hw b hb F H) =ᵐ[μ]
      fun ξ => Real.exp (-b*‖wave ξ‖^2) • fouriermanBareConvection μ wave F H ξ := by
  filter_upwards [fourierman_heatL1Bilinear_ae μ wave hw b hb F H] with ξ he
  rw [he,fouriermanProjectedHeatConvolution,integral_smul]
  rfl

include hw in
/-- A weighted Young inequality for the actual unlagged projected convection.
The two input weights absorb the one spatial derivative in its Fourier symbol. -/
theorem fourierman_bare_weight_estimate (qWeight w : G → ℝ)
    (hqWeight : Measurable qWeight) (hn : ∀ x, 0 ≤ qWeight x)
    (kernel : ∀ x y, qWeight x * ‖wave x‖ ≤ w y * w (x-y))
    (F H : Lp V 1 μ) (hF : Integrable (fun y => w y * ‖F y‖) μ)
    (hH : Integrable (fun y => w y * ‖H y‖) μ) :
    let q := fun x => qWeight x * ‖fouriermanBareConvection μ wave F H x‖
    Integrable q μ ∧ (∫ x, q x ∂μ) ≤
      (∫ y, w y * ‖F y‖ ∂μ) * ∫ y, w y * ‖H y‖ ∂μ := by
  intro q
  let L := ContinuousLinearMap.mul ℝ ℝ
  let f := fun y => w y * ‖F y‖
  let g := fun y => w y * ‖H y‖
  let B := convolution f g L μ
  have hb : Integrable B μ := hF.integrable_convolution L hH
  have he : ∀ᵐ x ∂μ, q x ≤ B x := by
    filter_upwards [hF.ae_convolution_exists L hH] with x hi
    have hx := hn x
    let P := (ℂ ∙ wave x)ᗮ
    let k := fun y => (Complex.I * inner ℂ (wave x) (F y)) • P.starProjection (H (x-y))
    change qWeight x * ‖∫ y, k y ∂μ‖ ≤ B x
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => mul_nonneg (by positivity) (norm_nonneg _))) hi
    apply Eventually.of_forall
    intro y
    have hP := (P.starProjection.le_opNorm (H (x-y))).trans
      ((mul_le_mul_of_nonneg_right P.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))
    dsimp only [k]
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul]
    calc
      _ ≤ qWeight x * ((‖wave x‖*‖F y‖)*‖H (x-y)‖) := by
        gcongr
        exact norm_inner_le_norm _ _
      _ = (qWeight x*‖wave x‖) * (‖F y‖*‖H (x-y)‖) := by ring
      _ ≤ (w y*w (x-y)) * (‖F y‖*‖H (x-y)‖) := mul_le_mul_of_nonneg_right (kernel x y) (by positivity)
      _ = _ := by change _ = (w y * ‖F y‖) * (w (x-y) * ‖H (x-y)‖); ring
  have hq : Integrable q μ := by
    apply hb.mono' (by
      dsimp only [q]
      exact hqWeight.aestronglyMeasurable.mul
        (fourierman_bare_measurable μ wave hw F H).norm.aestronglyMeasurable)
    filter_upwards [he] with x hx
    simpa only [q, Real.norm_of_nonneg (mul_nonneg (hn x) (norm_nonneg _))] using hx
  exact ⟨hq,(integral_mono_ae hq hb he).trans_eq (integral_convolution L hF hH)⟩

include hw in
/-- Two sixth half-moments bound the bare convection and its second
wave moment, uniformly as the heat lag goes to zero. -/
theorem fourierman_bare_convection_moment (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (F H : Lp V 1 μ)
    (hF : Integrable (fun ξ => fouriermanWienerWeight wave 6 ξ * ‖F ξ‖) μ)
    (hH : Integrable (fun ξ => fouriermanWienerWeight wave 6 ξ * ‖H ξ‖) μ) :
    let q := fun x => (1+‖wave x‖^2) * ‖fouriermanBareConvection μ wave F H x‖
    Integrable q μ ∧ (∫ x, q x ∂μ) ≤
      (∫ ξ, fouriermanWienerWeight wave 6 ξ * ‖F ξ‖ ∂μ) * ∫ ξ, fouriermanWienerWeight wave 6 ξ * ‖H ξ‖ ∂μ := by
  intro q
  let w := fouriermanWienerWeight wave 6
  have wk (x : G) : (1+‖wave x‖)^3 ≤ w x := by
    change _ ≤ (1+Real.sqrt ‖wave x‖)^6
    rw [show (6:ℕ) = 2*3 by decide,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Real.sq_sqrt (norm_nonneg (wave x)),Real.sqrt_nonneg ‖wave x‖]
  have kernel (x y : G) : (1+‖wave x‖^2) * ‖wave x‖ ≤ w y * w (x-y) := by
    calc
      _ ≤ (1+‖wave x‖)^3 := by nlinarith only [norm_nonneg (wave x),sq_nonneg ‖wave x‖]
      _ ≤ ((1+‖wave y‖)*(1+‖wave (x-y)‖))^3 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [hsub x y,mul_nonneg (norm_nonneg (wave y)) (norm_nonneg (wave (x-y)))]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul (wk y) (wk (x-y)) (by positivity) ((by positivity : 0 ≤ (1+‖wave y‖)^3).trans (wk y))
  exact fourierman_bare_weight_estimate μ wave hw (fun ξ => 1+‖wave ξ‖^2) w
    (measurable_const.add (hw.norm.pow_const 2)) (fun ξ => add_nonneg zero_le_one (sq_nonneg _)) kernel F H hF hH

/-- Quantitative removal of the heat factor in the actual nonlinear
amplitude. The estimate uses its integrable second wave moment. -/
private theorem remove_lag (F H Z : Lp V 1 μ)
    (hz : ⇑Z =ᵐ[μ] fouriermanBareConvection μ wave F H) {b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun x => (1+‖wave x‖^2) * ‖Z x‖) μ) :
    ‖fouriermanHeatL1Bilinear μ wave hw b hb F H - Z‖ ≤ b * ∫ x, (1+‖wave x‖^2) * ‖Z x‖ ∂μ := by
  let Q := fouriermanHeatL1Bilinear μ wave hw b hb F H
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply integral_mono_ae (L1.integrable_coeFn _).norm (hi.const_mul b)
  filter_upwards [Lp.coeFn_sub Q Z,lag_eq μ wave hw F H hb,hz] with x hd hq hZ
  change (Q-Z) x = _ at hd
  change Q x = _ at hq
  rw [hd,Pi.sub_apply,hq,← hZ]
  let g := Real.exp (-b*‖wave x‖^2)
  change ‖g • Z x - Z x‖ ≤ _
  rw [show g • Z x - Z x = (g-1) • Z x by rw [sub_smul,one_smul],norm_smul]
  have h₁ : g ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
  have h₂ := Real.add_one_le_exp (-b*‖wave x‖^2)
  change _ ≤ g at h₂
  rw [Real.norm_of_nonpos (sub_nonpos.mpr h₁),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The undamped projected convection along the actual mild solution is
time-continuous in Wiener norm. The heat-lag error is uniformly linear
in the lag on each compact interval of positive elapsed times. -/
theorem fourierman_mild_bare_convection (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U) :
    let F := fouriermanUnweight U
    ∃ Z : ℝ → Lp V 1 μ, ContinuousOn Z (Ioc 0 h) ∧
      (∀ t ∈ Ioc 0 h, ⇑(Z t) =ᵐ[μ] fouriermanBareConvection μ wave (F t) (F t)) ∧
      ∀ a ∈ Ioc 0 h, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a h, ∀ b : ℝ, ∀ hb : 0 < b,
        ‖fouriermanHeatL1Bilinear μ wave hw b hb (F t) (F t) - Z t‖ ≤ b*B := by
  intro F
  let raw := fun t => fouriermanBareConvection μ wave (F t) (F t)
  let q := fun t ξ => (1+‖wave ξ‖^2) * ‖raw t ξ‖
  have Bq (a : ℝ) (ha : a ∈ Ioc 0 h) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a h, Integrable (q t) μ ∧ ∫ ξ, q t ξ ∂μ ≤ B := by
    obtain ⟨B,hB,H⟩ := fourierman_mild_wiener_moments μ wave hw hsub hν hh f A U hfree hfix 6 ha.1 ha.2
    refine ⟨B*B,mul_nonneg hB hB,fun t ht => ?_⟩
    have hF := H t ht
    have hr := fourierman_bare_convection_moment μ wave hw hsub (F t) (F t) hF.1 hF.1
    refine ⟨hr.1,hr.2.trans (mul_le_mul hF.2 hF.2 ?_ hB)⟩
    apply integral_nonneg
    intro ξ
    unfold fouriermanWienerWeight
    positivity
  have hi (t : ℝ) (ht : t ∈ Ioc 0 h) : Integrable (raw t) μ := by
    obtain ⟨_,_,H⟩ := Bq t ht
    apply (H t ⟨le_rfl,ht.2⟩).1.mono' (fourierman_bare_measurable μ wave hw _ _).aestronglyMeasurable
    exact Eventually.of_forall (fun ξ => le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
  let Z := fun t => if ht : t ∈ Ioc 0 h then (hi t ht).toL1 (raw t) else 0
  have he (t : ℝ) (ht : t ∈ Ioc 0 h) : ⇑(Z t) =ᵐ[μ] raw t := by
    simp only [Z,dif_pos ht]
    exact (hi t ht).coeFn_toL1
  let Q := fun (b : ℝ) (hb : 0 < b) t => fouriermanHeatL1Bilinear μ wave hw b hb (F t) (F t)
  have est (a : ℝ) (ha : a ∈ Ioc 0 h) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a h, ∀ b : ℝ, ∀ hb : 0 < b,
      ‖Q b hb t - Z t‖ ≤ b*B := by
    obtain ⟨B,hB,H⟩ := Bq a ha
    refine ⟨B,hB,fun t ht b hb => ?_⟩
    have hz := he t ⟨ha.1.trans_le ht.1,ht.2⟩
    have eqw : (fun x => (1+‖wave x‖^2)*‖Z t x‖) =ᵐ[μ] q t := hz.mono (fun x hx => by dsimp [q]; rw [hx])
    have e := remove_lag μ wave hw (F t) (F t) (Z t) hz hb ((H t ht).1.congr eqw.symm)
    rw [integral_congr_ae eqw] at e
    exact e.trans (mul_le_mul_of_nonneg_left (H t ht).2 hb.le)
  refine ⟨Z,?_,he,est⟩
  intro t ht
  let a := t/2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  obtain ⟨B,hB,H⟩ := est a ⟨ha,hat.le.trans ht.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := ε/(4*(B+1))
  have hb : 0 < b := by dsimp [b]; positivity
  have small : b*B ≤ ε/4 := by
    have h₁ : b * (4*(B+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h₁,hb.le]
  have hF := fourierman_unweight_continuousOn U t ht
  have cont : ContinuousWithinAt (Q b hb) (Ioc 0 h) t :=
    ((fouriermanHeatL1Bilinear μ wave hw b hb).continuous.continuousAt.comp_continuousWithinAt hF).clm_apply hF
  have ev := Metric.tendsto_nhds.mp cont (ε/2) (by positivity)
  have evA : Ioi a ∈ 𝓝[Ioc 0 h] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)
  filter_upwards [ev,self_mem_nhdsWithin,evA] with s hst hs has
  have h₁ := H s ⟨has.le,hs.2⟩ b hb
  have h₂ := H t ⟨hat.le,ht.2⟩ b hb
  have d₁ := dist_triangle (Z s) (Q b hb s) (Z t)
  have d₂ := dist_triangle (Q b hb s) (Q b hb t) (Z t)
  rw [dist_comm (Z s) (Q b hb s)] at d₁
  simp only [dist_eq_norm] at d₁ d₂ hst ⊢
  linarith

private theorem lagged_average {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (U : FouriermanPath h (Lp V 1 μ)) (D : ℝ → Lp V 1 μ)
    (hc : ContinuousOn D (Ioc 0 h)) (s : ℝ) (hs : s ∈ Ioo 0 h) {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ t ∈ Icc s h, ∀ b : ℝ, ∀ hb : 0 < b,
      ‖fouriermanHeatL1Bilinear μ wave hw b hb (fouriermanUnweight U t) (fouriermanUnweight U t) - D t‖ ≤ b*B) :
    let F := fouriermanUnweight U
    Tendsto (fun r : ℝ => r⁻¹ • ∫ q in s..s+r, fouriermanLaggedConvection μ wave hw hν (s+r) F F q)
      (𝓝[>] 0) (𝓝 (D s)) := by
  intro F
  let J := fun r => fouriermanLaggedConvection μ wave hw hν (s+r) F F
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousWithinAt_iff.mp (hc s ⟨hs.1,hs.2.le⟩) (ε/4) (by positivity)
  have size : ∀ᶠ r in 𝓝[>] (0:ℝ), r < min (h-s) (min δ (ε/(4*(ν*B+1)))) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min (sub_pos.mpr hs.2) (lt_min hδ (by positivity))))
  filter_upwards [self_mem_nhdsWithin,size] with r hr hsmall
  have hr' : 0 < r := hr
  have hsh : s+r ≤ h := by linarith [(lt_min_iff.mp hsmall).1]
  have hrδ := (lt_min_iff.mp (lt_min_iff.mp hsmall).2).1
  have hrB := (lt_div_iff₀ (by positivity : 0 < 4*(ν*B+1))).mp (lt_min_iff.mp (lt_min_iff.mp hsmall).2).2
  have sr : s ≤ s+r := le_add_of_nonneg_right hr'.le
  have hi := (fourierman_elapsed_duhamel μ wave hw hν hh U U ⟨s+r,by linarith [hs.1],hsh⟩).1.mono_set'
    (c := s) (d := s+r) (by rw [uIoc_of_le sr,uIoc_of_le (hs.1.le.trans sr)]; exact Ioc_subset_Ioc_left hs.1.le)
  have err : ‖∫ q in s..s+r, J r q - D s‖ ≤ (ε/2) * |s+r-s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [volume.ae_ne (s+r)] with q hne hq
    rw [uIoc_of_le sr] at hq
    have hqt := lt_of_le_of_ne hq.2 hne
    have est := H q ⟨hq.1.le,hq.2.trans hsh⟩ (ν*(s+r-q)) (mul_pos hν (sub_pos.mpr hqt))
    have hj : ‖J r q - D q‖ ≤ (ν*(s+r-q))*B := by simpa only [J,fouriermanLaggedConvection,dif_pos hqt] using est
    have d := Hδ (show q ∈ Ioc 0 h from ⟨hs.1.trans hq.1,hq.2.trans hsh⟩)
      (show dist q s < δ by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq.1)]; linarith [hq.2])
    rw [dist_eq_norm] at d
    have hb' : (ν*(s+r-q))*B ≤ (ν*r)*B := by gcongr; linarith [hq.1]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (D q) _).trans (by nlinarith only [hj,d,hb',hrB,hr'.le])
  have eqn : r⁻¹ • (∫ q in s..s+r, J r q) - D s = r⁻¹ • (∫ q in s..s+r, J r q - D s) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,add_sub_cancel_left,smul_sub,inv_smul_smul₀ hr'.ne']
  change dist (r⁻¹ • (∫ q in s..s+r, J r q)) (D s) < ε
  rw [dist_eq_norm,eqn,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr'.le)]
  rw [add_sub_cancel_left,abs_of_pos hr'] at err
  calc
    _ ≤ r⁻¹ * ((ε/2)*r) := mul_le_mul_of_nonneg_left err (inv_nonneg.mpr hr'.le)
    _ = ε/2 := by field_simp
    _ < ε := by linarith

private theorem differentiable_of_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ} (F R : ℝ → E) (hF : ContinuousOn F (Ioc 0 h)) (hR : ContinuousOn R (Ioc 0 h))
    (hr : ∀ t ∈ Ioo 0 h, HasDerivWithinAt F (R t) (Ici t) t) (t : ℝ) (ht : t ∈ Ioo 0 h) :
    HasDerivAt F (R t) t := by
  let a := t/2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have hah := hat.le.trans ht.2.le
  let C := fun x => R (max a (min h x))
  have hc : Continuous C := hR.comp_continuous (by fun_prop)
    (fun x => ⟨ha.trans_le (le_max_left _ _),max_le hah (min_le_left _ _)⟩)
  have he (x : ℝ) (hx : x ∈ Icc a h) : C x = R x := by simp only [C,min_eq_right hx.2,max_eq_right hx.1]
  let P := fun x => F a + ∫ y in a..x, C y
  have hp (x : ℝ) : HasDerivAt P (C x) x := (hc.integral_hasStrictDerivAt a x).hasDerivAt.const_add _
  have inc : Icc a h ⊆ Ioc 0 h := fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩
  have eqn : ∀ x ∈ Icc a h, F x = P x := eq_of_has_deriv_right_eq
    (fun x hx => hr x ⟨ha.trans_le hx.1,hx.2⟩)
    (fun x hx => he x ⟨hx.1,hx.2.le⟩ ▸ (hp x).hasDerivWithinAt)
    (hF.mono inc) (continuous_iff_continuousAt.mpr (fun x => (hp x).continuousAt)).continuousOn (by simp [P])
  rw [← he t ⟨hat.le,ht.2.le⟩]
  apply (hp t).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hat ht.2] with x hx
  exact eqn x hx

/-- At every interior positive restart time the mild velocity satisfies
the strong Wiener-space evolution equation. Both the viscous term and the
undamped projected convection are continuous functions of physical time. -/
theorem fourierman_mild_strong_evolution (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U) :
    let F := fouriermanUnweight U
    ∃ Z D : ℝ → Lp V 1 μ, ContinuousOn Z (Ioc 0 h) ∧ ContinuousOn D (Ioc 0 h) ∧
      (∀ t ∈ Ioc 0 h, (⇑(Z t) =ᵐ[μ] fun ξ => (-(ν*‖wave ξ‖^2)) • F t ξ) ∧
        (⇑(D t) =ᵐ[μ] fouriermanBareConvection μ wave (F t) (F t))) ∧
      ∀ t ∈ Ioo 0 h, HasDerivAt F (Z t - D t) t := by
  intro F
  obtain ⟨Z,hZ,HZ⟩ := fourierman_mild_heat_generator μ wave hw hsub hν hh f A U hfree hfix
  obtain ⟨D,hD,HD,est⟩ := fourierman_mild_bare_convection μ wave hw hsub hν hh f A U hfree hfix
  refine ⟨Z,D,hZ,hD,fun t ht => ⟨(HZ t ht).1,HD t ht⟩,?_⟩
  apply differentiable_of_right F (fun t => Z t - D t) (fourierman_unweight_continuousOn U) (hZ.sub hD)
  intro s hs
  have hsc : s ∈ Ioc 0 h := ⟨hs.1,hs.2.le⟩
  obtain ⟨B,hB,H⟩ := est s hsc
  have ha := lagged_average μ wave hw hν hh U D hD s hs hB H
  have hz := (HZ s hsc).2
  have limit : Tendsto (fun r : ℝ => r⁻¹ • (F (s+r) - F s)) (𝓝[>] 0) (𝓝 (Z s - D s)) := by
    apply (hz.sub ha).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))] with r hr hsmall
    have hr' : 0 < r := hr
    have ht : s+r ∈ Ioc 0 h := ⟨by linarith [hs.1],by linarith [show r < h-s from hsmall]⟩
    have shift := fourierman_mild_time_shift μ wave hw hν hh f A U hfree hfix ⟨s,hsc⟩ ⟨s+r,ht⟩ (by dsimp; linarith)
    dsimp only [Subtype.coe_mk] at shift
    simp only [add_sub_cancel_left] at shift
    simp only [max_eq_left (mul_nonneg hν.le hr'.le)]
    change _ = r⁻¹ • (fouriermanUnweight U (s+r) - F s)
    rw [shift,← smul_sub]
    congr 1
    abel
  have hset : Ici s \ {s} = Ioi s := by
    ext x
    change (s ≤ x ∧ x ≠ s) ↔ s < x
    exact ⟨fun ⟨hx,hn⟩ => lt_of_le_of_ne hx (Ne.symm hn), fun hx => ⟨hx.le,hx.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,hset]
  have eqf : 𝓝[>] s = Filter.map (fun r : ℝ => s+r) (𝓝[>] 0) := by simp
  rw [eqf,tendsto_map'_iff]
  simpa only [Function.comp_def,slope_def_module,add_sub_cancel_left] using limit

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_bare_convection_moment
#print axioms Mejor.Fourierman.fourierman_mild_bare_convection
#print axioms Mejor.Fourierman.fourierman_mild_strong_evolution
