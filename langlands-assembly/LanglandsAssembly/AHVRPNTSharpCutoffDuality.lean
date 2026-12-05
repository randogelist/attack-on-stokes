import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported BigOperators Interval

namespace LanglandsAssembly.AHVRPNTSharpCutoff

/-! Native construction of the compact-test duality provider. No additional
axiom, RH premise, or reconstruction input is used to construct the provider. -/

private theorem responsePoint_continuous (X : ℕ) :
    Continuous (responsePoint X) := by
  have he : responsePoint X = fun t : ℝ =>
      (((1 / 2 : ℝ) + width X : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp [responsePoint, point, Complex.mul_re, Complex.mul_im]
  rw [he]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem responsePoint_re_pos (X : ℕ) (t : ℝ) :
    0 < (responsePoint X t).re := by
  change 0 < 1 / 2 + width X
  have hw : 0 ≤ width X := inv_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

private theorem finitePrimeSum_continuous {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (fun t => primeSum χ X (responsePoint X t)) := by
  unfold primeSum
  apply continuous_finsetSum
  intro n hn
  by_cases h : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero h]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h
    exact continuous_const.div₀
      ((responsePoint_continuous X).const_cpow (Or.inl hn'))
      (fun t => Complex.cpow_ne_zero_iff.mpr (.inl hn'))

private theorem principalCorrection_continuous (X : ℕ) :
    Continuous (fun t : ℝ =>
      ∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-responsePoint X t)) := by
  by_cases hX : X = 0
  · subst X
    have hden : ∀ t : ℝ, -responsePoint 0 t + 1 ≠ 0 := by
      intro t h
      have hh := congrArg Complex.re h
      norm_num [responsePoint, point, width] at hh
    have he : (fun t : ℝ =>
        ∫ u in (1 : ℝ)..((0 : ℕ) : ℝ), (u : ℂ) ^ (-responsePoint 0 t)) =
        fun t : ℝ => (-1 : ℂ) / (-responsePoint 0 t + 1) := by
      funext t
      have hr : -1 < (-responsePoint 0 t).re := by
        norm_num [responsePoint, point, width]
      rw [integral_cpow (Or.inl hr)]
      simp [Complex.zero_cpow (hden t)]
    rw [he]
    exact continuous_const.div₀
      ((responsePoint_continuous 0).neg.add continuous_const) hden
  · have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show 1 ≤ X by omega)
    apply intervalIntegral.continuous_of_dominated_interval
      (μ := volume) (bound := fun _ : ℝ => (1 : ℝ))
    · intro t
      have hm : Measurable (fun u : ℝ => (u : ℂ) ^ (-responsePoint X t)) :=
        Complex.continuous_ofReal.measurable.pow measurable_const
      exact hm.aestronglyMeasurable
    · intro t
      apply Filter.Eventually.of_forall
      intro u hu
      rw [uIoc_of_le hX1] at hu
      have hu1 : 1 ≤ u := hu.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hu1)]
      apply Real.rpow_le_one_of_one_le_of_nonpos hu1
      rw [Complex.neg_re]
      exact neg_nonpos.mpr (responsePoint_re_pos X t).le
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro u hu
      rw [uIoc_of_le hX1] at hu
      have hu0 : 0 < u := zero_lt_one.trans hu.1
      exact (responsePoint_continuous X).neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))

private theorem correctedPrimeSum_continuous {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (fun t => correctedPrimeSum χ X (responsePoint X t)) := by
  unfold correctedPrimeSum
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact (finitePrimeSum_continuous χ X).sub (principalCorrection_continuous X)
  · simp only [if_neg hq, sub_zero]
    exact finitePrimeSum_continuous χ X

private theorem digamma_continuousAt_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hG : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have hh := congrArg Complex.re hm
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    change 0 < w.re at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hh
    linarith
  have hopen : IsOpen {w : ℂ | 0 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ Complex.Gamma z :=
    hG.analyticAt (hopen.mem_nhds hz)
  have hc : ContinuousAt (fun w : ℂ => deriv Complex.Gamma w / Complex.Gamma w) z :=
    ha.deriv.continuousAt.div ha.continuousAt (Complex.Gamma_ne_zero_of_re_pos hz)
  change ContinuousAt (fun w : ℂ => deriv Complex.Gamma w / Complex.Gamma w) z
  exact hc

private theorem completionCorrection_continuous {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (fun t => completionCorrection χ (responsePoint X t)) := by
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  have hp : 0 ≤ parity.re := by
    dsimp [parity]
    split_ifs <;> norm_num
  have ha : Continuous (fun t => (responsePoint X t + parity) / 2) :=
    ((responsePoint_continuous X).add continuous_const).div_const _
  have hd : Continuous (fun t => Complex.digamma ((responsePoint X t + parity) / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs := responsePoint_re_pos X t
    have hpos : 0 < ((responsePoint X t + parity) / 2).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
        Complex.add_re]
      positivity
    exact ContinuousAt.comp'
      (f := fun u : ℝ => (responsePoint X u + parity) / 2)
      (g := Complex.digamma) (x := t)
      (digamma_continuousAt_of_re_pos _ hpos) ha.continuousAt
  have hi : Continuous (fun t => (responsePoint X t)⁻¹) :=
    (responsePoint_continuous X).inv₀ (fun t h => by
      have hh := congrArg Complex.re h
      have hs := responsePoint_re_pos X t
      simp only [Complex.zero_re] at hh
      linarith)
  change Continuous (fun t =>
    (if q = 1 then (responsePoint X t)⁻¹ else 0) +
      (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
      Complex.digamma ((responsePoint X t + parity) / 2) / 2)
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact (hi.add continuous_const).add (hd.div_const _)
  · simp only [if_neg hq, zero_add]
    exact continuous_const.add (hd.div_const _)

/-- Genuine continuity of the frozen finite arithmetic response at every
cutoff, including the two initial cutoffs. -/
theorem AHVRPNT_APPROX_RESPONSE_CONTINUOUS {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Continuous (approxResponse χ X) :=
  Complex.continuous_re.comp
    ((completionCorrection_continuous χ X).sub (correctedPrimeSum_continuous χ X))

/-- The compact continuous tent equals one throughout [-T,T]. -/
def compactCutoff (T : ℝ) : TestFunction :=
  ⟨⟨fun t => max 0 (min 1 (T + 1 - |t|)), by fun_prop⟩, by
    change IsCompact (closure (Function.support (fun t : ℝ =>
      max 0 (min 1 (T + 1 - |t|)))))
    apply (isCompact_Icc : IsCompact (Icc (-(T + 1)) (T + 1))).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change max 0 (min 1 (T + 1 - |t|)) ≠ 0 at ht
    have hlt : |t| < T + 1 := by
      by_contra h
      have hs : T + 1 - |t| ≤ 0 := by linarith
      exact ht (max_eq_left ((min_le_right (1 : ℝ) _).trans hs))
    exact ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩⟩

theorem compactCutoff_nonneg (T t : ℝ) : 0 ≤ compactCutoff T t := by
  change 0 ≤ max 0 (min 1 (T + 1 - |t|))
  exact le_max_left _ _

theorem compactCutoff_eq_one (T t : ℝ) (ht : t ∈ Icc (-T) T) :
    compactCutoff T t = 1 := by
  have hab : |t| ≤ T := abs_le.mpr ht
  change max 0 (min 1 (T + 1 - |t|)) = 1
  rw [min_eq_left (show 1 ≤ T + 1 - |t| by linarith),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

def compactCutoffTest (T : ℝ) (g : BoundedContinuousFunction ℝ ℝ) : TestFunction :=
  ⟨⟨fun t => compactCutoff T t * g t,
    (compactCutoff T).continuous.mul g.continuous⟩,
    (compactCutoff T).hasCompactSupport.mul_right⟩

private theorem weighted_integrable (w : TestFunction) (r : ℝ → ℝ)
    (hr : Continuous r) : Integrable (fun t => w t * r t) :=
  (w.continuous.mul hr).integrable_of_hasCompactSupport w.hasCompactSupport.mul_right

private theorem weighted_test_integrable (w : TestFunction) (r : ℝ → ℝ)
    (hr : Continuous r) (g : BoundedContinuousFunction ℝ ℝ) :
    Integrable (fun t => g t * (w t * r t)) :=
  (g.continuous.mul (w.continuous.mul hr)).integrable_of_hasCompactSupport
    ((w.hasCompactSupport.mul_right : HasCompactSupport (fun t => w t * r t)).mul_left)

private def weightedLinear (w : TestFunction) (r : ℝ → ℝ) (hr : Continuous r) :
    BoundedContinuousFunction ℝ ℝ →ₗ[ℝ] ℝ where
  toFun g := Real.pi⁻¹ * ∫ t, g t * (w t * r t)
  map_add' g h := by
    change Real.pi⁻¹ * (∫ t, (g t + h t) * (w t * r t)) =
      Real.pi⁻¹ * (∫ t, g t * (w t * r t)) +
        Real.pi⁻¹ * (∫ t, h t * (w t * r t))
    rw [show (fun t => (g t + h t) * (w t * r t)) =
      (fun t => g t * (w t * r t) + h t * (w t * r t)) by
        funext t; ring,
      integral_add (weighted_test_integrable w r hr g)
        (weighted_test_integrable w r hr h)]
    ring
  map_smul' c g := by
    change Real.pi⁻¹ * (∫ t, (c * g t) * (w t * r t)) =
      c * (Real.pi⁻¹ * (∫ t, g t * (w t * r t)))
    rw [show (fun t => (c * g t) * (w t * r t)) =
      (fun t => c * (g t * (w t * r t))) by funext t; ring,
      integral_const_mul]
    ring

private theorem weightedLinear_bound (w : TestFunction) (r : ℝ → ℝ)
    (hr : Continuous r) (g : BoundedContinuousFunction ℝ ℝ) :
    ‖weightedLinear w r hr g‖ ≤
      (Real.pi⁻¹ * (∫ t, ‖w t * r t‖)) * ‖g‖ := by
  have hnorm := norm_integral_le_of_norm_le
    ((weighted_integrable w r hr).norm.const_mul ‖g‖)
    (f := fun t => g t * (w t * r t))
    (Filter.Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (BoundedContinuousFunction.norm_coe_le_norm g t) (norm_nonneg _)))
  change ‖Real.pi⁻¹ * (∫ t, g t * (w t * r t))‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  calc
    _ ≤ Real.pi⁻¹ * (∫ t, ‖g‖ * ‖w t * r t‖) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by rw [integral_const_mul]; ring

/-- The actual weighted integral as a continuous linear functional. -/
def compactWeightedCLM (w : TestFunction) (r : ℝ → ℝ) (hr : Continuous r) :
    BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ :=
  (weightedLinear w r hr).mkContinuous
    (Real.pi⁻¹ * ∫ t, ‖w t * r t‖)
    (weightedLinear_bound w r hr)

theorem compactWeightedCLM_apply (w : TestFunction) (r : ℝ → ℝ)
    (hr : Continuous r) (g : BoundedContinuousFunction ℝ ℝ) :
    compactWeightedCLM w r hr g =
      Real.pi⁻¹ * (∫ t, g t * (w t * r t)) := rfl

private theorem signBound (x ε : ℝ) (he : 0 < ε) :
    ‖x / (|x| + ε)‖ ≤ 1 := by
  have hd : 0 < |x| + ε := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  linarith

private def approximateSign (r : ℝ → ℝ) (hr : Continuous r)
    (ε : ℝ) (he : 0 < ε) : BoundedContinuousFunction ℝ ℝ := by
  let f : C(ℝ, ℝ) := ⟨fun t => r t / (|r t| + ε),
    hr.div₀ (hr.abs.add continuous_const) (fun t => ne_of_gt (by positivity))⟩
  refine BoundedContinuousFunction.mkOfBound f 2 ?_
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by
    have hx : ‖f x‖ ≤ 1 := signBound (r x) ε he
    have hy : ‖f y‖ ≤ 1 := signBound (r y) ε he
    linarith)

private theorem approximateSign_apply (r : ℝ → ℝ) (hr : Continuous r)
    (ε : ℝ) (he : 0 < ε) (t : ℝ) :
    approximateSign r hr ε he t = r t / (|r t| + ε) := rfl

private theorem approximateSign_norm_le (r : ℝ → ℝ) (hr : Continuous r)
    (ε : ℝ) (he : 0 < ε) : ‖approximateSign r hr ε he‖ ≤ 1 := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  rw [approximateSign_apply]
  exact signBound (r t) ε he

private theorem sign_error (x ε : ℝ) (he : 0 < ε) :
    |x| ≤ x / (|x| + ε) * x + ε := by
  have hd : 0 < |x| + ε := by positivity
  have hh : (|x| - ε) * (|x| + ε) ≤ x * x := by
    nlinarith [sq_abs x, sq_nonneg ε]
  have h := (le_div_iff₀ hd).2 hh
  calc
    |x| ≤ x * x / (|x| + ε) + ε := by linarith
    _ = _ := by ring

/-- Exact duality bound. The regularized-sign tests avoid any measurable-sign
discontinuity and no positivity of the original response is required. -/
theorem COMPACT_TEST_L1_LE_OPERATOR_NORM (r : ℝ → ℝ) (hr : Continuous r)
    (T : ℝ) :
    localL1 r T ≤ Real.pi * ‖compactWeightedCLM (compactCutoff T) r hr‖ := by
  let w := compactCutoff T
  let L := compactWeightedCLM w r hr
  change localL1 r T ≤ Real.pi * ‖L‖
  have hwi : Integrable (fun t => w t * |r t|) :=
    weighted_integrable w _ hr.abs
  have hcut : localL1 r T ≤ ∫ t, w t * |r t| := by
    unfold localL1
    calc
      (∫ t in Icc (-T) T, |r t|) = ∫ t in Icc (-T) T, w t * |r t| := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        change |r t| = w t * |r t|
        rw [show w t = 1 from compactCutoff_eq_one T t ht, one_mul]
      _ ≤ _ := setIntegral_le_integral hwi (Filter.Eventually.of_forall
        (fun t => mul_nonneg (compactCutoff_nonneg T t) (abs_nonneg _)))
  have hεbound : ∀ ε : ℝ, 0 < ε →
      localL1 r T ≤ Real.pi * ‖L‖ + ε * (∫ t, w t) := by
    intro ε he
    let g := approximateSign r hr ε he
    have hg := weighted_test_integrable w r hr g
    have hw : Integrable (fun t => ε * w t) := w.integrable.const_mul ε
    have hpoint : (fun t => w t * |r t|) ≤
        (fun t => g t * (w t * r t) + ε * w t) := by
      intro t
      calc
        w t * |r t| ≤ w t * (r t / (|r t| + ε) * r t + ε) :=
          mul_le_mul_of_nonneg_left (sign_error (r t) ε he) (compactCutoff_nonneg T t)
        _ = g t * (w t * r t) + ε * w t := by
          rw [show g t = r t / (|r t| + ε) from approximateSign_apply r hr ε he t]
          ring
    have hi := integral_mono hwi (hg.add hw) hpoint
    change (∫ t, w t * |r t|) ≤ (∫ t, g t * (w t * r t) + ε * w t) at hi
    rw [integral_add hg hw, integral_const_mul] at hi
    have heval : (∫ t, g t * (w t * r t)) = Real.pi * L g := by
      change _ = Real.pi * (Real.pi⁻¹ * (∫ t, g t * (w t * r t)))
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    have hop : ‖L g‖ ≤ ‖L‖ := by
      simpa only [mul_one] using
        L.le_opNorm_of_le (approximateSign_norm_le r hr ε he)
    have hupper : (∫ t, g t * (w t * r t)) ≤ Real.pi * ‖L‖ := by
      rw [heval]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact (le_abs_self (L g)).trans (by simpa only [Real.norm_eq_abs] using hop)
    exact hcut.trans (hi.trans (add_le_add hupper le_rfl))
  have hw0 : 0 ≤ ∫ t, w t := integral_nonneg (compactCutoff_nonneg T)
  by_contra hbad
  have hgap : 0 < localL1 r T - Real.pi * ‖L‖ :=
    sub_pos.mpr (lt_of_not_ge hbad)
  have hden : 0 < (∫ t, w t) + 1 := by linarith
  let ε := (localL1 r T - Real.pi * ‖L‖) / ((∫ t, w t) + 1)
  have he : 0 < ε := div_pos hgap hden
  have hmul : ε * ((∫ t, w t) + 1) = localL1 r T - Real.pi * ‖L‖ := by
    dsimp [ε]
    field_simp [hden.ne']
  have hb := hεbound ε he
  nlinarith only [hmul, hb, he]

/-- Supply the exact formerly external duality provider for the actual
sharp prime-power response. -/
def actualLocalDualityProvider {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) : LocalDualityProvider χ T where
  test := compactCutoffTest T
  functional X := compactWeightedCLM (compactCutoff T) (approxResponse χ X)
    (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ X)
  evaluate X g := by
    rw [compactWeightedCLM_apply]
    unfold primeStatistic weightedStatistic
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change g t * (compactCutoff T t * approxResponse χ X t) =
      (compactCutoff T t * g t) * approxResponse χ X t
    ring
  norm_control X := COMPACT_TEST_L1_LE_OPERATOR_NORM (approxResponse χ X)
    (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ X) T

/-- The reconstruction alone now supplies local L1 boundedness, without an
external LocalDualityProvider hypothesis. -/
theorem AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (h : SharpReconstruction χ) :
    LocalL1Bound χ :=
  AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS χ h (fun T _ => actualLocalDualityProvider χ T)

structure CharacterSharpCutoffProvidersWithoutDuality {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) where
  movingAbel : MovingAbelControl χ
  fixedTail : FixedAbscissaTailControl χ
  harmonicLift : HarmonicAnalyticLift χ
  normalization : ExactDirichletNormalization χ

def CharacterSharpCutoffProvidersWithoutDuality.expand {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (P : CharacterSharpCutoffProvidersWithoutDuality χ) :
    CharacterSharpCutoffProviders χ where
  duality T _ := actualLocalDualityProvider χ T
  movingAbel := P.movingAbel
  fixedTail := P.fixedTail
  harmonicLift := P.harmonicLift
  normalization := P.normalization

theorem AHVRPNT_SHARP_CUTOFF_TO_GRH_NATIVE_DUALITY
    (P : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → CharacterSharpCutoffProvidersWithoutDuality χ)
    (h : AHVRPNT_UNCONDITIONAL) :
    PoissonLelong.PrimitiveDirichletGRH :=
  AHVRPNT_SHARP_CUTOFF_TO_GRH (fun q _ χ hp => (P q χ hp).expand) h

end LanglandsAssembly.AHVRPNTSharpCutoff
