import MeasuremanTorus
import MethbokeAddon.WeakFouriermanB.StrongContinuation
import MethbokeAddon.WeakFouriermanB.HomogeneousBudget
import MethbokeAddon.FDSN.UniformForceDecay
import SingularClosure.SobolevCoefficientCalculus
import SingularClosure.PeriodicPoincare
import SingularClosure.TorusGalerkinSobolev
import MethbokeAddon.FDSN.ForcedFourierEvolution
import MethbokeAddon.WeakFouriermanB.FiniteCapGluing

set_option autoImplicit false

open Set MeasureTheory SingularClosure MethbokeAddon.FDSN MethbokeAddon.WeakFouriermanB
open scoped ContDiff ENNReal

namespace Measureman

/-- Regard the physical finite front as a solution with zero external force. -/
theorem finiteFront_zero_forcing {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (H : InitialClassicalFront ν T a u p) :
    PreterminalNSE ν T u p (fun _ _ => 0) := by
  refine ⟨H.velocity_smooth, H.pressure_smooth, H.velocity_periodic,
    H.pressure_periodic, H.divergence_free, ?_⟩
  intro t ht x
  simpa only [add_zero] using H.equation t ht x

/-- The actual finite-front Fourier coefficients obey the native projected ODE. -/
theorem finiteFront_projected_hasDerivAt {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (H : InitialClassicalFront ν T a u p)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (k : Frequency) (i : Fin 3) :
    HasDerivAt (fun r => datumFourierCoeff (u r) k i)
      (fullFourierRhs ν ((finiteFront_zero_forcing H).sobolevSlice t ht) k i) t := by
  have derivative := (finiteFront_zero_forcing H).projected_fourier_hasDerivAt
    t ht continuous_const k i
  have hzero : (datumFourierCoeff (fun _ => 0) k) = 0 := by
    funext j
    simp [datumFourierCoeff, datumFourierIntegrand]
  rw [hzero, coefficientLeray_zero] at derivative
  unfold fullTransportCoefficients at derivative
  simpa [fullFourierRhs, fullTransportCoefficients, PreterminalNSE.sobolevSlice_coeff,
    laplacianFrequency, mul_assoc] using derivative

/-- The inverse-norm inequality on a closed interval strictly inside the
lifetime of the physical solution. The Sobolev path represents the literal
Fourier coefficients throughout the interval. -/
theorem finiteFront_inverseNorm_energy {ν T finish : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    (hν : 0 ≤ ν) (hfinish : 0 ≤ finish) (hinside : finish < T)
    {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc 0 finish))
    (hcoeff : ∀ t ∈ Icc 0 finish, (c t).val = datumFourierCoeff (u t)) :
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c finish) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (ν * (2 * Real.pi) ^ 2) * (∫⁻ t in Ioc 0 finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖
          ∂Measure.count) ≤
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c 0) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (18 * Real.pi) * (∫⁻ t in Ioc 0 finish,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) := by
  apply torus_inverseNorm_energy hfinish hν hc
  intro t ht k i
  have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans hinside⟩
  have hs : (finiteFront_zero_forcing H).sobolevSlice t htT = c t := by
    apply Subtype.ext
    rw [PreterminalNSE.sobolevSlice_coeff, hcoeff t (Ioo_subset_Icc_self ht)]
  rw [← hs]
  apply (finiteFront_projected_hasDerivAt H t htT k i).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [hcoeff r (Ioo_subset_Icc_self hr)]

/-- Smoothness on a compact preterminal interval gives a continuous native
H⁰ path with the physical Fourier coefficients. -/
theorem finiteFront_continuous_sobolevPath {ν T finish : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (H : InitialClassicalFront ν T a u p) (hinside : finish < T) :
    ∃ c : ℝ → TorusSobolev 0, ContinuousOn c (Icc 0 finish) ∧
      ∀ t ∈ Icc 0 finish, (c t).val = datumFourierCoeff (u t) := by
  classical
  have hmem {t : ℝ} (ht : t ∈ Icc 0 finish) : t ∈ Ico 0 T :=
    ⟨ht.1, ht.2.trans_lt hinside⟩
  let c₁ (t : ℝ) : TorusSobolev 1 :=
    if ht : t ∈ Icc 0 finish then
      smoothDatumSobolev 1 (u t) (initial_front_smooth_slices ν T a u p H t (hmem ht)).smooth
        (H.velocity_periodic t (hmem ht))
    else 0
  have hcoeff (t : ℝ) (ht : t ∈ Icc 0 finish) : (c₁ t).val = datumFourierCoeff (u t) := by
    dsimp only [c₁]
    rw [dif_pos ht]
    rfl
  have hdecay := initial_smoothDatumDecayConstant_continuousOn_Icc 1 u T H.velocity_smooth finish hinside
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdecay
  let envelope (ki : FourierIndex) : ℝ := (max B 0) ^ 2 * (torusSobolevWeight ki.1)⁻¹ ^ 4
  have hsum : Summable envelope := by
    apply (summable_prod_of_nonneg (fun ki => by dsimp [envelope]; positivity)).2
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simp only [envelope, tsum_const, nsmul_eq_mul, ← mul_assoc]
    exact summable_torusSobolevWeight_inv_four.mul_left _
  have hb (t : ℝ) (ht : t ∈ Icc 0 finish) : ‖c₁ t‖ ≤ Real.sqrt (∑' ki, envelope ki) := by
    have hm (ki : FourierIndex) :
        (torusSobolevWeight ki.1 ^ 1 * ‖datumFourierCoeff (u t) ki.1 ki.2‖) ^ 2 ≤ envelope ki := by
      have hsq := smooth_datum_weightedCoeff_sq_le 1 (u t)
        (initial_front_smooth_slices ν T a u p H t (hmem ht)).smooth
        (H.velocity_periodic t (hmem ht)) ki
      have hD : smoothDatumDecayConstant 1 (u t) ≤ max B 0 :=
        (le_abs_self _).trans ((hB t ht).trans (le_max_left _ _))
      have hd := pow_le_pow_left₀ (smoothDatumDecayConstant_nonneg 1 (u t)) hD 2
      apply LE.le.trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
      simpa [sobolevWeightedCoeff, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (torusSobolevWeight_pos ki.1)] using hsq
    have hs : ‖c₁ t‖ ^ 2 ≤ ∑' ki, envelope ki := by
      rw [torusSobolev_norm_sq, hcoeff t ht]
      exact (hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hm).tsum_le_tsum hm hsum
    exact (Real.le_sqrt (norm_nonneg _) (hs.trans' (sq_nonneg _))).2 hs
  refine ⟨fun t => torusSobolevInclusion 0 (c₁ t), ?_, fun t ht => ?_⟩
  · apply torusSobolevInclusion_continuousOn_of_coeff_continuousOn 0 c₁ _ _ hb
    intro k i
    apply (MethbokeAddon.EhrenfestObstruction.initial_front_datumFourierCoeff_continuousOn_Icc
      ν T a u p H k i finish hinside).congr
    intro t ht
    change (c₁ t).val k i = _
    rw [hcoeff t ht]
  · rw [torusSobolevInclusion_coeff, hcoeff t ht]

/-- The finite-interval energy estimate expressed directly in the physical
velocity coefficients, with the original datum at time zero. -/
theorem finiteFront_physical_inverseNorm_energy {ν T finish : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    (hν : 0 ≤ ν) (hfinish : 0 ≤ finish) (hinside : finish < T) :
    (∫⁻ k, ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u finish) k)‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (ν * (2 * Real.pi) ^ 2) * (∫⁻ t in Ioc 0 finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖
          ∂Measure.count) ≤
    (∫⁻ k, ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff a k)‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (18 * Real.pi) * (∫⁻ t in Ioc 0 finish,
        (∫⁻ k, ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ ∂Measure.count) ^ 2) := by
  obtain ⟨c, hc, hcoeff⟩ := finiteFront_continuous_sobolevPath H hinside
  have hvel (t : ℝ) (ht : t ∈ Icc 0 finish) (k : Frequency) :
      torusVelocityCoeff (c t) k = WithLp.toLp 2 (datumFourierCoeff (u t) k) := by
    unfold torusVelocityCoeff
    rw [hcoeff t ht]
  have hfinal := finiteFront_inverseNorm_energy H hν hfinish hinside hc hcoeff
  have hD : (∫⁻ t in Ioc (0 : ℝ) finish,
      ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖
        ∂Measure.count) =
      ∫⁻ t in Ioc (0 : ℝ) finish,
      ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) *
        ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ ∂Measure.count := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [hvel t (Ioc_subset_Icc_self ht)]
  have hB : (∫⁻ t in Ioc (0 : ℝ) finish,
      (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) =
      ∫⁻ t in Ioc (0 : ℝ) finish,
      (∫⁻ k, ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ ∂Measure.count) ^ 2 := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [hvel t (Ioc_subset_Icc_self ht)]
  simpa only [hvel finish ⟨hfinish, le_rfl⟩, hvel 0 ⟨le_rfl, hfinish⟩, H.initial, hD, hB]
    using hfinal

/-- A compact preterminal interval admits a summable envelope for the weighted
physical Fourier amplitudes and a continuous total mass. -/
theorem finiteFront_weightedAmplitude {ν T finish : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (H : InitialClassicalFront ν T a u p) (hinside : finish < T)
    (w : Frequency → ℝ) (hw₀ : ∀ k, 0 ≤ w k) (hw : ∀ k, w k ≤ torusSobolevWeight k) :
    let mass (t : ℝ) (k : Frequency) :=
      w k * ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖
    (∀ t ∈ Icc 0 finish, Summable (mass t)) ∧ ContinuousOn (fun t => ∑' k, mass t k) (Icc 0 finish) := by
  dsimp only
  have hdecay := initial_smoothDatumDecayConstant_continuousOn_Icc 3 u T H.velocity_smooth finish hinside
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdecay
  let envelope (k : Frequency) : ℝ := (3 * max B 0) * (torusSobolevWeight k)⁻¹ ^ 4
  have hsum : Summable envelope := summable_torusSobolevWeight_inv_four.mul_left _
  have hbound (k : Frequency) (t : ℝ) (ht : t ∈ Icc 0 finish) :
      ‖w k * ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖‖ ≤ envelope k := by
    let W := torusSobolevWeight k
    let M := max B 0 / W ^ 5
    have hW : 0 < W := torusSobolevWeight_pos k
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hinside⟩
    have hm (i : Fin 3) : ‖datumFourierCoeff (u t) k i‖ ≤ M := by
      apply (le_div_iff₀ (pow_pos hW 5)).2
      rw [mul_comm]
      exact (smooth_datum_sobolev_decay 3 (u t)
        (initial_front_smooth_slices ν T a u p H t htT).smooth (H.velocity_periodic t htT) k i).trans
        ((le_abs_self _).trans ((hB t ht).trans (le_max_left _ _)))
    have hv : ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ ≤ 3 * M := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _ ≤ ∑ _i : Fin 3, M ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
        _ ≤ _ := by simp; nlinarith [sq_nonneg M]
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ k) (norm_nonneg _))]
    calc
      _ ≤ W * (3 * M) := mul_le_mul (hw k) hv (norm_nonneg _) hW.le
      _ = envelope k := by
        change W * (3 * (max B 0 / W ^ 5)) = (3 * max B 0) * W⁻¹ ^ 4
        field_simp
  refine ⟨fun t ht => hsum.of_nonneg_of_le (fun k => mul_nonneg (hw₀ k) (norm_nonneg _))
    (fun k => (Real.le_norm_self _).trans (hbound k t ht)), ?_⟩
  apply continuousOn_tsum ?_ hsum hbound
  intro k
  apply ContinuousOn.const_mul _ _
  apply ContinuousOn.norm
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp_continuousOn
  exact continuousOn_pi.mpr fun i =>
    MethbokeAddon.EhrenfestObstruction.initial_front_datumFourierCoeff_continuousOn_Icc
      ν T a u p H k i finish hinside

theorem torusFrequencyNorm_one_le {k : Frequency} (hk : k ≠ 0) :
    1 ≤ torusFrequencyNorm k := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  change 1 ^ 2 ≤ torusFrequencyNorm k ^ 2
  rw [torusFrequencyNorm_sq, one_pow]
  exact_mod_cast galerkinFreqSq_ge_one_of_ne_zero k hk

theorem torusFrequencyNorm_le_weight (k : Frequency) :
    torusFrequencyNorm k ≤ torusSobolevWeight k := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (torusSobolevWeight_pos k).le
  rw [torusFrequencyNorm_sq, torusSobolevWeight_sq]
  have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hk : 0 ≤ (galerkinFreqSq k : ℝ) := by
    rw [← torusFrequencyNorm_sq]
    positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hpi) hk]

theorem torusFrequencyNorm_inv_le_weight (k : Frequency) :
    (torusFrequencyNorm k)⁻¹ ≤ torusSobolevWeight k := by
  by_cases hk : k = 0
  · subst k
    have hz : torusFrequencyNorm 0 = 0 := by
      unfold torusFrequencyNorm
      simp [Pi.zero_def]
    rw [hz, inv_zero]
    exact (torusSobolevWeight_pos 0).le
  · exact (inv_le_one_of_one_le₀ (torusFrequencyNorm_one_le hk)).trans (torusSobolevWeight_one_le k)

/-- The zero mode contributes no mass for a mean-zero torus velocity. -/
theorem torus_inverseNorm_interpolation {a : Frequency → ℝ}
    (ha : ∀ k, 0 ≤ a k) (haz : a 0 = 0)
    (hlow : Summable (fun k => a k / torusFrequencyNorm k))
    (hhigh : Summable (fun k => a k * torusFrequencyNorm k)) :
    (∫ k, a k ∂Measure.count) ^ 2 ≤
      (∫ k, a k / torusFrequencyNorm k ∂Measure.count) *
      (∫ k, a k * torusFrequencyNorm k ∂Measure.count) := by
  classical
  let radius (k : Frequency) := if k = 0 then 1 else torusFrequencyNorm k
  have hr (k : Frequency) : 0 < radius k := by
    by_cases hk : k = 0
    · simp [radius, hk]
    · simpa only [radius, if_neg hk] using
        (zero_lt_one.trans_le (torusFrequencyNorm_one_le hk))
  have hl : (fun k => a k / radius k) = fun k => a k / torusFrequencyNorm k := by
    funext k
    by_cases hk : k = 0
    · simp [hk, haz]
    · simp [radius, hk]
  have hh : (fun k => a k * radius k) = fun k => a k * torusFrequencyNorm k := by
    funext k
    by_cases hk : k = 0
    · simp [hk, haz]
    · simp [radius, hk]
  have hli : Integrable (fun k => a k / radius k) Measure.count := by
    rw [hl, integrable_count_iff]
    exact hlow.congr fun k => (Real.norm_of_nonneg (div_nonneg (ha k) (norm_nonneg _))).symm
  have hhi : Integrable (fun k => a k * radius k) Measure.count := by
    rw [hh, integrable_count_iff]
    exact hhigh.congr fun k => (Real.norm_of_nonneg (mul_nonneg (ha k) (norm_nonneg _))).symm
  simpa only [hl, hh] using inverseNorm_interpolation Measure.count ha hr
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable hli hhi

private theorem count_lintegral_ofReal_tsum {f : Frequency → ℝ}
    (hn : ∀ k, 0 ≤ f k) (hs : Summable f) :
    (∫⁻ k, ENNReal.ofReal (f k) ∂Measure.count) = ENNReal.ofReal (∑' k, f k) := by
  rw [lintegral_count, ENNReal.ofReal_tsum_of_nonneg hn hs]

private theorem interval_lintegral_ofReal {f : ℝ → ℝ} {finish : ℝ}
    (ht : 0 ≤ finish) (hc : ContinuousOn f (Icc 0 finish))
    (hn : ∀ t ∈ Icc 0 finish, 0 ≤ f t) :
    (∫⁻ t in Ioc 0 finish, ENNReal.ofReal (f t)) =
      ENNReal.ofReal (∫ t in 0..finish, f t) := by
  rw [intervalIntegral.integral_of_le ht]
  apply (ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hn t (Ioc_subset_Icc_self ht)

/-- Real Fourier mass of the physical velocity with the prescribed frequency weight. -/
noncomputable def torusFourierMass (w : Frequency → ℝ) (v : Field) : ℝ :=
  ∑' k, w k * ‖WithLp.toLp 2 (datumFourierCoeff v k)‖

/-- The nonnegative-integral estimate gives the real energy inequality needed
by the small inverse-norm bootstrap. -/
theorem finiteFront_real_inverseNorm_energy {ν T finish : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    (hν : 0 ≤ ν) (hfinish : 0 ≤ finish) (hinside : finish < T) :
    let A := torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹)
    let B := torusFourierMass (fun _ => 1)
    let D := torusFourierMass torusFrequencyNorm
    A (u finish) + (ν * (2 * Real.pi) ^ 2) * (∫ t in 0..finish, D (u t)) ≤
      A a + (18 * Real.pi) * (∫ t in 0..finish, B (u t) ^ 2) := by
  dsimp only
  let A := torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹)
  let B := torusFourierMass (fun _ => 1)
  let D := torusFourierMass torusFrequencyNorm
  have hn (w : Frequency → ℝ) (hw : ∀ k, 0 ≤ w k) (v : Field) :
      0 ≤ torusFourierMass w v := tsum_nonneg fun k => mul_nonneg (hw k) (norm_nonneg _)
  have hcA := finiteFront_weightedAmplitude H hinside (fun k => (torusFrequencyNorm k)⁻¹)
    (fun _ => inv_nonneg.mpr (norm_nonneg _)) torusFrequencyNorm_inv_le_weight
  have hcB := finiteFront_weightedAmplitude H hinside (fun _ => 1)
    (fun _ => zero_le_one) torusSobolevWeight_one_le
  have hcD := finiteFront_weightedAmplitude H hinside torusFrequencyNorm
    (fun _ => norm_nonneg _) torusFrequencyNorm_le_weight
  have hA (t : ℝ) (ht : t ∈ Icc 0 finish) :
      (∫⁻ k, ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ /
        ENNReal.ofReal (torusFrequencyNorm k) ∂Measure.count) = ENNReal.ofReal (A (u t)) := by
    unfold A torusFourierMass
    rw [← count_lintegral_ofReal_tsum
      (f := fun k => (torusFrequencyNorm k)⁻¹ * ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖)
      (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (hcA.1 t ht)]
    apply lintegral_congr
    intro k
    by_cases hk : k = 0
    · subst k
      have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hinside⟩
      have hz := smoothSigmaZero_fourier_meanZero (initial_front_smooth_slices ν T a u p H t htT)
      have hzero : datumFourierCoeff (u t) 0 = 0 := funext hz
      simp [hzero]
    · have hpos : 0 < torusFrequencyNorm k := zero_lt_one.trans_le (torusFrequencyNorm_one_le hk)
      rw [mul_comm, ← div_eq_mul_inv]
      exact (ENNReal.ofReal_div_of_pos hpos).symm
  have hB (t : ℝ) (ht : t ∈ Icc 0 finish) :
      (∫⁻ k, ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ ∂Measure.count) =
        ENNReal.ofReal (B (u t)) := by
    simpa [B, torusFourierMass] using count_lintegral_ofReal_tsum
      (fun k => mul_nonneg zero_le_one (norm_nonneg _)) (hcB.1 t ht)
  have hD (t : ℝ) (ht : t ∈ Icc 0 finish) :
      (∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) *
        ENNReal.ofReal ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖ ∂Measure.count) =
        ENNReal.ofReal (D (u t)) := by
    simpa only [ENNReal.ofReal_mul (norm_nonneg (E := EuclideanSpace ℂ (Fin 3)) _), D, torusFourierMass, torusFrequencyNorm]
      using count_lintegral_ofReal_tsum
        (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hcD.1 t ht)
  have energy := finiteFront_physical_inverseNorm_energy H hν hfinish hinside
  rw [← H.initial, hA finish ⟨hfinish, le_rfl⟩, hA 0 ⟨le_rfl, hfinish⟩] at energy
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun t ht => hD t (Ioc_subset_Icc_self ht)),
    setLIntegral_congr_fun measurableSet_Ioc (fun t ht =>
      (congrArg (fun x : ℝ≥0∞ => x ^ 2) (hB t (Ioc_subset_Icc_self ht))).trans
        (ENNReal.ofReal_pow (hn _ (fun _ => zero_le_one) _) 2).symm)] at energy
  rw [interval_lintegral_ofReal (f := fun t => D (u t)) hfinish hcD.2 (fun t _ => hn _ (fun _ => norm_nonneg _) _),
    interval_lintegral_ofReal (f := fun t => B (u t) ^ 2) hfinish (hcB.2.pow 2) (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ν * (2 * Real.pi) ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18 * Real.pi)] at energy
  have hAn (v : Field) : 0 ≤ A v := hn _ (fun _ => inv_nonneg.mpr (norm_nonneg _)) _
  have hDn : 0 ≤ (ν * (2 * Real.pi) ^ 2) * (∫ t in 0..finish, D (u t)) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hfinish
      (fun _ _ => hn _ (fun _ => norm_nonneg _) _))
  have hBn : 0 ≤ (18 * Real.pi) * (∫ t in 0..finish, B (u t) ^ 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hfinish (fun _ _ => sq_nonneg _))
  have hleft := ENNReal.ofReal_add (hAn (u finish)) hDn
  have hright := ENNReal.ofReal_add (hAn (u 0)) hBn
  rw [← hleft, ← hright] at energy
  rw [← H.initial]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hAn (u 0)) hBn)).1 energy

private theorem integral_of_summable_nonneg {f : Frequency → ℝ}
    (hn : ∀ k, 0 ≤ f k) (hs : Summable f) :
    (∫ k, f k ∂Measure.count) = ∑' k, f k := by
  have hi : Integrable f Measure.count :=
    integrable_count_iff.mpr (hs.congr fun k => (Real.norm_of_nonneg (hn k)).symm)
  rw [integral_countable hi]
  simp [Measure.real]

/-- The squared Fourier mass has one bound on every interval before
the lifetime of a physical torus solution with a small inverse norm. -/
theorem finiteFront_squaredMass_budget {ν T finish : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    (hν : 0 ≤ ν) (hfinish : 0 ≤ finish) (hinside : finish < T)
    (hsmall : (18 * Real.pi) * torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a <
      ν * (2 * Real.pi) ^ 2) :
    (∫ t in 0..finish, torusFourierMass (fun _ => 1) (u t) ^ 2) ≤
      torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a ^ 2 /
        (ν * (2 * Real.pi) ^ 2 -
          (18 * Real.pi) * torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a) := by
  let A (t : ℝ) := torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) (u t)
  let B (t : ℝ) := torusFourierMass (fun _ => 1) (u t)
  let D (t : ℝ) := torusFourierMass torusFrequencyNorm (u t)
  have hcA := finiteFront_weightedAmplitude H hinside (fun k => (torusFrequencyNorm k)⁻¹)
    (fun _ => inv_nonneg.mpr (norm_nonneg _)) torusFrequencyNorm_inv_le_weight
  have hcB := finiteFront_weightedAmplitude H hinside (fun _ => 1)
    (fun _ => zero_le_one) torusSobolevWeight_one_le
  have hcD := finiteFront_weightedAmplitude H hinside torusFrequencyNorm
    (fun _ => norm_nonneg _) torusFrequencyNorm_le_weight
  have hinit : A 0 = torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a :=
    congrArg (torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹)) H.initial
  have hinterp (t : ℝ) (ht : t ∈ Icc 0 finish) : B t ^ 2 ≤ A t * D t := by
    let amp (k : Frequency) := ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖
    have hn (k : Frequency) : 0 ≤ amp k := norm_nonneg _
    have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hinside⟩
    have hz : datumFourierCoeff (u t) 0 = 0 :=
      funext (smoothSigmaZero_fourier_meanZero (initial_front_smooth_slices ν T a u p H t htT))
    have hampz : amp 0 = 0 := by simp [amp, hz]
    have hAs : Summable (fun k => amp k / torusFrequencyNorm k) := by
      simpa only [div_eq_mul_inv, mul_comm] using hcA.1 t ht
    have hBs : Summable amp := by simpa only [one_mul] using hcB.1 t ht
    have hDs : Summable (fun k => amp k * torusFrequencyNorm k) := by
      simpa only [mul_comm] using hcD.1 t ht
    have h := torus_inverseNorm_interpolation hn hampz hAs hDs
    rw [integral_of_summable_nonneg hn hBs,
      integral_of_summable_nonneg (f := fun k => amp k / torusFrequencyNorm k)
        (fun k => div_nonneg (hn k) (norm_nonneg _)) hAs,
      integral_of_summable_nonneg (f := fun k => amp k * torusFrequencyNorm k)
        (fun k => mul_nonneg (hn k) (norm_nonneg _)) hDs] at h
    simpa only [A, B, D, torusFourierMass, one_mul, div_eq_mul_inv, mul_comm] using h
  have hnonneg (t : ℝ) (_ : t ∈ Icc 0 finish) : 0 ≤ A t ∧ 0 ≤ D t := by
    exact ⟨tsum_nonneg (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
      tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))⟩
  rw [← hinit]
  change (∫ t in 0..finish, B t ^ 2) ≤ A 0 ^ 2 / (ν * (2 * Real.pi) ^ 2 - (18 * Real.pi) * A 0)
  refine inverseNorm_squaredMass_budget (A := A) (B := B) (D := D)
    (T := finish) (viscosity := ν * (2 * Real.pi) ^ 2) (C := 18 * Real.pi)
    hcA.2 (by positivity) ?_ hnonneg hinterp ?_ ?_ ?_ finish ⟨hfinish, le_rfl⟩
  · rw [hinit]
    exact hsmall
  · intro t ht
    exact ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hcD.2.mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩))
  · intro t ht
    exact ContinuousOn.intervalIntegrable_of_Icc ht.1
      ((hcB.2.pow 2).mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩))
  · intro t ht
    rw [hinit]
    exact finiteFront_real_inverseNorm_energy H hν ht.1 (ht.2.trans_lt hinside)

/-- The unweighted Fourier mass bounds the pointwise physical velocity. -/
theorem finiteFront_velocity_norm_le_fourierMass {ν T : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : Vec) :
    ‖u t x‖ ≤ 3 * torusFourierMass (fun _ => 1) (u t) := by
  let M := torusFourierMass (fun _ => 1) (u t)
  let amp (k : Frequency) := ‖WithLp.toLp 2 (datumFourierCoeff (u t) k)‖
  have ha := initial_front_smooth_slices ν T a u p H t ht
  have hs : Summable amp := by
    have h := (finiteFront_weightedAmplitude H ht.2 (fun _ => 1)
      (fun _ => zero_le_one) torusSobolevWeight_one_le).1 t ⟨ht.1, le_rfl⟩
    simpa only [amp, one_mul] using h
  have hM : 0 ≤ M := tsum_nonneg fun _ => mul_nonneg zero_le_one (norm_nonneg _)
  have hc (i : Fin 3) : ‖u t x i‖ ≤ M := by
    let term (k : Frequency) := fourierCharacter k x * datumFourierCoeff (u t) k i
    have hb (k : Frequency) : ‖term k‖ ≤ amp k := by
      convert PiLp.norm_apply_le (WithLp.toLp 2 (datumFourierCoeff (u t) k)) i using 1
      simp [term, fourierCharacter_norm]
    have hterm : Summable (fun k => ‖term k‖) :=
      hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    have heq : u t x i = (∑' k, term k).re := by
      rw [← smoothFourierSynthesis_datum_eq (u t) ha.smooth ha.periodic]
      rfl
    rw [heq]
    calc
      _ ≤ ‖∑' k, term k‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' k, ‖term k‖ := norm_tsum_le_tsum_norm hterm
      _ ≤ ∑' k, amp k := hterm.tsum_le_tsum hb hs
      _ = M := by simp [M, amp, torusFourierMass]
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hM)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, M ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
    _ ≤ _ := by simp; nlinarith [sq_nonneg M]

/-- Young's inequality bounds the physical enstrophy rate using a pointwise
velocity bound and absorbs one copy of the viscous Laplacian term. -/
theorem physicalEnstrophyRate_le_of_velocity_bound {ν M : ℝ} (hν : 0 < ν)
    (v : Field) (hv : ContDiff ℝ ∞ v) (hvel : ∀ x, ‖v x‖ ≤ M) :
    physicalEnstrophyRate ν v ≤ (3 * M ^ 2 / ν) * physicalDissipation v := by
  let C := 3 * M ^ 2 / ν
  have pointwise (x : Vec) : 2 * inner ℝ (convection v x) (laplacian v x) ≤
      ν * ‖laplacian v x‖ ^ 2 + C * gradientSquareDensity v x := by
    let L := ‖laplacian v x‖
    let F := ‖fderiv ℝ v x‖
    have hc : ‖convection v x‖ ≤ F * M :=
      ((fderiv ℝ v x).le_opNorm (v x)).trans
        (mul_le_mul_of_nonneg_left (hvel x) (norm_nonneg _))
    have hi := real_inner_le_norm (convection v x) (laplacian v x)
    have hfirst : 2 * inner ℝ (convection v x) (laplacian v x) ≤ 2 * (F * M * L) :=
      mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (by norm_num)
    have hyoung : 2 * (F * M * L) ≤ ν * L ^ 2 + (F * M) ^ 2 / ν := by
      apply (le_of_mul_le_mul_right ?_ hν)
      nlinarith [sq_nonneg (ν * L - F * M), show (F * M) ^ 2 / ν * ν = (F * M) ^ 2 by
        field_simp]
    have hF : F ^ 2 ≤ 3 * gradientSquareDensity v x :=
      fderiv_norm_sq_le_three_gradientSquareDensity v x
    have hlast : (F * M) ^ 2 / ν ≤ C * gradientSquareDensity v x := by
      dsimp [C]
      rw [mul_pow, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hν.le
      calc
        _ ≤ (3 * gradientSquareDensity v x) * M ^ 2 :=
          mul_le_mul_of_nonneg_right hF (sq_nonneg M)
        _ = _ := by ring
    exact hfirst.trans (hyoung.trans (add_le_add (le_refl _) hlast))
  have hlap := (laplacian_contDiff v hv).continuous
  have hinner : IntegrableOn (fun x => inner ℝ (convection v x) (laplacian v x)) unitCube volume :=
    ((convection_continuous hv).inner hlap).continuousOn.integrableOn_compact isCompact_unitCube
  have hL : IntegrableOn (fun x => ‖laplacian v x‖ ^ 2) unitCube volume :=
    (hlap.norm.pow 2).continuousOn.integrableOn_compact isCompact_unitCube
  have hD := gradientSquareDensity_integrableOn hv
  have h := integral_mono (hinner.const_mul 2)
    ((hL.const_mul ν).add (hD.const_mul C)) pointwise
  change (∫ x in unitCube, 2 * inner ℝ (convection v x) (laplacian v x)) ≤
    ∫ x in unitCube, ν * ‖laplacian v x‖ ^ 2 + C * gradientSquareDensity v x at h
  rw [integral_add (hL.const_mul ν) (hD.const_mul C)] at h
  simp only [integral_const_mul] at h
  change 2 * physicalFieldInner (convection v) (laplacian v) ≤
    ν * physicalLaplacianSquare v + C * physicalDissipation v at h
  unfold physicalEnstrophyRate
  nlinarith [mul_nonneg hν.le (physicalLaplacianSquare_nonneg v)]

private theorem le_initial_mul_exp_integral {T : ℝ} (hT : 0 ≤ T)
    {E rate growth : ℝ → ℝ} (hE : ContinuousOn E (Icc 0 T))
    (hg : ContinuousOn growth (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (rate t) t)
    (hle : ∀ t ∈ Ioo 0 T, rate t ≤ growth t * E t) :
    E T ≤ E 0 * Real.exp (∫ t in 0..T, growth t) := by
  let G (t : ℝ) := ∫ s in 0..t, growth s
  have hGi : IntegrableOn growth (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact hg.integrableOn_Icc
  have hG : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hGi
  have hgAt (t : ℝ) (ht : t ∈ Ioo 0 T) : ContinuousAt growth t :=
    hg.continuousAt (mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc]))
  have hanti : AntitoneOn (fun t => E t * Real.exp (-G t)) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (hE.mul (Real.continuous_exp.comp_continuousOn hG.neg)) (f' := fun t => (rate t - growth t * E t) * Real.exp (-G t))
    · intro t ht
      rw [interior_Icc] at ht
      have hGi : HasDerivAt G (growth t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (ContinuousOn.intervalIntegrable_of_Icc ht.1.le
            (hg.mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2.le⟩)))
          (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hgAt t ht) (hgAt t ht)
      have hf := (hderiv t ht).mul hGi.neg.exp
      have heq : rate t * Real.exp (-G t) + E t * (Real.exp (-G t) * -growth t) =
          (rate t - growth t * E t) * Real.exp (-G t) := by ring
      rw [← heq]
      exact hf.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht)) (Real.exp_pos _).le
  have h := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  change E T * Real.exp (-G T) ≤ E 0 * Real.exp (-G 0) at h
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hG0, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).1 h

/-- The measured squared Fourier mass gives an explicit uniform enstrophy
bound for all preterminal times. -/
theorem finiteFront_enstrophy_le {ν T finish : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    (hν : 0 < ν) (hfinish : 0 ≤ finish) (hinside : finish < T)
    (hsmall : (18 * Real.pi) * torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a <
      ν * (2 * Real.pi) ^ 2) :
    let A₀ := torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a
    physicalDissipation (u finish) ≤ physicalDissipation a *
      Real.exp ((27 / ν) * (A₀ ^ 2 / (ν * (2 * Real.pi) ^ 2 - (18 * Real.pi) * A₀))) := by
  let B (t : ℝ) := torusFourierMass (fun _ => 1) (u t)
  let growth (t : ℝ) := (27 / ν) * B t ^ 2
  have hB := (finiteFront_weightedAmplitude H hinside (fun _ => 1)
    (fun _ => zero_le_one) torusSobolevWeight_one_le).2
  have hg : ContinuousOn growth (Icc 0 finish) := (hB.pow 2).const_mul _
  have hE := initial_physicalDissipation_continuousOn_Icc u T H.velocity_smooth finish hinside
  have h := le_initial_mul_exp_integral hfinish hE hg
    (rate := fun t => physicalEnstrophyRate ν (u t)) ?_ ?_
  · rw [H.initial] at h
    unfold growth at h
    rw [intervalIntegral.integral_const_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (physical_dissipation_nonneg a))
    exact mul_le_mul_of_nonneg_left (finiteFront_squaredMass_budget H hν.le hfinish hinside hsmall)
      (by positivity)
  · intro t ht
    exact initial_front_physicalEnstrophy_hasDerivAt ν T a u p H t ⟨ht.1, ht.2.trans hinside⟩
  · intro t ht
    have htT : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hinside⟩
    have ha := initial_front_smooth_slices ν T a u p H t htT
    have h := physicalEnstrophyRate_le_of_velocity_bound hν (u t) ha.smooth
      (finiteFront_velocity_norm_le_fourierMass H htT)
    exact h.trans_eq (by unfold growth B; ring)

/-- Small inverse Fourier mass excludes every finite maximal lifetime for
the native physical torus solution. -/
theorem maximalFront_lifetime_eq_top_of_small_inverseNorm {ν : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} {Tmax : ℝ≥0∞}
    (H : MaximalClassicalFront ν a u p Tmax) (hν : 0 < ν)
    (hsmall : (18 * Real.pi) * torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a <
      ν * (2 * Real.pi) ^ 2) : Tmax = ⊤ := by
  by_contra hfinite
  let A₀ := torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a
  let R := physicalDissipation a *
    Real.exp ((27 / ν) * (A₀ ^ 2 / (ν * (2 * Real.pi) ^ 2 - (18 * Real.pi) * A₀)))
  apply hfinite
  apply maximal_classical_lifetime_eq_top_of_uniform_H1 ν (2 * R) a u p Tmax hν H
  intro t ht htmax
  have ht' := (ENNReal.ofReal_lt_iff_lt_toReal ht hfinite).1 htmax
  let finish := (t + Tmax.toReal) / 2
  have htf : t < finish := by dsimp [finish]; linarith
  have hfmax : finish < Tmax.toReal := by dsimp [finish]; linarith
  have hf : 0 < finish := ht.trans_lt htf
  have front := H.finite_front finish hf ((ENNReal.ofReal_lt_iff_lt_toReal hf.le hfinite).2 hfmax)
  have hs := initial_front_smooth_slices ν finish a u p front t ⟨ht, htf⟩
  have hE := smooth_periodic_meanZero_energy_le_dissipation (u t) hs.smooth hs.periodic hs.mean_zero
  have hD : physicalDissipation (u t) ≤ R := finiteFront_enstrophy_le front hν ht htf hsmall
  unfold physicalH1Square
  linarith

/-- Smooth mean-zero solenoidal torus data with small inverse Fourier mass
admit a physical velocity-pressure solution on every finite interval. -/
theorem torus_global_front_of_small_inverseNorm {ν : ℝ} {a : Field}
    (hν : 0 < ν) (ha : SmoothSigmaZero a)
    (hsmall : (18 * Real.pi) * torusFourierMass (fun k => (torusFrequencyNorm k)⁻¹) a <
      ν * (2 * Real.pi) ^ 2) :
    ∃ (u : Velocity) (p : Pressure), MaximalClassicalFront ν a u p ⊤ := by
  have hD := physical_dissipation_nonneg a
  obtain ⟨u, p, initial⟩ := local_initial_classical_front_exists
    ν (physicalDissipation a) hν hD a ha le_rfl
  obtain ⟨Tmax, U, P, maximal⟩ := maximal_classical_front_exists_of_front ν
    (localGalerkinTime ν (physicalDissipation a)) a u p hν (localGalerkinTime_pos hν hD) initial
  have hinfinite := maximalFront_lifetime_eq_top_of_small_inverseNorm maximal hν hsmall
  exact ⟨U, P, hinfinite ▸ maximal⟩

end Measureman

#print axioms Measureman.finiteFront_projected_hasDerivAt
#print axioms Measureman.finiteFront_inverseNorm_energy
#print axioms Measureman.finiteFront_continuous_sobolevPath
#print axioms Measureman.finiteFront_physical_inverseNorm_energy
#print axioms Measureman.finiteFront_weightedAmplitude
#print axioms Measureman.torusFrequencyNorm_inv_le_weight
#print axioms Measureman.torus_inverseNorm_interpolation
#print axioms Measureman.finiteFront_real_inverseNorm_energy
#print axioms Measureman.finiteFront_squaredMass_budget
#print axioms Measureman.finiteFront_velocity_norm_le_fourierMass
#print axioms Measureman.physicalEnstrophyRate_le_of_velocity_bound
#print axioms Measureman.finiteFront_enstrophy_le
#print axioms Measureman.maximalFront_lifetime_eq_top_of_small_inverseNorm
#print axioms Measureman.torus_global_front_of_small_inverseNorm
