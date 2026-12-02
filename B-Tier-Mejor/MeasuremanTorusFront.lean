import MeasuremanTorus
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

end Measureman

#print axioms Measureman.finiteFront_projected_hasDerivAt
#print axioms Measureman.finiteFront_inverseNorm_energy
#print axioms Measureman.finiteFront_continuous_sobolevPath
#print axioms Measureman.finiteFront_physical_inverseNorm_energy
#print axioms Measureman.finiteFront_weightedAmplitude
#print axioms Measureman.torusFrequencyNorm_inv_le_weight
#print axioms Measureman.torus_inverseNorm_interpolation
