import MethbokeAddon.WeakFouriermanB.HomogeneousBudget
import MethbokeAddon.WeakFouriermanB.InitialFrontAdmission
import QuasiFeffermanB.FourierEnergy
import MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution
import SingularClosure.CriticalInvariant
import SingularClosure.CriticalSmoothEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace StrongMeasureman
open Set Filter MeasureTheory SingularClosure MethbokeAddon.WeakFouriermanB
open scoped Topology ContDiff Interval ENNReal

noncomputable section

variable {ν : ℝ} {a : Field} {u : Velocity} {p : Pressure}

private theorem energy_nonneg (v : Field) : 0 ≤ physicalEnergy v := by
  rw [physicalEnergy_eq_integral_norm_sq]
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem dissipation_nonneg (v : Field) : 0 ≤ physicalDissipation v := by
  exact integral_nonneg (gradientSquareDensity_nonneg v)

private theorem positive_test (H : GlobalSmoothNSE ν a u p) :
    CriticalPositiveSolenoidalTest u :=
  ⟨H.velocity_smooth.mono (fun z hz => (show 0 < z.1 from hz).le), fun _ ht => H.velocity_periodic _ ht.le,
    fun _ ht => H.divergence_free _ ht.le⟩

private theorem pressure_slice (H : GlobalSmoothNSE ν a u p) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (p t) := by
  rw [← contDiffOn_univ]
  exact H.pressure_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht.le)

private theorem energy_cont (H : GlobalSmoothNSE ν a u p) (T : ℝ) :
    ContinuousOn (fun r => physicalEnergy (u r)) (Icc 0 T) := by
  simp_rw [physicalEnergy_eq_integral_norm_sq]
  apply initial_real_cube_integral_continuousOn_Icc (T+1) _ _ T (by linarith)
  exact (H.velocity_smooth.continuousOn.mono (fun _ hz => hz.1)).norm.pow 2

private theorem energy_derivative (H : GlobalSmoothNSE ν a u p) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r => physicalEnergy (u r)) ((-2 * ν) * physicalDissipation (u t)) t :=
  CRITICAL_SMOOTH_NSE_ENERGY_HAS_DERIV ν u p (positive_test H) (fun _ h => pressure_slice H h)
    (fun _ h => H.pressure_periodic _ h.le) (fun _ h => H.equation _ h.le) t ht

/-- Kinetic energy of the original global periodic solution decays exponentially.
The coarse unit-torus Poincaré constant suffices for all initial amplitudes. -/
theorem torus_energy_exponential (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p)
    (t : ℝ) (ht : 0 ≤ t) : physicalEnergy (u t) ≤ physicalEnergy a * Real.exp (-(2 * ν * t)) := by
  let E := fun r => physicalEnergy (u r)
  let D := fun r => physicalDissipation (u r)
  let w := fun r => Real.exp (2 * ν * r)
  have ant : AntitoneOn (fun r => w r * E r) (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => w r * (2 * ν) * E r + w r * ((-2 * ν) * D r)) (convex_Icc 0 t)
    · exact (show Continuous w by dsimp [w]; fun_prop).continuousOn.mul (energy_cont H t)
    · intro r hr
      rw [interior_Icc] at hr
      have hw : HasDerivAt w (w r * (2 * ν)) r := by
        simpa [w] using (((hasDerivAt_id r).const_mul (2 * ν)).exp)
      exact (hw.mul (energy_derivative H r hr.1)).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hp := smooth_periodic_meanZero_energy_le_dissipation (u r)
        ((positive_test H).spatial_smooth hr.1) (H.velocity_periodic r hr.1.le) (H.velocity_mean_zero r hr.1.le)
      change _ ≤ (0:ℝ)
      have hd : E r ≤ D r := hp
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w r * (2 * ν) by dsimp [w]; positivity) (sub_nonpos.mpr hd)
      linarith only [this]
  have h := ant (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change w t * E t ≤ w 0 * E 0 at h
  simp only [w, mul_zero, Real.exp_zero, one_mul, E, H.initial] at h
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)

/-- A regular periodic orbit converges to zero in physical kinetic energy. -/
theorem torus_energy_tendsto_zero (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    Tendsto (fun t => physicalEnergy (u t)) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun t => energy_nonneg _) ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => torus_energy_exponential hν H t ht))
  have hx : Tendsto (fun t : ℝ => -(2 * ν * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * ν))
  simpa using (Real.tendsto_exp_atBot.comp hx).const_mul (physicalEnergy a)

/-- Exact total dissipation for the given global solution, in the physical
derivative normalization of the unit torus. -/
theorem torus_total_dissipation (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    IntegrableOn (fun t => physicalDissipation (u t)) (Ioi 0) ∧
    2 * ν * (∫ t in Ioi 0, physicalDissipation (u t)) = physicalEnergy a := by
  have hc : ContinuousWithinAt (fun t => physicalEnergy (u t)) (Ici 0) 0 := by
    apply (energy_cont H 1 0 (by constructor <;> norm_num)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht hu
    exact ⟨ht, hu.le⟩
  have hn (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : (-2*ν) * physicalDissipation (u t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (dissipation_nonneg _)
  have hlim := torus_energy_tendsto_zero hν H
  have hi := integrableOn_Ioi_deriv_of_nonpos hc (energy_derivative H) hn hlim
  have eq := integral_Ioi_of_hasDerivAt_of_nonpos hc (energy_derivative H) hn hlim
  constructor
  · have h := hi.const_mul ((-2*ν)⁻¹)
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ (by linarith : -2 * ν ≠ 0), one_mul] using h
  · rw [integral_const_mul, H.initial] at eq
    linarith

/-- Far enough along the very same orbit, every unit time window contains
a time at which the actual enstrophy is below any prescribed threshold. -/
theorem torus_small_dissipation_unit_windows (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop,
      ∃ s ∈ Ioc T (T+1), physicalDissipation (u s) < ε := by
  have hsmall := (torus_energy_tendsto_zero hν H).eventually (gt_mem_nhds (show (0:ℝ) < 2*ν*ε by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),hsmall] with T ht hE
  obtain ⟨hi,he⟩ := CRITICAL_SMOOTH_NSE_ENERGY_IDENTITY ν u p (positive_test H)
    (fun _ h => pressure_slice H h) (fun _ h => H.pressure_periodic _ h.le) (fun _ h => H.equation _ h.le)
    hν T (T+1) ht (by linarith)
  by_contra! h
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (show T ≤ T+1 by linarith)
    (intervalIntegrable_const (c:=ε)) hi (fun s hs => h s ⟨hs.1,hs.2.le⟩)
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at hmono
  have hh := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2*ν by positivity)
  linarith [energy_nonneg (u (T+1))]

/-- The selected late times simultaneously have small physical enstrophy and
small half-order Fourier energy, using the literal coefficients of that slice. -/
theorem torus_small_fourier_slice_unit_windows (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop,
      ∃ s ∈ Ioc T (T+1), physicalDissipation (u s) < ε ∧
        QuasiFeffermanB.physicalHalfEnergy (u s) < ENNReal.ofReal ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), torus_small_dissipation_unit_windows hν H hε]
    with T hT hs
  obtain ⟨s, hsT, hsD⟩ := hs
  refine ⟨s, hsT, hsD, ?_⟩
  have hspos := hT.trans hsT.1
  have hsm := (positive_test H).spatial_smooth hspos
  have hper := H.velocity_periodic s hspos.le
  have hED := smooth_periodic_meanZero_energy_le_dissipation (u s) hsm hper
    (H.velocity_mean_zero s hspos.le)
  have hH := QuasiFeffermanB.physicalH1_halfEnergy_le
    (physicalH1_of_smooth_periodic (u s) hsm hper)
  rw [criticalGradientEnergy_fderiv (u s) hsm] at hH
  apply hH.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hε).2
  apply lt_of_le_of_lt _ hsD
  have hD := dissipation_nonneg (u s)
  apply (Real.sqrt_le_iff).2
  exact ⟨hD, by nlinarith [mul_le_mul_of_nonneg_right hED hD]⟩

/-- Restrict the given global solution to a classical front with the same initial datum. -/
theorem global_front (H : GlobalSmoothNSE ν a u p) (T : ℝ) :
    InitialClassicalFront ν T a u p :=
  ⟨H.velocity_smooth.mono (fun _ hz => hz.1), H.pressure_smooth.mono (fun _ hz => hz.1),
    fun _ h => H.velocity_periodic _ h.1, fun _ h => H.pressure_periodic _ h.1,
    fun _ h => H.divergence_free _ h.1, fun _ h => H.equation _ h.1, H.initial,
    fun _ h => H.velocity_mean_zero _ h.1, fun _ h => H.pressure_mean_zero _ h.1⟩

/-- Smoothness on compact time intervals, energy loss, and the cubic
enstrophy inequality give a uniform bound along the entire physical orbit. -/
theorem torus_dissipation_bounded (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → physicalDissipation (u t) ≤ M := by
  obtain ⟨C, hC, hcubic⟩ := INITIAL_FRONT_PHYSICAL_ENSTROPHY_CUBIC
  let D := fun t => physicalDissipation (u t)
  let E := fun t => physicalEnergy (u t)
  let K := C / ν^3
  let k := K / (2 * ν)
  have hK : 0 < K := div_pos hC (pow_pos hν _)
  have hk : 0 < k := div_pos hK (by positivity)
  have hkν : k * (2 * ν) = K := div_mul_cancel₀ _ (by positivity)
  have hε : 0 < 1 / (1 + k) := by positivity
  obtain ⟨T, hT, hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (torus_small_dissipation_unit_windows hν H hε)).exists
  obtain ⟨s, hsT, hsD⟩ := hs
  have hspos := hT.trans hsT.1
  have hED : E s ≤ D s := smooth_periodic_meanZero_energy_le_dissipation (u s)
    ((positive_test H).spatial_smooth hspos) (H.velocity_periodic _ hspos.le)
    (H.velocity_mean_zero _ hspos.le)
  let Z := fun r => D (s+r) + k * E (s+r)
  let dZ := fun r => physicalEnstrophyRate ν (u (s+r)) + k * ((-2*ν) * D (s+r))
  have hZ0 : Z 0 < 1 := by
    change D (s+0) + k * E (s+0) < 1
    rw [add_zero]
    have ha := (lt_div_iff₀ (show 0 < 1+k by positivity)).mp hsD
    change D s * (1+k) < 1 at ha
    nlinarith [mul_le_mul_of_nonneg_left hED hk.le]
  have hder (r : ℝ) (hr : 0 ≤ r) : HasDerivAt Z (dZ r) r := by
    have ht : 0 < s+r := by linarith
    have hf := (hcubic ν (s+r+1) hν a u p (global_front H _) (s+r) ⟨ht,by linarith⟩).1
    have hg := energy_derivative H (s+r) ht
    have hh := (hf.add (hg.const_mul k)).comp r ((hasDerivAt_id r).const_add s)
    simpa only [Z, dZ, D, E, Function.comp_def, Pi.add_apply, id_eq, mul_one] using hh
  have hbarrier (r : ℝ) (hr : 0 ≤ r) : Z r ≤ Z 0 := by
    apply scalar_invariant_of_deriv_nonpos_below (d := dZ) (T := r) hr hZ0 _ le_rfl _ _ r ⟨hr,le_rfl⟩
    · exact fun t ht => (hder t ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t ht.1).hasDerivWithinAt
    · intro t ht hZ
      have hD : 0 ≤ D (s+t) := dissipation_nonneg _
      have hE : 0 ≤ k * E (s+t) := mul_nonneg hk.le (energy_nonneg _)
      change D (s+t) + k * E (s+t) ≤ 1 at hZ
      have hD1 : D (s+t) ≤ 1 := by linarith
      have hpow : D (s+t)^3 ≤ D (s+t) := by
        calc D (s+t)^3 = D (s+t) * D (s+t) * D (s+t) := by ring
             _ ≤ 1 * 1 * D (s+t) := by gcongr
             _ = _ := by ring
      have hb := (hcubic ν (s+t+1) hν a u p (global_front H _) (s+t)
        ⟨by linarith [ht.1],by linarith⟩).2
      change physicalEnstrophyRate ν (u (s+t)) + ν * physicalLaplacianSquare (u (s+t)) ≤ K * D (s+t)^3 at hb
      have hr' := hb.trans (mul_le_mul_of_nonneg_left hpow hK.le)
      change physicalEnstrophyRate ν (u (s+t)) + k * ((-2 * ν) * D (s+t)) ≤ 0
      have hkterm : k * ((-2 * ν) * D (s+t)) = -(K * D (s+t)) := by rw [← hkν]; ring
      rw [hkterm]
      linarith [mul_nonneg hν.le (physicalLaplacianSquare_nonneg (u (s+t)))]
  have hcompact := (initial_front_enstrophy_scalar_continuity ν (s+1) a u p (global_front H _) s (by linarith)).1
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hspos.le) hcompact
  refine ⟨max (D r) 1, fun t ht => ?_⟩
  by_cases hts : t ≤ s
  · exact (hmax ⟨ht, hts⟩).trans (le_max_left _ _)
  · have hb := (hbarrier (t-s) (by linarith)).trans hZ0.le
    have he := mul_nonneg hk.le (energy_nonneg (u t))
    change D (s+(t-s)) + k * E (s+(t-s)) ≤ 1 at hb
    rw [show s + (t-s) = t by ring] at hb
    exact (show D t ≤ 1 by linarith).trans (le_max_right _ _)

/-- Finite global quartic homogeneous H¹ action of the original classical
solution, written as the squared physical enstrophy in the native normalization. -/
theorem torus_global_quartic_action (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    IntegrableOn (fun t => physicalDissipation (u t) ^ 2) (Ioi 0) := by
  obtain ⟨M, hM⟩ := torus_dissipation_bounded hν H
  have hi := (torus_total_dissipation hν H).1
  apply (hi.const_mul M).mono' (hi.aestronglyMeasurable.pow 2)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hM t ht.le) (dissipation_nonneg _)

/-- The same quartic budget for the literal normalized-cube Fourier
coefficients of the physical solution, with the unit-torus (2π) factor. -/
theorem torus_global_fourier_quartic_action (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    IntegrableOn (fun t => FourierEnstrophy (datumFourierCoeff (u t)) ^ 2) (Ioi 0) := by
  let c : ℝ := 4 * Real.pi ^ 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  apply ((torus_global_quartic_action hν H).const_mul (c⁻¹ ^ 2)).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have hs := initial_front_smooth_slices ν (t+1) a u p (global_front H _) t ⟨ht.le,by linarith⟩
  have hf : physicalDissipation (u t) = c * FourierEnstrophy (datumFourierCoeff (u t)) :=
    smoothSigmaZero_dissipation_eq_fourierEnstrophy _ hs
  change c⁻¹ ^ 2 * physicalDissipation (u t) ^ 2 = _
  rw [hf, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

#print axioms torus_global_fourier_quartic_action

#print axioms torus_dissipation_bounded
#print axioms torus_global_quartic_action

#print axioms torus_small_fourier_slice_unit_windows
#print axioms torus_energy_exponential
#print axioms torus_total_dissipation
#print axioms torus_small_dissipation_unit_windows
end
end StrongMeasureman
