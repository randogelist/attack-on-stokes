import XRegular.QFAFourierAgmon
import XRegular.QFAMildEnstrophy

/-! Integrated cubic enstrophy growth on every subinterval of the nonlinear mild window. -/
namespace AttackOnStokes.QFAEquivalence3

open Set Filter MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open scoped FourierTransform Interval BigOperators

/-- The enstrophy of the H¹ mild window at elapsed time. Outside the window
the value is the enstrophy at the nearer endpoint. -/
noncomputable def mildWindowEnstrophy {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (s : ℝ) : ℝ :=
  gradientEnergy (fun j => (w.path.val.1 (projIcc 0 w.duration w.duration_pos.le s)).val j.succ)

theorem mildWindowEnstrophy_at {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (s : Icc (0 : ℝ) w.duration) :
    mildWindowEnstrophy w s.val = ∑ j : Fin 3, ‖(w.path.val.1 s).val j.succ‖ ^ 2 := by
  simp only [mildWindowEnstrophy, gradientEnergy, projIcc_of_mem _ s.property]

theorem continuous_mildWindowEnstrophy {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : Continuous (mildWindowEnstrophy w) := by
  unfold mildWindowEnstrophy gradientEnergy
  apply continuous_finsetSum
  intro j _
  apply Continuous.pow
  apply Continuous.norm
  exact (PiLp.continuous_apply 2 _ j.succ).comp (continuous_subtype_val.comp
    (w.path.val.1.continuous.comp continuous_projIcc))

private theorem damping_integral_eq {ν : ℝ} (v : PhysicalH1Sigma) {U : Space → ComplexVector}
    (hU : U =ᵐ[volume] (𝓕 (complexifyL2 (v.val 0)) : ComplexL2)) :
    (∫ ξ, heatDampingRate ν ξ * ‖U ξ‖ ^ 2) = ν * ∑ j : Fin 3, ‖v.val j.succ‖ ^ 2 := by
  rw [← H1Spectral.four_pi_sq_mul_integral_weighted (physicalH1Sigma_weakGradient v),
    ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hU] with ξ h
  rw [h]
  unfold heatDampingRate
  ring

set_option maxHeartbeats 1000000 in
/-- Every nonlinear mild H¹ window satisfies the cubic upper bound at the
calibrated coefficient, on every closed subinterval of its lifespan. -/
theorem h1_mild_window_cubic_growth {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w.duration) :
    mildWindowEnstrophy w b ≤ mildWindowEnstrophy w a +
      27 / (32 * Real.pi ^ 4 * ν ^ 3) * ∫ s in a..b, mildWindowEnstrophy w s ^ 3 := by
  obtain ⟨U, F, _, _, hU, hF, balance⟩ := h1_mild_window_spectral_enstrophy w
  let k := heatDampingRate ν
  let diss (z : ℝ × Space) := (k z.2)^2 * ‖U z‖^2
  let work (z : ℝ × Space) := k z.2 * inner ℝ (F z) (U z)
  let W (s : ℝ) := ∫ ξ, work (s,ξ)
  let L (s : ℝ) := ∫ ξ, diss (s,ξ)
  let g (s : ℝ) := -2 * W s - 2 * L s
  let μ := (volume : Measure ℝ).restrict (Ioc 0 w.duration)
  let K := 27 / (32 * Real.pi ^ 4 * ν ^ 3)
  let D := mildWindowEnstrophy w
  let top : Icc (0 : ℝ) w.duration := ⟨w.duration, w.duration_pos.le, le_rfl⟩
  have full := balance top
  have hd : Integrable diss (μ.prod volume) := full.1
  have hw : Integrable work (μ.prod volume) := full.2.1
  have hg : Integrable g μ := (hw.integral_prod_left.const_mul (-2)).sub (hd.integral_prod_left.const_mul 2)
  have he (t : Icc (0 : ℝ) w.duration) : ν * D t.val =
      ν * (∑ j : Fin 3, ‖d.val j.succ‖ ^ 2) + ∫ s in (0 : ℝ)..t.val, g s := by
    obtain ⟨hi, hj, eqn⟩ := balance t
    change (∫ ξ, k ξ * ‖U (t.val, ξ)‖ ^ 2) + 2 * (∫ z, diss z ∂_) =
      (∫ ξ, k ξ * ‖(𝓕 (complexifyL2 (d.val 0)) : ComplexL2) ξ‖ ^ 2) -
      2 * ∫ z, work z ∂_ at eqn
    rw [damping_integral_eq _ (hU t), damping_integral_eq d Filter.EventuallyEq.rfl,
      integral_prod diss hi, integral_prod work hj] at eqn
    change ν * mildWindowEnstrophy w t.val = _
    rw [mildWindowEnstrophy_at, intervalIntegral.integral_of_le t.property.1,
      show (∫ s in Ioc 0 t.val, g s) = -2 * (∫ s in Ioc 0 t.val, W s) - 2 * (∫ s in Ioc 0 t.val, L s) by
        change (∫ s in Ioc 0 t.val, -2 * W s - 2 * L s) = _
        rw [integral_sub (hj.integral_prod_left.const_mul (-2)) (hi.integral_prod_left.const_mul 2),
          integral_const_mul, integral_const_mul] ]
    change _ + 2 * (∫ s in Ioc 0 t.val, L s) = _ - 2 * (∫ s in Ioc 0 t.val, W s) at eqn
    linarith only [eqn]
  have point : ∀ᵐ s ∂μ, g s ≤ (ν * K) * (D s)^3 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc, hF, hd.prod_right_ae]
      with s hs hf hI
    let t : Icc (0 : ℝ) w.duration := ⟨s,hs.1.le,hs.2⟩
    have h := calibrated_spectral_convection hν (physicalH1Sigma_weakGradient (w.path.val.1 t))
      (restartConvection_ae w.path w.path hs) (hU t) hf hI
    change -(2 * W s) - 2 * L s ≤ ν * (K * (∑ j : Fin 3, ‖(w.path.val.1 t).val j.succ‖ ^ 2)^3) at h
    change -2 * W s - 2 * L s ≤ (ν * K) * mildWindowEnstrophy w t.val ^ 3
    rw [mildWindowEnstrophy_at]
    linarith only [h]
  have hgi : IntegrableOn g (Ioc 0 w.duration) := hg
  have sub : Ioc a b ⊆ Ioc 0 w.duration := fun _ h => ⟨ha.trans_lt h.1, h.2.trans hb⟩
  have sub₀ : Ioc (0 : ℝ) a ⊆ Ioc 0 w.duration := fun _ h => ⟨h.1, h.2.trans (hab.trans hb)⟩
  have hig : IntervalIntegrable g volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (hgi.mono_set sub)
  have hig₀ : IntervalIntegrable g volume 0 a := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
    (hgi.mono_set sub₀)
  have cont : Continuous (fun s => (ν * K) * D s ^ 3) := continuous_const.mul ((continuous_mildWindowEnstrophy w).pow 3)
  have mono : (∫ s in a..b, g s) ≤ (ν * K) * ∫ s in a..b, D s^3 := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hig)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (cont.intervalIntegrable _ _))
      (Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono_set _ sub)) point)
  have he₁ := he ⟨a, ha, hab.trans hb⟩
  have he₂ := he ⟨b, ha.trans hab, hb⟩
  have add := intervalIntegral.integral_add_adjacent_intervals hig₀ hig
  apply (mul_le_mul_iff_right₀ hν).mp
  change ν * D b ≤ ν * (D a + K * _)
  dsimp only at he₁ he₂
  linarith only [add, mono, he₁, he₂]

end AttackOnStokes.QFAEquivalence3
