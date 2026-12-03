import XRegular.QNSEDWitness
import LocalizedDatum
import QFASafeH1Restart.DuhamelContinuity
import QFASafeH1Restart.RelativeTransport

/-! Localize a regular slice of the supplied QFB path and start the native
whole-space H¹ mild evolution from that exact localized datum. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set SingularClosure MethbokeAddon.QuasiFeffermanA
open PhysicalH1Divergence
open scoped ContDiff Interval Topology SchwartzMap LineDeriv

noncomputable section

/-- Pointwise zero divergence of a Euclidean Schwartz datum implies the
full-volume compact-test condition used by the physical QFA restart. -/
theorem localizedDatum_solenoidal (d : ModifiedNSE.Euclidean.Datum 3) :
    Solenoidal (d.value.toLp 2 volume) := by
  let G (j : Fin 3) := (∂_{coordinateVector j} d.value).toLp 2 volume
  apply (spatialWeakGradient_solenoidal_iff_trace_eq_zero (schwartz_spatialWeakGradient d.value)).mpr
  apply Lp.ext
  have hall : ∀ᵐ x : Space ∂volume, ∀ j, G j x = (∂_{coordinateVector j} d.value) x :=
    ae_all_iff.mpr fun j => (∂_{coordinateVector j} d.value).coeFn_toLp 2 volume
  filter_upwards [spatialGradientTrace_ae G, hall, Lp.coeFn_zero Space 2 (volume : Measure Space)]
    with x htrace hx hz
  rw [htrace, hz]
  have hdiv : (∑ j : Fin 3, (G j x) j) = 0 := by
    simp only [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact d.divergence_free x
  rw [hdiv, zero_smul]
  rfl

/-- Every window starts at the localized Schwartz datum in H¹ and solves the
native nonlinear mild equation at the original viscosity. -/
structure LocalizedMildWindow (ν : ℝ) (hν : 0 < ν)
    (v : SingularClosure.Field) (R : ℝ) where
  datum : ModifiedNSE.Euclidean.Datum 3
  agrees : EqOn datum.value v (Metric.closedBall 0 R)
  support : tsupport datum.value ⊆ Metric.closedBall 0 (3 * R)
  duration : ℝ
  duration_pos : 0 < duration
  path : PhysicalRestartPath duration
  initial : path.val.1 ⟨0, le_rfl, duration_pos.le⟩ =
    schwartzToPhysicalH1Sigma datum.value (localizedDatum_solenoidal datum)
  mild : path = freeHeatRestartPath hν duration
    (schwartzToPhysicalH1Sigma datum.value (localizedDatum_solenoidal datum)) - restartDuhamelPath hν path
  unique_in_ball : ∃ B : ℝ, ‖path‖ ≤ B ∧ ∀ y : PhysicalRestartPath duration, ‖y‖ ≤ B →
    y = freeHeatRestartPath hν duration
      (schwartzToPhysicalH1Sigma datum.value (localizedDatum_solenoidal datum)) - restartDuhamelPath hν y →
    y = path

/-- The Piola localization preserves the smooth field on any prescribed ball.
QFA's local restart theorem supplies the physical time window. -/
theorem localized_mild_window {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (v : SingularClosure.Field) (hs : ContDiff ℝ ∞ v) (hd : ∀ x, divergence v x = 0) :
    Nonempty (LocalizedMildWindow ν hν v R) := by
  obtain ⟨d, hagree, hsupp⟩ := D1Transfer.Localization.exists_localized_datum v hs hd hR
  let a := schwartzToPhysicalH1Sigma d.value (localizedDatum_solenoidal d)
  obtain ⟨T, B, hT, _, x, ⟨hB, he⟩, hu⟩ := exists_unique_mild_restart_in_ball hν a
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have h := congrArg (fun y : PhysicalRestartPath T => y.val.1 z) he
  change x.val.1 z = (freeHeatRestartPath hν T a).val.1 z - restartDuhamel hν x 0 at h
  rw [freeHeatRestartPath_initial hν hT.le] at h
  simp only [restartDuhamel, intervalIntegral.integral_same, sub_zero] at h
  exact ⟨⟨d, hagree, hsupp, T, hT, x, h, he, B, hB, fun y hy hfix => hu y ⟨hy, hfix⟩⟩⟩

/-- The restarted whole-space velocity and the given periodic representative
approach one another in local L² as elapsed time tends to zero. -/
theorem LocalizedMildWindow.local_error_tendsto {ν τ s R : ℝ} {hν : 0 < ν}
    {V : SingularClosure.Velocity} {P : SingularClosure.Pressure}
    (hc : QuasiFeffermanB.ClassicalTail ν τ V P) (hs : τ ≤ s)
    (w : LocalizedMildWindow ν hν (V s) R) :
    Tendsto (fun z : Icc (0 : ℝ) w.duration =>
      ∫ x in Metric.closedBall (0 : Space) R,
        ‖(w.path.val.1 z).val 0 x - V (s + z.val) x‖ ^ 2)
      (𝓝 (⟨0, le_rfl, w.duration_pos.le⟩ : Icc (0 : ℝ) w.duration)) (𝓝 0) := by
  let z₀ : Icc (0 : ℝ) w.duration := ⟨0, le_rfl, w.duration_pos.le⟩
  let K := Metric.closedBall (0 : Space) R
  let E (z : Icc (0 : ℝ) w.duration) := (w.path.val.1 z).val 0
  let b := w.datum.value.toLp 2 volume
  have hE : Continuous E :=
    physicalH1Velocity.continuous.comp (physicalH1SigmaToH1LI.continuous.comp w.path.val.1.continuous)
  have he₀ : E z₀ = b := by simp only [E, z₀, w.initial, schwartzToPhysicalH1Sigma_velocity, b]
  let F (z : Icc (0 : ℝ) w.duration) (x : Space) := ‖w.datum.value x - V (s + z.val) x‖ ^ 2
  have cv : Continuous (fun p : Icc (0 : ℝ) w.duration × Space => V (s + p.1.val) p.2) :=
    hc.velocity_smooth.continuousOn.comp_continuous
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun p => hs.trans (le_add_of_nonneg_right p.1.property.1))
  have cf : Continuous (Function.uncurry F) :=
    ((w.datum.value.continuous.comp continuous_snd).sub cv).norm.pow 2
  have hlim := (continuous_parametric_integral_of_continuous (μ := volume) cf
    (isCompact_closedBall (0 : Space) R)).continuousAt (x := z₀)
  have hzero : (∫ x in K, F z₀ x) = 0 := setIntegral_eq_zero_of_forall_eq_zero
    fun x hx => by simp [F, z₀, w.agrees hx]
  have htotal : Tendsto (fun z => 2 * ‖E z - b‖ ^ 2 + 2 * ∫ x in K, F z x) (𝓝 z₀) (𝓝 0) := by
    have c : Continuous (fun z => 2 * ‖E z - b‖ ^ 2) :=
      continuous_const.mul ((hE.sub continuous_const).norm.pow 2)
    have h := c.continuousAt.tendsto.add (hlim.tendsto.const_mul 2)
    change Tendsto _ _ (𝓝 (2 * ‖E z₀ - b‖ ^ 2 + 2 * ∫ x in K, F z₀ x)) at h
    simpa only [he₀, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), hzero, mul_zero, add_zero] using h
  apply squeeze_zero (fun z => integral_nonneg fun _ => sq_nonneg _) _ htotal
  intro z
  have h₁ : Integrable (fun x => ‖E z x - b x‖ ^ 2) volume :=
    ((Lp.memLp (E z)).sub (Lp.memLp b)).norm.integrable_sq
  have h₂ : IntegrableOn (F z) K volume :=
    (cf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) R)
  have hnorm : (∫ x in K, ‖E z x - b x‖ ^ 2) ≤ ‖E z - b‖ ^ 2 := by
    refine (setIntegral_le_integral h₁ (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (E z) b] with x hx using by rw [real_inner_self_eq_norm_sq, hx]; rfl
  calc
    _ ≤ ∫ x in K, 2 * ‖E z x - b x‖ ^ 2 + 2 * F z x := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((h₁.integrableOn.const_mul 2).add (h₂.const_mul 2))
      filter_upwards [ae_restrict_of_ae (s := K) (w.datum.value.coeFn_toLp 2 volume)] with x hx
      change ‖E z x - V (s + z.val) x‖ ^ 2 ≤ 2 * ‖E z x - b x‖ ^ 2 + 2 * ‖w.datum.value x - V (s + z.val) x‖ ^ 2
      have htri := dist_triangle (E z x) (b x) (V (s + z.val) x)
      simp only [dist_eq_norm] at htri
      have hbx : b x = w.datum.value x := hx
      rw [← hbx]
      nlinarith [sq_nonneg (‖E z x - b x‖ - ‖b x - V (s + z.val) x‖),
        pow_le_pow_left₀ (norm_nonneg _) htri 2]
    _ ≤ _ := by
      rw [integral_add (h₁.integrableOn.const_mul 2) (h₂.const_mul 2), integral_const_mul, integral_const_mul]
      linarith

/-- The native relative-energy inequality identifies a supplied whole-space
weak evolution with this localized QFB restart throughout its window,
including the original gradient almost everywhere. -/
theorem LocalizedMildWindow.compare_weak_path {ν R : ℝ} {hν : 0 < ν}
    {v : SingularClosure.Field} (w : LocalizedMildWindow ν hν v R)
    {u : MethbokeAddon.QuasiFeffermanA.Velocity} {G : WeakGradient}
    (hu : LerayHopf ν (w.datum.value.toLp 2 volume) u G) :
    let e := fun t => u t - (restartWindowState w.path t).val 0
    let D := fun t (j : Fin 3) => G t j - (restartWindowState w.path t).val j.succ
    (∀ t ∈ Ioc 0 w.duration, QFA.Representation.velocityEnergy (e t) +
      2 * ν * (∫ s in (0 : ℝ)..t, QFA.Representation.gradientEnergy (D s)) ≤
      -2 * ∫ s in (0 : ℝ)..t, restartTransportPairing w.path e s) →
    (∀ t : Icc (0 : ℝ) w.duration, u t.val = (w.path.val.1 t).val 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 w.duration), G t = fun j => (restartWindowState w.path t).val j.succ := by
  intro e D hbalance
  have htrace := congrArg (fun z : PhysicalH1Sigma => z.val 0) w.initial
  have heq := hu.eq_restart_on_Icc_of_relative_balance hν w.duration_pos w.path htrace hbalance
  refine ⟨heq, ?_⟩
  filter_upwards [hu.spatial_weak_gradient _ w.duration_pos, ae_restrict_mem measurableSet_Ioo] with t hG ht
  have ht' : t ∈ Icc 0 w.duration := ⟨ht.1.le, ht.2.le⟩
  have hw : u t = (restartWindowState w.path t).val 0 := by
    simpa [restartWindowState, ht'] using heq ⟨t, ht'⟩
  rw [hw] at hG
  exact spatialWeakGradient_unique hG (physicalH1Sigma_weakGradient _)

/-- In the smooth-solvability case of the A/B equivalence, the very same
localized datum also has a global finite-energy classical evolution with the
physical QFA pressure gauge. The periodic premise is the all-data statement. -/
theorem LocalizedMildWindow.classical_of_AB {ν R : ℝ} {hν : 0 < ν}
    {v : SingularClosure.Field} (w : LocalizedMildWindow ν hν v R)
    (domains : MethbokeAddon.R3Ehrenfest.NSE_A ν ↔ MethbokeAddon.EhrenfestObstruction.NSE_B ν)
    (periodic : MethbokeAddon.EhrenfestObstruction.NSE_B ν) :
    ∃ U P, PhysicalRoot.ClassicalTail ν 0 U P ∧ MethbokeAddon.R3Ehrenfest.UniformFiniteEnergy U ∧
      U 0 = w.datum.value ∧ EqOn (U 0) v (Metric.closedBall 0 R) := by
  let d : MethbokeAddon.R3Ehrenfest.SmoothDatum := ⟨w.datum.value, w.datum.divergence_free⟩
  obtain ⟨U, p, h⟩ := domains.mpr periodic d
  refine ⟨U, fun t x => p t x - p t 0, ?_, h.finite_energy, h.initial, ?_⟩
  · have c : ContDiff ℝ ∞ (fun z : ℝ × Space => (z.1, (0 : Space))) :=
      contDiff_fst.prodMk contDiff_const
    refine ⟨h.velocity_smooth, h.pressure_smooth.sub
      (h.pressure_smooth.comp c.contDiffOn (fun _ hz => hz)), h.divergence_free, ?_, ?_⟩
    · intro t ht x
      have hg : SingularClosure.gradient (fun y => p t y - p t 0) x = SingularClosure.gradient (p t) x := by
        unfold SingularClosure.gradient
        rw [fderiv_sub_const]
      rw [hg]
      exact h.equation t ht x
    · intro t _; simp
  · rw [h.initial]
    exact w.agrees

/-- Direct torus-to-whole-space direction. Keep the supplied admissible QFB
path, select its single classical representative on the tail, and start an
actual finite-energy Euclidean evolution at each later slice and radius. -/
theorem qfb_to_wholeSpace_mild {ν τ : ℝ} (hν : 0 < ν) {b : CriticalPhysicalL2}
    (hb : QuasiFeffermanB.EnergySigmaZero b) {u G} (hu : CriticalLerayHopf ν b u G)
    (hτ : QuasiFeffermanB.cutoff b ν < τ) :
    ∃ V P, QuasiFeffermanB.ClassicalTail ν τ V P ∧
      (∀ s ≥ τ, u s =ᵐ[volume.restrict unitCube] V s) ∧
      ∀ s ≥ τ, ∀ R > (0 : ℝ), Nonempty (LocalizedMildWindow ν hν (V s) R) := by
  obtain ⟨⟨V, P, hc, hrep⟩, _, _⟩ :=
    ((QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED ν hν b hb).2 u G hu).2 τ hτ
  refine ⟨V, P, hc, hrep, fun s hs R hR => localized_mild_window hν hR _ ?_ (hc.divergence_free s hs)⟩
  rw [← contDiffOn_univ]
  exact hc.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => hs)

end
end AttackOnStokes.QFAEquivalence3
