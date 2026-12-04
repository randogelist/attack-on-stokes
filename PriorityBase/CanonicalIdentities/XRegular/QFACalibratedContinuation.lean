import XRegular.QFAForwardComparison
import XRegular.QFAMildGrowth

/-! Continuation of exact-trace weak–strong comparisons beyond the Euclidean cutoff. -/
namespace AttackOnStokes.QFAEquivalence3

open Set Filter MeasureTheory MethbokeAddon.QuasiFeffermanA QFA.Representation
open scoped Interval Topology

/-- Finite weak–strong uniqueness for the native H¹ fixed point: every weak
solution with its exact initial velocity agrees throughout its mild window. -/
def H1WindowWeakComparison {ν : ℝ} (hν : 0 < ν) : Prop :=
  ∀ (d : PhysicalH1Sigma) (w : H1MildWindow hν d) (v : Velocity) (H : WeakGradient),
    LerayHopf ν (d.val 0) v H → ∀ t : Icc (0 : ℝ) w.duration, v t = (w.path.val.1 t).val 0

private noncomputable abbrev C (ν : ℝ) := 27 / (32 * Real.pi ^ 4 * ν ^ 3)
private noncomputable abbrev D (d : PhysicalH1Sigma) := gradientEnergy (fun j => d.val j.succ)

private def TraceMargin (ν ε m : ℝ) (v : SpatialL2) : Prop :=
  ∃ d : PhysicalH1Sigma, d.val 0 = v ∧ m ≤ (D d + ε)⁻¹ - C ν * (velocityEnergy v / (2 * ν))

private theorem margin_norm {ν ε m E : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hm : 0 < m)
    (d : PhysicalH1Sigma) (he : velocityEnergy (d.val 0) ≤ E)
    (gap : m ≤ (D d + ε)⁻¹ - C ν * (velocityEnergy (d.val 0) / (2 * ν))) :
    ‖d‖ ≤ Real.sqrt (E + m⁻¹) := by
  have hn := gradientEnergy_nonneg (fun j : Fin 3 => d.val j.succ)
  have hc : 0 ≤ C ν * (velocityEnergy (d.val 0) / (2*ν)) :=
    mul_nonneg (by dsimp [C]; positivity) (div_nonneg (velocityEnergy_nonneg _) (by positivity))
  have inv : m ≤ (D d + ε)⁻¹ := by linarith only [gap, hc]
  have bd := (le_inv_comm₀ hm (add_pos_of_nonneg_of_pos hn hε)).mp inv
  apply Real.le_sqrt_of_sq_le
  rw [physicalH1Sigma_norm_sq]
  exact add_le_add he ((le_add_of_nonneg_right hε.le).trans bd)

private theorem cover_by_steps {P : ℝ → Prop} {s h : ℝ} (hh : 0 < h) (initial : P s)
    (step : ∀ b, s ≤ b → P b → ∀ t ∈ Icc 0 h, P (b+t)) :
    ∀ q, s ≤ q → P q := by
  have grid (n : ℕ) : ∀ q ∈ Icc s (s + n*h), P q := by
    induction n with
    | zero =>
      intro q hq
      have eq : q = s := le_antisymm (by simpa using hq.2) hq.1
      simpa only [eq] using initial
    | succ n ih =>
      intro q hq
      have lo : s ≤ s + n*h := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
      rcases le_or_gt q (s + n*h) with low | high
      · exact ih q ⟨hq.1,low⟩
      · have hi := hq.2
        rw [Nat.cast_succ, add_mul, one_mul] at hi
        convert step (s+n*h) lo (ih _ ⟨lo,le_rfl⟩) (q-(s+n*h))
          ⟨sub_nonneg.mpr high.le, by linarith only [hi]⟩ using 1
        ring
  intro q hq
  obtain ⟨n, hn⟩ := exists_nat_ge ((q-s)/h)
  exact grid n q ⟨hq, by linarith only [(div_le_iff₀ hh).mp hn]⟩

private theorem restart_from_agreement {ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) {s T : ℝ} (hs : 0 ≤ s) (base : EnergyStart ν u G s)
    {f : ℝ → SpatialL2} (hc : ContinuousOn f (Icc 0 T))
    (eq : ∀ t ∈ Icc 0 T, u (s+t) = f t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    EnergyStart ν u G (s+t) := by
  rcases ht.1.eq_or_lt with he | hp
  · simpa only [← he, add_zero] using base
  have translated := hu.timeTranslate hs base
  have eq' (q : ℝ) (hq : q ∈ Icc 0 T) : QFA.Endpoints.Restart.timeTranslate s u q = f q := by
    simpa [QFA.Endpoints.Restart.timeTranslate, add_comm s q] using eq q hq
  have within : 𝓝[<] t ≤ 𝓝[Icc 0 T] t := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hp]
    exact nhdsWithin_mono _ (fun _ hq => ⟨hq.1,hq.2.le.trans ht.2⟩)
  have trace : Tendsto (QFA.Endpoints.Restart.timeTranslate s u) (𝓝[<] t)
      (𝓝 (QFA.Endpoints.Restart.timeTranslate s u t)) := by
    rw [eq' t ht]
    apply ((hc t ht).tendsto.mono_left within).congr'
    have hmem : ∀ᶠ q in 𝓝[<] t, q ∈ Icc 0 T := within self_mem_nhdsWithin
    exact hmem.mono fun q hq => (eq' q hq).symm
  have en := translated.energyStart_of_strong_left_trace hp trace
  intro b hb
  have z := en (b-s) (by linarith only [hb])
  change velocityEnergy (u ((b-s)+s)) +
    2*ν*(∫ q in t..b-s, gradientEnergy (G (q+s))) ≤ velocityEnergy (u (t+s)) at z
  simpa only [intervalIntegral.integral_comp_add_right (fun q => gradientEnergy (G q)) s,
    sub_add_cancel, add_comm t s] using z

private noncomputable def elapsedVelocity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) (t : ℝ) : SpatialL2 :=
  (w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val 0

private theorem continuous_elapsedVelocity {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : Continuous (elapsedVelocity w) := by
  let L : PhysicalH1Sigma →L[ℝ] SpatialL2 := (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) 0).comp
    physicalH1SigmaGraph.toSubmodule.subtypeL
  exact L.continuous.comp (w.path.val.1.continuous.comp continuous_projIcc)

private theorem window_agreement {ν : ℝ} {hν : 0 < ν} (cmp : H1WindowWeakComparison hν)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G)
    {s : ℝ} (hs : 0 ≤ s) (start : EnergyStart ν u G s)
    {d : PhysicalH1Sigma} (he : d.val 0 = u s) (w : H1MildWindow hν d) :
    ∀ t ∈ Icc 0 w.duration, u (s+t) = elapsedVelocity w t := by
  have shifted := hu.timeTranslate hs start
  rw [← he] at shifted
  intro t ht
  simpa only [QFA.Endpoints.Restart.timeTranslate, add_comm s t, elapsedVelocity,
    projIcc_of_mem _ ht] using cmp d w _ _ shifted ⟨t,ht⟩

private theorem margin_on_window {ν ε m : ℝ} {hν : 0 < ν} (hε : 0 < ε)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G)
    {s : ℝ} (hs : 0 ≤ s) (start : EnergyStart ν u G s)
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    (gap : m ≤ (D d + ε)⁻¹ - C ν * (velocityEnergy (u s) / (2*ν)))
    (eq : ∀ t ∈ Icc 0 w.duration, u (s+t) = elapsedVelocity w t)
    {t : ℝ} (ht : t ∈ Icc 0 w.duration) : TraceMargin ν ε m (u (s+t)) := by
  let D' := mildWindowEnstrophy w
  have eqD (q : ℝ) (hq : q ∈ Icc 0 w.duration) : D' q = D (w.path.val.1 ⟨q,hq⟩) :=
    mildWindowEnstrophy_at w ⟨q,hq⟩
  have zero := eqD 0 ⟨le_rfl,w.duration_pos.le⟩
  rw [w.initial] at zero
  have reciprocal := reciprocal_of_integrated_cubic ht.1 (K := C ν) (by dsimp [C]; positivity) hε
    ((continuous_mildWindowEnstrophy w).continuousOn) (fun q _ => gradientEnergy_nonneg _)
    (fun q hq => h1_mild_window_cubic_growth w le_rfl hq.1 (hq.2.trans ht.2))
  change (D' 0 + ε)⁻¹ ≤ (D' t + ε)⁻¹ + C ν * ∫ q in (0:ℝ)..t, D' q at reciprocal
  have shifted := hu.timeTranslate hs start
  have grads := shifted.spatial_weak_gradient w.duration w.duration_pos
  rw [restrict_Ioo_eq_restrict_Ioc] at grads
  have intEq : (∫ q in (0:ℝ)..t, D' q) = ∫ q in (0:ℝ)..t, gradientEnergy (G (q+s)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have gr := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (le_refl 0) ht.2) grads
    filter_upwards [gr, ae_restrict_mem measurableSet_Ioc] with q hg hq
    have hq' : q ∈ Icc 0 w.duration := ⟨hq.1.le,hq.2.trans ht.2⟩
    have v := eq q hq'
    simp only [elapsedVelocity, projIcc_of_mem _ hq', add_comm s q] at v
    change SpatialWeakGradient (u (q+s)) (G (q+s)) at hg
    rw [v] at hg
    rw [eqD q hq', spatialWeakGradient_unique hg (physicalH1Sigma_weakGradient _)]
  rw [intEq, zero, eqD t ht] at reciprocal
  have cost := shifted.energy_initial t ht.1
  change velocityEnergy (u (t+s)) + 2*ν*(∫ q in (0:ℝ)..t, gradientEnergy (G (q+s))) ≤
    velocityEnergy (u s) at cost
  rw [add_comm t s] at cost
  have cost' : (∫ q in (0:ℝ)..t, gradientEnergy (G (q+s))) ≤
      velocityEnergy (u s)/(2*ν) - velocityEnergy (u (s+t))/(2*ν) := by
    rw [← sub_div]
    exact (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr (by linarith only [cost])
  refine ⟨w.path.val.1 ⟨t,ht⟩, ?_, ?_⟩
  · simpa only [elapsedVelocity, projIcc_of_mem _ ht] using (eq t ht).symm
  · linarith only [gap, reciprocal, mul_le_mul_of_nonneg_left cost' (show 0 ≤ C ν by dsimp [C]; positivity)]

private theorem continuousOn_tail_of_uniform_windows {u : Velocity} {δ h : ℝ} (hh : 0 < h)
    (windows : ∀ s, δ ≤ s → ContinuousOn u (Icc s (s+h))) : ContinuousOn u (Ici δ) := by
  intro t ht
  change δ ≤ t at ht
  rcases ht.eq_or_lt with he | hp
  · subst t
    apply ((windows δ le_rfl) δ ⟨le_rfl, le_add_of_nonneg_right hh.le⟩).tendsto.mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right δ hh))] with q hq hq'
    exact ⟨hq,hq'.le⟩
  · let s := max δ (t-h/2)
    have hst : s < t := max_lt hp (sub_lt_self _ (half_pos hh))
    have hts : t < s+h := by linarith only [le_max_right δ (t-h/2), hh]
    exact ((windows s (le_max_left _ _)).continuousAt (Icc_mem_nhds hst hts)).continuousWithinAt

/-- At each positive viscosity, finite weak–strong comparison on H¹ mild
windows suffices for the full QFB-strength uniqueness clause at the native
Euclidean cutoff, for every supplied original weak trajectory. -/
theorem uniqueFuture_after_cutoff_of_h1_window_comparison {ν : ℝ} (hν : 0 < ν)
    (cmp : H1WindowWeakComparison hν) {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (hu : LerayHopf ν a u G) {δ : ℝ} (hδ : PhysicalRoot.cutoff ν a < δ) :
    PhysicalRoot.UniqueFuture ν u G δ := by
  by_cases ha : a = 0
  · subst a
    apply ZeroDatum.zeroDatum_uniqueFuture hu hν
    simpa [PhysicalRoot.cutoff] using hδ.le
  obtain ⟨r, hr⟩ := restart_before_physical_cutoff hν ha hu
  let M := velocityEnergy (u r.time)/(2 * ν)
  let d₀ := gradientEnergy (G r.time)
  have hnK : 0 ≤ C ν := by dsimp [C]; positivity
  obtain ⟨ε,hε,margin⟩ := exists_reciprocal_margin hnK
    (show 0 ≤ M from div_nonneg (velocityEnergy_nonneg _) (by positivity))
    (show 0 ≤ d₀ from gradientEnergy_nonneg _) (calibrated_small_budget hν r)
  let m := (d₀ + ε)⁻¹ - C ν * M
  have hm : 0 < m := margin
  let N := Real.sqrt (velocityEnergy a + m⁻¹)
  obtain ⟨h,hh,B,_,common⟩ := bounded_h1_data_common_window hν (show 0 ≤ N from Real.sqrt_nonneg _)
  let P (s : ℝ) := EnergyStart ν u G s ∧ TraceMargin ν ε m (u s)
  have init : P r.time := by
    refine ⟨r.energy_start,r.datum,r.datum_velocity,?_⟩
    have eq : D r.datum = d₀ := by simp only [D, d₀, r.datum_gradient]
    rw [eq]
  have nextW (s : ℝ) (hrs : r.time ≤ s) (hP : P s) :
      ∃ (d : PhysicalH1Sigma) (w : H1MildWindow hν d), w.duration = h ∧ d.val 0 = u s ∧
        m ≤ (D d + ε)⁻¹ - C ν * (velocityEnergy (u s)/(2*ν)) ∧
        ∀ t ∈ Icc 0 w.duration, u (s+t) = elapsedVelocity w t := by
    obtain ⟨d,hd,gap⟩ := hP.2
    have hs := r.time_pos.le.trans hrs
    have norm := margin_norm hν hε hm d (hd.symm ▸ hu.velocity_energy_le_initial hν.le hs)
      (hd.symm ▸ gap)
    obtain ⟨w, wh⟩ := (common d norm).window
    exact ⟨d,w,wh,hd,gap,window_agreement cmp hu hs hP.1 hd w⟩
  have reach := cover_by_steps hh init (by
    intro s hs hp t ht
    obtain ⟨d,w,wh,_,gap,agree⟩ := nextW s hs hp
    rw [← wh] at ht
    have hs₀ := r.time_pos.le.trans hs
    exact ⟨restart_from_agreement hu hs₀ hp.1 (continuous_elapsedVelocity w).continuousOn agree ht,
      margin_on_window hε hu hs₀ hp.1 w gap agree ht⟩)
  have hbase := (hr.trans hδ).le
  apply hu.uniqueFuture_of_local_forward_uniqueness hν.le (r.time_pos.le.trans hbase)
  · apply continuousOn_tail_of_uniform_windows hh
    intro s hs
    obtain ⟨d,w,wh,_,_,agree⟩ := nextW s (hbase.trans hs) (reach s (hbase.trans hs))
    apply ((continuous_elapsedVelocity w).comp (continuous_id.sub continuous_const)).continuousOn.congr
    intro t ht
    have i : t - s ∈ Icc 0 w.duration := ⟨sub_nonneg.mpr ht.1, by rw [wh]; linarith only [ht.2]⟩
    simpa only [add_sub_cancel, add_sub_cancel_left, Function.comp_apply, Pi.sub_apply, id_eq] using agree (t-s) i
  · intro s hs v H hv
    obtain ⟨d,w,_,hd,_,agree⟩ := nextW s (hbase.trans hs) (reach s (hbase.trans hs))
    rw [← hd] at hv
    refine ⟨w.duration,w.duration_pos,?_⟩
    intro t ht
    rw [agree t ht]
    simpa only [elapsedVelocity, projIcc_of_mem _ ht] using (cmp d w v H hv ⟨t,ht⟩).symm

/-! Bottom-Up R01: export the exact calibrated restart cover, beginning
at an arbitrary subcritical native H¹ datum. This is the same recurrence
as the original cutoff uniqueness theorem above; no new blow-up estimate
or regularity premise is used. -/

/-- The calibrated small-product threshold supplies a positive reciprocal
margin directly at elapsed time zero, without selecting a second restart. -/
theorem subcritical_calibrated_small_budget {ν : ℝ} (hν : 0 < ν)
    (d : PhysicalH1Sigma)
    (small : velocityEnergy (d.val 0) * gradientEnergy (fun j => d.val j.succ) <
      productThreshold restartParameter ν) :
    27 / (32 * Real.pi ^ 4 * ν ^ 3) * (velocityEnergy (d.val 0) / (2 * ν)) *
      gradientEnergy (fun j => d.val j.succ) < 1 := by
  have hp : restartParameter ^ 6 = 16 / (27 * Real.pi ^ 4) := by
    unfold restartParameter
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [productThreshold, hp, div_div_eq_mul_div] at small
  field_simp [Real.pi_pos.ne', hν.ne'] at small ⊢
  nlinarith only [small, mul_pos (pow_pos Real.pi_pos 4) (pow_pos hν 4)]

set_option maxHeartbeats 1000000 in
/-- R01. Given finite-window comparison, one common duration suffices at
every nonnegative elapsed time of the supplied original LH trajectory.
The trace is an actual native graph, the energy start is valid, and
agreement includes both endpoints. No smooth-tail hypothesis. -/
theorem subcritical_uniform_restart_cover {ν : ℝ} (hν : 0 < ν)
    (cmp : H1WindowWeakComparison hν) (d : PhysicalH1Sigma)
    (small : velocityEnergy (d.val 0) * gradientEnergy (fun j => d.val j.succ) <
      productThreshold restartParameter ν)
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν (d.val 0) u G) :
    ∃ h > (0 : ℝ), ∃ N : ℝ, 0 ≤ N ∧
      ∀ s ≥ (0 : ℝ), EnergyStart ν u G s ∧
        ∃ (e : PhysicalH1Sigma) (w : H1MildWindow hν e),
          e.val 0 = u s ∧ ‖e‖ ≤ N ∧ w.duration = h ∧
          ∀ t : Icc (0 : ℝ) w.duration,
            u (s + t.val) = (w.path.val.1 t).val 0 := by
  let M := velocityEnergy (d.val 0) / (2 * ν)
  let d₀ := D d
  have hnK : 0 ≤ C ν := by dsimp [C]; positivity
  have hsmall : C ν * M * d₀ < 1 :=
    subcritical_calibrated_small_budget hν d small
  obtain ⟨ε,hε,margin⟩ := exists_reciprocal_margin hnK
    (show 0 ≤ M from div_nonneg (velocityEnergy_nonneg _) (by positivity))
    (show 0 ≤ d₀ from gradientEnergy_nonneg _) hsmall
  let m := (d₀ + ε)⁻¹ - C ν * M
  have hm : 0 < m := margin
  let N := Real.sqrt (velocityEnergy (d.val 0) + m⁻¹)
  obtain ⟨h,hh,B,_,common⟩ := bounded_h1_data_common_window hν
    (show 0 ≤ N from Real.sqrt_nonneg _)
  let P (s : ℝ) := EnergyStart ν u G s ∧ TraceMargin ν ε m (u s)
  have init : P 0 := by
    refine ⟨?_,d,hu.initial.symm,?_⟩
    · intro t ht
      rw [hu.initial]
      exact hu.energy_initial t ht
    · rw [hu.initial]
  have nextW (s : ℝ) (hs : 0 ≤ s) (hP : P s) :
      ∃ (e : PhysicalH1Sigma) (w : H1MildWindow hν e),
        w.duration = h ∧ e.val 0 = u s ∧ ‖e‖ ≤ N ∧
        m ≤ (D e + ε)⁻¹ - C ν * (velocityEnergy (u s)/(2*ν)) ∧
        ∀ t ∈ Icc 0 w.duration, u (s+t) = elapsedVelocity w t := by
    obtain ⟨e,he,gap⟩ := hP.2
    have norm := margin_norm hν hε hm e
      (he.symm ▸ hu.velocity_energy_le_initial hν.le hs) (he.symm ▸ gap)
    obtain ⟨w, wh⟩ := (common e norm).window
    exact ⟨e,w,wh,he,norm,gap,window_agreement cmp hu hs hP.1 he w⟩
  have reach := cover_by_steps hh init (by
    intro s hs hp t ht
    obtain ⟨e,w,wh,_,_,gap,agree⟩ := nextW s hs hp
    rw [← wh] at ht
    exact ⟨restart_from_agreement hu hs hp.1 (continuous_elapsedVelocity w).continuousOn agree ht,
      margin_on_window hε hu hs hp.1 w gap agree ht⟩)
  refine ⟨h,hh,N,Real.sqrt_nonneg _,?_⟩
  intro s hs
  have hp := reach s hs
  obtain ⟨e,w,wh,he,hn,_,agree⟩ := nextW s hs hp
  refine ⟨hp.1,e,w,he,hn,wh,?_⟩
  intro t
  simpa only [elapsedVelocity, projIcc_of_mem _ t.property] using
    agree t.val t.property

/-- R02f. The original forward-uniqueness result consumes the uniform
windows without any energy EQUALITY or joint smoothness premise.
This isolates the future-uniqueness part of R02. -/
theorem uniqueFuture_of_uniform_restart_cover {ν δ h : ℝ} (hν : 0 < ν)
    (cmp : H1WindowWeakComparison hν) (hh : 0 < h) (hδ : 0 ≤ δ)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G)
    (cover : ∀ s ≥ (0 : ℝ),
      ∃ (e : PhysicalH1Sigma) (w : H1MildWindow hν e),
        e.val 0 = u s ∧ w.duration = h ∧
        ∀ t : Icc (0 : ℝ) w.duration, u (s + t.val) = (w.path.val.1 t).val 0) :
    PhysicalRoot.UniqueFuture ν u G δ := by
  apply hu.uniqueFuture_of_local_forward_uniqueness hν.le hδ
  · apply continuousOn_tail_of_uniform_windows hh
    intro s hs
    obtain ⟨e,w,_,wh,agree⟩ := cover s (hδ.trans hs)
    have hc : Continuous (fun t : ℝ => elapsedVelocity w (t - s)) :=
      (continuous_elapsedVelocity w).comp (continuous_id.sub continuous_const)
    apply hc.continuousOn.congr
    intro t ht
    have i : t - s ∈ Icc 0 w.duration :=
      ⟨sub_nonneg.mpr ht.1, by rw [wh]; linarith only [ht.2]⟩
    have hs' : s + (t - s) = t := by ring
    change u t = elapsedVelocity w (t - s)
    simpa only [elapsedVelocity, projIcc_of_mem _ i, hs'] using agree ⟨t-s,i⟩
  · intro s hs v H hv
    obtain ⟨e,w,he,_,agree⟩ := cover s (hδ.trans hs)
    rw [← he] at hv
    refine ⟨w.duration,w.duration_pos,?_⟩
    intro t ht
    exact (agree ⟨t,ht⟩).trans (cmp e w v H hv ⟨t,ht⟩).symm

/-- R02e, finite-window energy equality glues on the actual original
gradient. The original energy profile provides interval integrability on
every finite horizon, so addition of adjacent intervals is legitimate. -/
theorem tailEnergyEquality_of_uniform_local_energy {ν δ h : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G)
    (localEnergy : ∀ s ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) h,
      velocityEnergy (u (s+t)) +
        2*ν*(∫ q in s..s+t, gradientEnergy (G q)) = velocityEnergy (u s)) :
    PhysicalRoot.TailEnergyEquality ν u G δ := by
  let P (s : ℝ) := velocityEnergy (u s) +
    2*ν*(∫ q in δ..s, gradientEnergy (G q)) = velocityEnergy (u δ)
  have init : P δ := by simp [P]
  have reach := cover_by_steps hh init (by
    intro b hb hp t ht
    have hb₀ : 0 ≤ b := hδ.trans hb
    have hbt : b ≤ b+t := le_add_of_nonneg_right ht.1
    have horizon : 0 < b+t+1 := by linarith only [hb₀,ht.1]
    have all := hu.energyProfile.gradientEnergy_intervalIntegrable horizon
    have i₁ := all.mono_set (show uIcc δ b ⊆ uIcc (0 : ℝ) (b+t+1) by
      rw [uIcc_of_le hb, uIcc_of_le horizon.le]
      exact Icc_subset_Icc hδ (by linarith only [ht.1]))
    have i₂ := all.mono_set (show uIcc b (b+t) ⊆ uIcc (0 : ℝ) (b+t+1) by
      rw [uIcc_of_le hbt, uIcc_of_le horizon.le]
      exact Icc_subset_Icc hb₀ (by linarith))
    have step := localEnergy b hb₀ t ht
    have addI := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
    dsimp only [P] at hp ⊢
    rw [← addI]
    linarith only [hp,step])
  intro t ht
  exact reach t ht

end AttackOnStokes.QFAEquivalence3
