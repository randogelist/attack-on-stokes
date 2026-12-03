import PriorityIdentities.FouriermanEuclideanFront
import PriorityIdentities.FouriermanPeriodicFlux

namespace Mejor.Fourierman
open MeasureTheory Set FourierTransform Filter
open scoped ENNReal FourierTransform
noncomputable section

/-- Under a finite squared time budget there are good slices arbitrarily
near the right endpoint whose native restart lasts more than any prescribed
multiple of the remaining time. -/
theorem fourierman_late_restart_slice {cap a κ C ν : ℝ} (hcap : 0 < cap) (ha : a < cap)
    (hκ : 0 < κ) (hC : 0 < C) (hν : 0 < ν) (Q : ℝ → ℝ) (Good : ℝ → Prop)
    (hgood : ∀ᵐ s ∂volume.restrict (Ioo 0 cap), Good s ∧ 0 ≤ Q s)
    (hbudget : (∫⁻ s in Ioo 0 cap, ENNReal.ofReal (Q s ^ 2)) < ∞) :
    ∃ s ∈ Ioo (max 0 a) cap, Good s ∧
      κ * (cap - s) < fouriermanRestartTime ν (fouriermanSliceSize C ν (Q s)) := by
  let c := ν^3 / (128 * Real.pi^3 * C^2 * κ)
  have hc : 0 < c := by dsimp [c]; positivity
  let l := max (max 0 a) (cap - 1/κ)
  have hl : l < cap := max_lt (max_lt hcap ha) (sub_lt_self _ (by positivity))
  let B := c / (cap-l)
  have hB : 0 ≤ B := (div_pos hc (sub_pos.mpr hl)).le
  by_contra! h
  have lower : ∀ᵐ s ∂volume.restrict (Ioo 0 cap), c ≤ (Q s ^ 2 + B) * (cap-s) := by
    filter_upwards [hgood, ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hg hs
    have hg₀ := sub_pos.mpr hs.2
    by_cases hlate : l < s
    · have hsmall := h s ⟨(le_max_left _ _).trans_lt hlate, hs.2⟩ hg.1
      by_cases hzero : Q s = 0
      · rw [hzero] at hsmall
        simp [fouriermanSliceSize, fouriermanRestartTime] at hsmall
        have hclose := (le_max_right _ _).trans_lt hlate
        have hgap : cap - s < 1 / κ := by linarith
        have := (lt_div_iff₀ hκ).mp hgap
        linarith only [hsmall, this, mul_comm κ (cap-s)]
      · rw [fourierman_restart_time_eq hC hν (lt_of_le_of_ne hg.2 (Ne.symm hzero))] at hsmall
        have hpos : 0 < 128 * Real.pi^3 * C^2 * Q s^2 := by positivity
        have h₁ := (div_le_iff₀ hpos).mp hsmall
        have h₂ : c ≤ Q s^2 * (cap-s) := by
          apply (div_le_iff₀ (by positivity : 0 < 128*Real.pi^3*C^2*κ)).mpr
          convert h₁ using 1
          ring
        exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hg₀.le)
    · have hgap : cap-l ≤ cap-s := by linarith [le_of_not_gt hlate]
      have h₁ : c = B * (cap-l) := (div_mul_cancel₀ _ (sub_pos.mpr hl).ne').symm
      rw [h₁]
      exact (mul_le_mul_of_nonneg_left hgap hB).trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (Q s)]) hg₀.le)
  apply wholeSpaceThree_no_finite_serrin_of_restart_bound cap c hcap hc _ lower
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) hB]
  rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.mpr ⟨hbudget, ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top⟩


variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "K" => Fin d → ℤ

/-- The spatial integral is squared before time integration. -/
def fouriermanTimeBudget {G : Type*} [MeasurableSpace G] (μ : Measure G) (weight : G → ℝ)
    (f : ℝ → G → V) (cap : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo 0 cap, (∫⁻ ξ, ENNReal.ofReal (weight ξ) * ENNReal.ofReal (‖f s ξ‖^2) ∂μ)^2

private theorem late_amplitude {G : Type*} [MeasurableSpace G] (μ : Measure G) [SFinite μ]
    {cap a κ C ν : ℝ} (hcap : 0 < cap) (ha : a < cap) (hκ : 0 < κ) (hC : 0 < C) (hν : 0 < ν)
    (weight : G → ℝ) (hw : Measurable weight) (hw₀ : ∀ ξ, 0 ≤ weight ξ)
    (f : ℝ → G → V) (hf : Measurable (Function.uncurry f))
    (hbudget : fouriermanTimeBudget μ weight f cap < ∞) :
    ∃ s ∈ Ioo (max 0 a) cap, Integrable (fun ξ => weight ξ * ‖f s ξ‖^2) μ ∧
      κ*(cap-s) < fouriermanRestartTime ν (fouriermanSliceSize C ν (∫ ξ, weight ξ * ‖f s ξ‖^2 ∂μ)) := by
  let D := fun s ξ => weight ξ * ‖f s ξ‖^2
  let Q := fun s => ∫ ξ, D s ξ ∂μ
  let E := fun s => ∫⁻ ξ, ENNReal.ofReal (D s ξ) ∂μ
  have hn (s : ℝ) (ξ : G) : 0 ≤ D s ξ := mul_nonneg (hw₀ _) (sq_nonneg _)
  have hm : Measurable (fun z : ℝ × G => D z.1 z.2) := (hw.comp measurable_snd).mul (hf.norm.pow_const _)
  have hE : Measurable E := hm.ennreal_ofReal.lintegral_prod_right'
  have hb : (∫⁻ s in Ioo 0 cap, E s ^ 2) < ∞ := by
    simpa only [fouriermanTimeBudget, E, D, ENNReal.ofReal_mul (hw₀ _)] using hbudget
  have hgood : ∀ᵐ s ∂volume.restrict (Ioo 0 cap), Integrable (D s) μ := by
    filter_upwards [ae_lt_top (hE.pow_const 2) hb.ne] with s hs
    apply (lintegral_ofReal_ne_top_iff_integrable (hm.of_uncurry_left.aestronglyMeasurable)
      (Eventually.of_forall (hn s))).mp
    intro ht
    change E s = ∞ at ht
    simp [ht] at hs
  have hreal : (∫⁻ s in Ioo 0 cap, ENNReal.ofReal (Q s ^ 2)) < ∞ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hb
    filter_upwards [hgood] with s hs
    rw [ENNReal.ofReal_pow (integral_nonneg (hn s)), ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall (hn s))]
  exact fourierman_late_restart_slice hcap ha hκ hC hν Q _ (hgood.mono fun s hs => ⟨hs,integral_nonneg (hn s)⟩) hreal

/-- The measured whole-space fixed point itself exists on the selected
interval. The amplitude is a jointly measurable representative. -/
theorem fourierman_euclidean_restart_past_endpoint [NeZero d] {cap a κ ν : ℝ} (hcap : 0 < cap)
    (ha : a < cap) (hκ : 0 < κ) (hν : 0 < ν)
    (f : ℝ → X → V) (hf : Measurable (Function.uncurry f))
    (hbudget : fouriermanTimeBudget volume (fun ξ : X => ‖ξ‖^(d-1)) f cap < ∞) :
    let C := (d : ℝ) * volume.real (Metric.ball (0 : X) 1)
    let M := fun s => fouriermanSliceSize C ν (∫ ξ : X, ‖ξ‖^(d-1) * ‖f s ξ‖^2)
    let h := fun s => fouriermanRestartTime ν (M s)
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∃ s ∈ Ioo (max 0 a) cap, κ*(cap-s) < h s ∧ FouriermanRestarts volume wave (by unfold wave fouriermanWave; fun_prop)
      (f s) hν (M s) (h s) (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le := by
  intro C M h wave
  have hC : 0 < C := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : X) zero_lt_one).ne' measure_ball_lt_top.ne)
  obtain ⟨s,hs,hi,hl⟩ := late_amplitude volume hcap ha hκ hC hν (fun ξ : X => ‖ξ‖^(d-1))
    (by fun_prop) (fun _ => by positivity) f hf hbudget
  exact ⟨s,hs,hl,fourierman_euclidean_restart hν (f s) hf.of_uncurry_left hi⟩

/-- The unit-torus counterpart uses the native nonzero lattice budget and
the mean-zero slice. -/
theorem fourierman_periodic_restart_past_endpoint [NeZero d] {cap a κ ν : ℝ} (hcap : 0 < cap)
    (ha : a < cap) (hκ : 0 < κ) (hν : 0 < ν)
    (f : ℝ → K → V) (hf : Measurable (Function.uncurry f)) (hzero : ∀ s ∈ Ioo 0 cap, f s 0 = 0)
    (hbudget : fouriermanTimeBudget Measure.count (fun k : K => fouriermanLatticeLength k ^ (d-1)) f cap < ∞) :
    let C := 2 * d * (3 : ℝ)^(d-1)
    let M := fun s => fouriermanSliceSize C ν (∑' k : K, fouriermanLatticeLength k ^ (d-1) * ‖f s k‖^2)
    let h := fun s => fouriermanRestartTime ν (M s)
    let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
    ∃ s ∈ Ioo (max 0 a) cap, κ*(cap-s) < h s ∧ FouriermanRestarts Measure.count wave (measurable_of_countable _)
      (f s) hν (M s) (h s) (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le := by
  intro C M h wave
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hC : 0 < C := by dsimp [C]; positivity
  have hw (k : K) : 0 ≤ fouriermanLatticeLength k ^ (d-1) := pow_nonneg (Real.sqrt_nonneg _) _
  obtain ⟨s,hs,hi,hl⟩ := late_amplitude Measure.count hcap ha hκ hC hν _ (measurable_of_countable _) hw f hf hbudget
  have hsumm := integrable_count_iff.mp hi
  simp only [Real.norm_of_nonneg (mul_nonneg (hw _) (sq_nonneg _))] at hsumm
  rw [integral_countable hi] at hl
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at hl
  exact ⟨s,hs,hl,fourierman_periodic_restart hν (f s) (hzero s ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩) hsumm⟩

/-- The selected restart velocity is unique even if compact subwindows
were certified with separately chosen free heat paths. -/
theorem fourierman_match_compact_subwindows {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → V) (hw : Measurable wave) (f : G → V) {ν M h B : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (restart : FouriermanRestarts μ wave hw f hν M h hh)
    (matchAt : ℝ → Lp V 1 μ → Prop)
    (compact : ∀ b, 0 < b → b < B → ∃ A U : FouriermanPath h (Lp V 1 μ),
      (∀ r : Set.Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ)) ∧
      ‖U‖ ≤ 2*M ∧ U = A - fouriermanPathDuhamel μ wave hw hν hh U U ∧
      ∀ r ∈ Set.Ioc (0:ℝ) (min b h), matchAt r (fouriermanUnweight U r)) :
    ∃ A U : FouriermanPath h (Lp V 1 μ), ‖A‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ r : Set.Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ)) ∧
      U = A - fouriermanPathDuhamel μ wave hw hν hh U U ∧
      ∀ r ∈ Set.Ioc (0:ℝ) h, r < B → matchAt r (fouriermanUnweight U r) := by
  obtain ⟨A,hA,hfree,uniq⟩ := restart
  obtain ⟨U,hu,honly⟩ := uniq
  refine ⟨A,U,hA,hu.1,hfree,hu.2,fun r hr hrB => ?_⟩
  obtain ⟨D,W,hD,hW,hfix,agree⟩ := compact r hr.1 hrB
  have he : D = A := BoundedContinuousFunction.ext fun t => Lp.ext ((hD t).trans (hfree t).symm)
  rw [he] at hfix
  have eqU := honly W ⟨hW,hfix⟩
  rw [← eqU]
  exact agree r ⟨hr.1,le_min le_rfl hr.2⟩

/-- One measured mild velocity on the full restart interval, together with
its physical readout at every elapsed time before the old endpoint. -/
def FouriermanMatchedRestart {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → V) (hw : Measurable wave) (f : G → V) {ν : ℝ} (hν : 0 < ν)
    (M h B : ℝ) (hh : 0 ≤ h) (matchAt : ℝ → Lp V 1 μ → Prop) : Prop :=
  ∃ A U : FouriermanPath h (Lp V 1 μ), ‖A‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
    (∀ r : Set.Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ)) ∧
    U = A - fouriermanPathDuhamel μ wave hw hν hh U U ∧
    ∀ r ∈ Set.Ioc (0:ℝ) h, r < B → matchAt r (fouriermanUnweight U r)

private theorem time_budget_real {G : Type*} [MeasurableSpace G] (μ : Measure G) {cap : ℝ}
    (weight : G → ℝ) (hn : ∀ ξ, 0 ≤ weight ξ) (f : ℝ → G → V)
    (hi : ∀ s ∈ Ioo 0 cap, Integrable (fun ξ => weight ξ * ‖f s ξ‖^2) μ) :
    (∫⁻ s in Ioo 0 cap, ENNReal.ofReal ((∫ ξ, weight ξ * ‖f s ξ‖^2 ∂μ)^2)) = fouriermanTimeBudget μ weight f cap := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  have hn' (ξ : G) : 0 ≤ weight ξ * ‖f s ξ‖^2 := mul_nonneg (hn _) (sq_nonneg _)
  rw [ENNReal.ofReal_pow (integral_nonneg hn'), ofReal_integral_eq_lintegral_ofReal (hi s hs) (Eventually.of_forall hn')]
  simp only [ENNReal.ofReal_mul (hn _)]

set_option maxHeartbeats 1500000 in
/-- On an open whole-space front, finite budget selects a single restart
that reconstructs the physical field at every intervening time up to the
old endpoint. The factor two leaves a positive interval on the far side. -/
theorem fourierman_euclidean_matched_past_endpoint [NeZero d] {cap a ν : ℝ} (hcap : 0 < cap)
    (ha : a < cap) (hν : 0 < ν) (u : ℝ → X → V) (hu : ∀ t, MemLp (u t) 2 volume)
    (front : ∀ s ∈ Ioo 0 cap, ∀ b ∈ Ioo 0 (cap-s), ∃ v : FouriermanEuclideanFront d ν b,
      v.velocity = fun r => u (s+r))
    (R : ℕ → ℝ → X → V) (hbase : R 0 = u) (hR : ∀ n t, MemLp (R n t) 2 volume)
    (hstep : ∀ n < d+1, ∀ t ∈ Ioo 0 cap, FouriermanEuclideanResolventStep (R n t) (R (n+1) t))
    (htop : ContinuousOn (fun s => (hR (d+1) s).toLp _) (Ioo 0 cap))
    (hbudget : fouriermanTimeBudget volume (fun ξ : X => ‖ξ‖^(d-1))
      (fun t => ⇑(𝓕 ((hu t).toLp _) : Lp V 2 volume)) cap < ∞) :
    let f := fun t => (𝓕 ((hu t).toLp _) : Lp V 2 volume)
    let C := (d : ℝ) * volume.real (Metric.ball (0 : X) 1)
    let M := fun s => fouriermanSliceSize C ν (∫ ξ : X, ‖ξ‖^(d-1) * ‖f s ξ‖^2)
    let h := fun s => fouriermanRestartTime ν (M s)
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∃ s ∈ Ioo (max 0 a) cap, 2*(cap-s) < h s ∧ FouriermanMatchedRestart volume wave
      (by unfold wave fouriermanWave; fun_prop) (f s) hν (M s) (h s) (cap-s)
      (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le
      (fun r F => 𝓕⁻ (F : X → V) = u (s+r) ∧ ∀ x, ‖u (s+r) x‖ ≤ r^(-(1/4:ℝ)) * (2*M s)) := by
  intro f C M h wave
  have hC : 0 < C := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : X) zero_lt_one).ne' measure_ball_lt_top.ne)
  let weight := fun ξ : X => ‖ξ‖^(d-1)
  let Q := fun s => ∫ ξ : X, weight ξ * ‖f s ξ‖^2
  have shift (s b : ℝ) (hs : s ∈ Ioo 0 cap) (hb : b < cap-s) :
      MapsTo (fun r => s+r) (Icc 0 b) (Ioo 0 cap) := by
    intro r hr
    exact ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
  have hi (s : ℝ) (hs : s ∈ Ioo 0 cap) : Integrable (fun ξ => weight ξ * ‖f s ξ‖^2) volume := by
    let R' := fun n (_ : ℝ) => R n s
    have H := (fourierman_euclidean_amplitude_of_derivatives (b := 0) le_rfl R' (fun n _ => hR n s)
      (fun n hn _ _ => hstep n hn s hs) (by change ContinuousOn (fun _ : ℝ => (hR (d+1) s).toLp _) _; exact continuousOn_const)).2
    have eqR : (hR 0 s).toLp _ = (hu s).toLp _ := by
      apply Lp.ext
      filter_upwards [(hR 0 s).coeFn_toLp,(hu s).coeFn_toLp] with x hx hy
      exact hx.trans ((congrFun (congrFun hbase s) x).trans hy.symm)
    change Integrable (fun ξ : X => ‖ξ‖^(d-1) * ‖(𝓕 ((hR 0 s).toLp _) : Lp V 2 volume) ξ‖^2) at H
    simpa only [eqR] using H
  have hreal := (time_budget_real volume weight (fun ξ => pow_nonneg (norm_nonneg ξ) _) (fun s => ⇑(f s)) hi).trans_lt hbudget
  obtain ⟨s,hs,_,hcross⟩ := fourierman_late_restart_slice hcap ha (by norm_num : (0:ℝ)<2) hC hν Q (fun _ => True)
    (Eventually.of_forall fun s => ⟨trivial,integral_nonneg fun ξ => mul_nonneg (pow_nonneg (norm_nonneg ξ) _) (sq_nonneg _)⟩) hreal
  have hs' : s ∈ Ioo 0 cap := ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  refine ⟨s,hs,hcross,?_⟩
  unfold FouriermanMatchedRestart
  refine fourierman_match_compact_subwindows volume wave (by unfold wave fouriermanWave; fun_prop) (f s) hν _
    (fourierman_euclidean_restart hν (f s) (Lp.stronglyMeasurable _).measurable (hi s hs')) (fun r F => 𝓕⁻ (F : X → V) = u (s+r) ∧ ∀ x, ‖u (s+r) x‖ ≤ r^(-(1/4:ℝ)) * (2*M s)) ?_
  intro b hb hb'
  obtain ⟨v,hv⟩ := front s hs' b ⟨hb,hb'⟩
  let R' := fun n r => R n (s+r)
  have he (r : ℝ) : v.velocityL2 r = (hu (s+r)).toLp _ := by
    apply Lp.ext
    filter_upwards [(v.finiteEnergy r).coeFn_toLp,(hu (s+r)).coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun (congrFun hv r) x).trans hy.symm)
  have result := fourierman_euclidean_restart_of_derivatives v hν hb.le R'
    (funext fun r => (congrFun hbase (s+r)).trans (congrFun hv r).symm) (fun n r => hR n (s+r))
    (fun n hn r hr => hstep n hn (s+r) (shift s b hs' hb' hr))
    (htop.comp (continuous_const.add continuous_id).continuousOn (shift s b hs' hb'))
  dsimp only at result
  have he0 : v.velocityL2 0 = (hu s).toLp _ := by simpa only [add_zero] using he 0
  rw [he0] at result
  simp only [hv] at result
  obtain ⟨_,A,U,_,hU,hfree,hfix,hmatch⟩ := result
  exact ⟨A,U,hfree,hU,hfix,hmatch⟩

open UnitAddTorus
local notation "T" => UnitAddTorus (Fin d)

set_option maxHeartbeats 1500000 in
/-- A mean-zero periodic physical front with finite budget has a single
mild continuation matching its Fourier series at every prior overlap time. -/
theorem fourierman_periodic_matched_past_endpoint [NeZero d] {cap a ν : ℝ} (hcap : 0 < cap)
    (ha : a < cap) (hν : 0 < ν)
    (u ut : ℝ → C(T, V)) (p : ℝ → C(T, ℂ)) (g : ℝ → C(T, V)) (Du DDu : ℝ → Fin d → C(T, V))
    (R : ℕ → ℝ → C(T, V)) (hR : R 0 = u)
    (hstep : ∀ n < (d-1)+2, ∀ t ∈ Ioo 0 cap, FouriermanTorusResolventStep (R n t) (R (n+1) t))
    (htop : ContinuousOn (R ((d-1)+2)) (Ioo 0 cap))
    (htime : ∀ t ∈ Ioo 0 cap, HasDerivAt u (ut t) t)
    (hN : ContinuousOn (fun t => fouriermanTorusAdvection (u t) (Du t)) (Ioo 0 cap))
    (hDu : ∀ t ∈ Ioo 0 cap, ∀ j, FouriermanTorusPartial (u t) (Du t j) j)
    (hDDu : ∀ t ∈ Ioo 0 cap, ∀ j, FouriermanTorusPartial (Du t j) (DDu t j) j)
    (hsol : ∀ t ∈ Ioo 0 cap, ∀ x : T, ∑ j, Du t j x j = 0)
    (hg : ∀ t ∈ Ioo 0 cap, ∀ j : Fin d, FouriermanTorusPartial (p t)
      ⟨fun x => g t x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp (g t).continuous⟩ j)
    (hm : ∀ t ∈ Ioo 0 cap, ∀ x, ut t x + (∑ j, (u t x j) • Du t j x) + g t x = ν • ∑ j, DDu t j x)
    (hzero : ∀ t ∈ Ioo 0 cap, mFourierCoeff (u t : T → V) 0 = 0)
    (hbudget : fouriermanTimeBudget Measure.count (fun k : K => fouriermanLatticeLength k ^ (d-1))
      (fun t => mFourierCoeff (u t : T → V)) cap < ∞) :
    let f := fun t => mFourierCoeff (u t : T → V)
    let C := 2 * d * (3 : ℝ)^(d-1)
    let M := fun s => fouriermanSliceSize C ν (∑' k : K, fouriermanLatticeLength k ^ (d-1) * ‖f s k‖^2)
    let h := fun s => fouriermanRestartTime ν (M s)
    let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
    ∃ s ∈ Ioo (max 0 a) cap, 2*(cap-s) < h s ∧ FouriermanMatchedRestart Measure.count wave
      (measurable_of_countable _) (f s) hν (M s) (h s) (cap-s)
      (fourierman_restart_time_pos hν (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le
      (fun r F => (∀ x : T, HasSum (fun k : K => mFourier k x • F k) (u (s+r) x)) ∧
        ‖u (s+r)‖ ≤ r^(-(1/4:ℝ)) * (2*M s)) := by
  intro f C M h wave
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hC : 0 < C := by dsimp [C]; positivity
  let weight := fun k : K => fouriermanLatticeLength k ^ (d-1)
  have hw (k : K) : 0 ≤ weight k := pow_nonneg (Real.sqrt_nonneg _) _
  have summ (s : ℝ) (hs : s ∈ Ioo 0 cap) : Summable (fun k => weight k * ‖f s k‖^2) := by
    obtain ⟨B,_,env⟩ := fourierman_periodic_envelope_of_derivatives (b := 0) le_rfl (fun n _ => R n s)
      (fun n hn _ _ => hstep n hn s hs) continuousOn_const
    apply fourierman_periodic_slice_of_envelope
    simpa only [hR] using env 0 ⟨le_rfl,le_rfl⟩
  have hi (s : ℝ) (hs : s ∈ Ioo 0 cap) : Integrable (fun k => weight k * ‖f s k‖^2) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_of_nonneg (mul_nonneg (hw _) (sq_nonneg _))] using summ s hs
  have hreal := (time_budget_real Measure.count weight hw f hi).trans_lt hbudget
  obtain ⟨s,hs,_,hcross⟩ := fourierman_late_restart_slice hcap ha (by norm_num : (0:ℝ)<2) hC hν
    (fun s => ∫ k, weight k * ‖f s k‖^2 ∂Measure.count) (fun _ => True)
    (Eventually.of_forall fun s => ⟨trivial,integral_nonneg fun k => mul_nonneg (hw k) (sq_nonneg _)⟩) hreal
  have hs' : s ∈ Ioo 0 cap := ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  rw [integral_countable (hi s hs')] at hcross
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at hcross
  refine ⟨s,hs,hcross,?_⟩
  unfold FouriermanMatchedRestart
  refine fourierman_match_compact_subwindows Measure.count wave (measurable_of_countable _) (f s) hν _
    (fourierman_periodic_restart hν (f s) (hzero s hs') (summ s hs'))
    (fun r F => (∀ x : T, HasSum (fun k : K => mFourier k x • F k) (u (s+r) x)) ∧
      ‖u (s+r)‖ ≤ r^(-(1/4:ℝ)) * (2*M s)) ?_
  intro b hb hb'
  have shift : MapsTo (fun r => s+r) (Icc 0 b) (Ioo 0 cap) := by
    intro r hr
    exact ⟨by linarith [hs'.1,hr.1],by linarith [hr.2]⟩
  have H := fourierman_periodic_restart_of_derivatives hb.le hν (fun r => u (s+r)) (fun r => ut (s+r))
    (fun r => p (s+r)) (fun r => g (s+r)) (fun r => Du (s+r)) (fun r => DDu (s+r))
    (fun n r => R n (s+r)) (funext fun r => congrFun hR (s+r))
    (fun n hn r hr => hstep n hn _ (shift hr))
    (htop.comp (continuous_const.add continuous_id).continuousOn shift)
    (fun r hr => (htime (s+r) (shift hr)).comp_const_add s r)
    (hN.comp (continuous_const.add continuous_id).continuousOn shift)
    (fun r hr => hDu _ (shift hr)) (fun r hr => hDDu _ (shift hr)) (fun r hr => hsol _ (shift hr))
    (fun r hr => hg _ (shift hr)) (fun r hr => hm _ (shift hr)) (by simpa only [add_zero] using hzero s hs')
  dsimp only at H
  rw [add_zero] at H
  obtain ⟨A,U,_,hU,hfree,hfix,hmatch⟩ := H
  exact ⟨A,U,fun r => Eventually.of_forall (hfree r),hU,hfix,hmatch⟩

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_late_restart_slice
#print axioms Mejor.Fourierman.fourierman_euclidean_restart_past_endpoint
#print axioms Mejor.Fourierman.fourierman_periodic_restart_past_endpoint
#print axioms Mejor.Fourierman.fourierman_match_compact_subwindows
#print axioms Mejor.Fourierman.fourierman_euclidean_matched_past_endpoint
#print axioms Mejor.Fourierman.fourierman_periodic_matched_past_endpoint
