import ModifiedNSE.AllDimensions

/-! Continuation of a Euclidean maximal front from physical observations on
expanding periodic boxes. Kinetic energy supplies the spatial integral on the
infinite-volume target. The source observations use the inverse NSE scaling. -/

namespace PriorityBase.ExpandingWindow
open ModifiedNSE ModifiedNSE.AllDimensions MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

/-- Interpolation between a kinetic energy bound and a velocity supremum on
Euclidean space, in the native Serrin density. -/
theorem serrinDensity_le_of_energy_bound {d : ℕ} (hd : 0 < d)
    {v : Euclidean.Field d} {B : ℝ≥0} {M : ℝ}
    (energy : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2)) ≤ (B : ℝ≥0∞))
    (bound : ∀ x, ‖v x‖ ≤ M) :
    Euclidean.serrinDensity v ≤
      ((ENNReal.ofReal M ^ (2*d-2) * (B : ℝ≥0∞)) ^ (1 / ((2*d : ℕ) : ℝ))) ^ (4 : ℕ) := by
  let q := 2*d
  have hq : 2 ≤ q := by dsimp [q]; omega
  have nonzero : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  change eLpNorm v (q : ℝ≥0∞) volume ^ 4 ≤
    ((ENNReal.ofReal M ^ (q-2) * (B : ℝ≥0∞)) ^ (1 / (q : ℝ))) ^ (4 : ℕ)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal nonzero (ENNReal.natCast_ne_top q),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast]
  apply pow_le_pow_left' _ 4
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have hc : ENNReal.ofReal M ^ (q-2) ≠ ⊤ := (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal M ^ (q-2) * ENNReal.ofReal (‖v x‖ ^ 2) := by
      apply lintegral_mono
      intro x
      have hb : ‖v x‖ₑ ≤ ENNReal.ofReal M := by simpa using ENNReal.ofReal_le_ofReal (bound x)
      change ‖v x‖ₑ ^ q ≤ ENNReal.ofReal M ^ (q-2) * ENNReal.ofReal (‖v x‖ ^ 2)
      rw [ENNReal.ofReal_pow (norm_nonneg (v x)), ofReal_norm]
      calc
        ‖v x‖ₑ ^ q = ‖v x‖ₑ ^ (q-2) * ‖v x‖ₑ ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hq]
        _ ≤ _ := mul_le_mul_left (pow_le_pow_left' hb _) _
    _ = _ := lintegral_const_mul' _ _ hc
    _ ≤ _ := mul_le_mul_right energy _

/-- If E bounds the kinetic integral, the pointwise interpolation factor is
E^(2/d) M^(4-4/d). This exponent also applies to time-dependent envelopes. -/
theorem serrinDensity_le_energy_mul_velocity {d : ℕ} (hd : 0 < d)
    {v : Euclidean.Field d} {B : ℝ≥0} {M : ℝ}
    (energy : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2)) ≤ (B : ℝ≥0∞))
    (bound : ∀ x, ‖v x‖ ≤ M) :
    Euclidean.serrinDensity v ≤ (B : ℝ≥0∞) ^ (2 / (d : ℝ)) *
      ENNReal.ofReal M ^ (4 - 4 / (d : ℝ)) := by
  apply (serrinDensity_le_of_energy_bound hd energy bound).trans_eq
  have two : 2 ≤ 2*d := by omega
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← ENNReal.rpow_mul_natCast, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast_mul, mul_comm]
  have energyExponent : 1 / ((2*d : ℕ) : ℝ) * (4 : ℕ) = 2 / (d : ℝ) := by
    push_cast
    field_simp
    norm_num
  have velocityExponent : ((2*d-2 : ℕ) : ℝ) * (1 / ((2*d : ℕ) : ℝ) * (4 : ℕ)) =
      4 - 4 / (d : ℝ) := by
    rw [Nat.cast_sub two, energyExponent]
    push_cast
    field_simp
    ring
  rw [velocityExponent, energyExponent]

/-- A finite divergent front forces every spatial velocity envelope to have
infinite time integral of its (4-4/d)-th power. -/
theorem envelope_integral_eq_top_before_terminal {d : ℕ} (hd : 0 < d)
    {ν : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d}
    {p : Euclidean.Pressure d} {τ : ℝ≥0∞} (flow : Euclidean.Evolution ν a u p τ)
    (finite : τ < ⊤)
    (terminal : (∫⁻ t in Ico (0 : ℝ) τ.toReal, Euclidean.serrinDensity (u t)) = ⊤)
    {M : ℝ → ℝ} (bound : ∀ t, Euclidean.Active τ t → ∀ x, ‖u t x‖ ≤ M t) :
    (∫⁻ t in Ico (0 : ℝ) τ.toReal, ENNReal.ofReal (M t) ^ (4 - 4 / (d : ℝ))) = ⊤ := by
  obtain ⟨B,hB⟩ := flow.energy_bound
  have cap := ENNReal.rpow_lt_top_of_nonneg (show 0 ≤ 2 / (d : ℝ) by positivity)
    (ENNReal.coe_ne_top (r := B))
  by_contra h
  have estimate : (∫⁻ t in Ico (0 : ℝ) τ.toReal, Euclidean.serrinDensity (u t)) ≤
      ∫⁻ t in Ico (0 : ℝ) τ.toReal,
        (B : ℝ≥0∞) ^ (2 / (d : ℝ)) * ENNReal.ofReal (M t) ^ (4 - 4 / (d : ℝ)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    have active : Euclidean.Active τ t := ⟨ht.1, by
      rw [← ENNReal.ofReal_toReal finite.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos flow.positive.ne' finite.ne)).mpr ht.2⟩
    exact serrinDensity_le_energy_mul_velocity hd (hB t active) (bound t active)
  rw [terminal, lintegral_const_mul' _ _ cap.ne] at estimate
  exact (ENNReal.mul_lt_top cap (lt_top_iff_ne_top.mpr h)).not_ge estimate

/-- A finite terminal time with divergent Serrin integral forces arbitrarily
large velocity somewhere before that time. -/
theorem velocity_unbounded_before_terminal {d : ℕ} (hd : 0 < d)
    {ν : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d}
    {p : Euclidean.Pressure d} {τ : ℝ≥0∞} (flow : Euclidean.Evolution ν a u p τ)
    (finite : τ < ⊤)
    (terminal : (∫⁻ t in Ico (0 : ℝ) τ.toReal, Euclidean.serrinDensity (u t)) = ⊤)
    (M : ℝ) : ∃ t, Euclidean.Active τ t ∧ ∃ x, M < ‖u t x‖ := by
  by_contra! bounded
  have inf := envelope_integral_eq_top_before_terminal hd flow finite terminal (M := fun _ => M) bounded
  rw [setLIntegral_const] at inf
  have exponent : 0 ≤ 4 - 4 / (d : ℝ) := by
    have one : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact sub_nonneg.mpr (div_le_self (by norm_num) one)
  exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg exponent ENNReal.ofReal_ne_top)
    measure_Ico_lt_top).ne inf

/-- A unit-torus solution for the dilated datum has physical velocity
L⁻¹ v(t/L²,x/L) on the box of side L. -/
def physicalVelocity {d : ℕ} (L : ℝ) (v : Physical.Velocity d) : Euclidean.Velocity d :=
  fun t x => L⁻¹ • v (t / L^2) (Periodic.quotientPoint (L⁻¹ • x))

/-- The selected periodic data may depend on the target datum and window.
The observed interior balls lie inside the respective physical cubes. -/
structure Boxes (d : ℕ) where
  datum : ℕ → PeriodicDatum d
  side : ℕ → ℝ
  positive : ∀ n, 0 < side n
  radius : ℕ → ℝ
  interior : ∀ n, 2 * radius n < side n
  grows : Tendsto radius atTop atTop

/-- Only the observation bound is uniform in box size and time. Velocity
convergence is required separately for each strictly preterminal point. -/
def Observations {d : ℕ} (boxes : Boxes d) (v : ℕ → Physical.Velocity d)
    (u : Euclidean.Velocity d) (τ : ℝ≥0∞) (H : ℝ) : Prop :=
  (∃ M : ℝ, ∀ n t, t ∈ Ico (0 : ℝ) H → ∀ x : Euclidean.Space d, ‖x‖ ≤ boxes.radius n →
    ‖physicalVelocity (boxes.side n) (v n) t x‖ ≤ M) ∧
  ∀ t ∈ Ico (0 : ℝ) H, Euclidean.Active τ t → ∀ x,
    Tendsto (fun n => physicalVelocity (boxes.side n) (v n) t x) atTop (𝓝 (u t x))

/-- A divergent finite front is incompatible with a sequence of bounded
expanding-box observations on a window that reaches the terminal time. -/
theorem lifetime_top_of_expanding_observations {d : ℕ} (hd : 0 < d)
    {ν : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d}
    {p : Euclidean.Pressure d} {τ : ℝ≥0∞} (flow : Euclidean.Evolution ν a u p τ)
    (terminal : τ < ⊤ → (∫⁻ t in Ico (0 : ℝ) τ.toReal, Euclidean.serrinDensity (u t)) = ⊤)
    (windows : ∀ H > (0 : ℝ), ∃ (boxes : Boxes d) (v : ℕ → Physical.Velocity d),
      Observations boxes v u τ H) : τ = ⊤ := by
  by_contra hτ
  have finite := lt_top_iff_ne_top.mpr hτ
  obtain ⟨boxes,v,⟨M,bound⟩,conv⟩ := windows τ.toReal (ENNReal.toReal_pos flow.positive.ne' hτ)
  obtain ⟨t,active,x,large⟩ := velocity_unbounded_before_terminal hd flow finite (terminal finite) M
  have ht : t ∈ Ico (0 : ℝ) τ.toReal := by
    refine ⟨active.1, ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos flow.positive.ne' hτ)).mp
      (by simpa only [ENNReal.ofReal_toReal hτ] using active.2)
  apply large.not_ge
  apply le_of_tendsto (conv t ht active x).norm
  filter_upwards [boxes.grows.eventually_ge_atTop ‖x‖] with n hn
  exact bound n t ht x hn

/-- Restrict the physical velocity to the observed space-time cylinder and
extend it by zero. The resulting spatial Serrin norm uses only one box. -/
def interiorVelocity {d : ℕ} (L R H : ℝ) (v : Physical.Velocity d) :
    ℝ × Euclidean.Space d → Euclidean.Space d :=
  (Ico (0 : ℝ) H ×ˢ Metric.closedBall 0 R).indicator
    (fun z => physicalVelocity L v z.1 z.2)

theorem measurable_interiorVelocity {d : ℕ} {a : Physical.Field d} {ν L R H T : ℝ}
    {v : Physical.Velocity d} {p : Periodic.Pressure d}
    (flow : Periodic.ClassicalOn ν a v p T) (hL : 0 < L) (past : H/L^2 < T) :
    Measurable (interiorVelocity L R H v) := by
  classical
  let S := Ico (0 : ℝ) H ×ˢ Metric.closedBall (0 : Euclidean.Space d) R
  let rescale : ℝ × Euclidean.Space d → ℝ × Euclidean.Space d :=
    fun z => (z.1 / L^2, L⁻¹ • z.2)
  have hc : Continuous rescale := (continuous_fst.div_const _).prodMk
    (continuous_snd.const_smul (L⁻¹))
  have maps : MapsTo rescale S (Ico (0:ℝ) T ×ˢ univ) := by
    intro z hz
    exact ⟨⟨div_nonneg hz.1.1 (sq_nonneg _), (div_lt_div_of_pos_right hz.1.2
      (sq_pos_of_pos hL)).trans past⟩, mem_univ _⟩
  have on : ContinuousOn (fun z : ℝ × Euclidean.Space d => physicalVelocity L v z.1 z.2) S :=
    (flow.smooth_velocity.continuousOn.comp hc.continuousOn maps).const_smul (L⁻¹)
  simpa only [interiorVelocity, S, piecewise_eq_indicator] using
    on.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ico.prod Metric.isClosed_closedBall.measurableSet)

private theorem measurable_serrinDensity {d : ℕ} (hd : 0 < d)
    {w : ℝ × Euclidean.Space d → Euclidean.Space d} (h : Measurable w) :
    Measurable (fun t => Euclidean.serrinDensity (fun x => w (t,x))) := by
  have nz : ((2*d : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  simp only [Euclidean.serrinDensity,
    eLpNorm_eq_lintegral_rpow_enorm_toReal nz (ENNReal.natCast_ne_top _)]
  exact (((h.enorm.pow_const _).lintegral_prod_right').pow_const _).pow_const _

/-- Two applications of Fatou give lower semicontinuity of the mixed Serrin
action on the Euclidean window, including infinite limiting action. -/
theorem serrinAction_le_liminf {d : ℕ} (hd : 0 < d) {H : ℝ}
    {w : ℕ → ℝ × Euclidean.Space d → Euclidean.Space d} {u : Euclidean.Velocity d}
    (meas : ∀ n, Measurable (w n))
    (conv : ∀ t ∈ Ico (0 : ℝ) H, ∀ᵐ x, Tendsto (fun n => w n (t,x)) atTop (𝓝 (u t x))) :
    (∫⁻ t in Ico (0 : ℝ) H, Euclidean.serrinDensity (u t)) ≤
      liminf (fun n => ∫⁻ t in Ico (0 : ℝ) H, Euclidean.serrinDensity (fun x => w n (t,x))) atTop := by
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n => measurable_serrinDensity hd (meas n))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
  have lp := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ((2*d : ℕ) : ℝ≥0∞))
    (μ := volume) (fun n => ((meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (u t) (conv t ht)
  let f := fun n => eLpNorm (fun x => w n (t,x)) ((2*d : ℕ) : ℝ≥0∞) volume
  change _ ≤ liminf (fun n => f n ^ (4 : ℕ)) atTop
  apply (pow_le_pow_left' lp 4).trans_eq
  change (liminf f atTop)^4 = liminf (fun n => f n ^ (4 : ℕ)) atTop
  simp_rw [← ENNReal.rpow_natCast]
  let I := (ENNReal.strictMono_rpow_of_pos (by norm_num : (0 : ℝ) < (4 : ℕ))).orderIsoOfSurjective _
    (ENNReal.rpow_left_bijective (by norm_num : ((4 : ℕ) : ℝ) ≠ 0)).2
  exact I.liminf_apply (f := atTop) (u := f)

/-- With pointwise preterminal agreement, a finite terminal time forces the
localized physical Serrin actions of the expanding boxes to tend to infinity. -/
theorem interior_actions_diverge_before_terminal {d : ℕ} (hd : 0 < d) {ν : ℝ}
    {τ : ℝ≥0∞} (positive : 0 < τ) (finite : τ < ⊤) {u : Euclidean.Velocity d}
    (terminal : (∫⁻ t in Ico (0 : ℝ) τ.toReal, Euclidean.serrinDensity (u t)) = ⊤)
    (boxes : Boxes d) {v : ℕ → Physical.Velocity d} {p : ℕ → Periodic.Pressure d}
    {T : ℕ → ℝ} (solves : ∀ n, Periodic.ClassicalOn ν (boxes.datum n).val (v n) (p n) (T n))
    (past : ∀ n, τ.toReal / (boxes.side n)^2 < T n)
    (conv : ∀ t, Euclidean.Active τ t → ∀ᵐ x,
      Tendsto (fun n => physicalVelocity (boxes.side n) (v n) t x) atTop (𝓝 (u t x))) :
    Tendsto (fun n => ∫⁻ t in Ico (0 : ℝ) τ.toReal, Euclidean.serrinDensity
      (fun x => interiorVelocity (boxes.side n) (boxes.radius n) τ.toReal (v n) (t,x))) atTop (𝓝 ⊤) := by
  let w := fun n => interiorVelocity (boxes.side n) (boxes.radius n) τ.toReal (v n)
  have bound := serrinAction_le_liminf hd (u := u) (w := w) (H := τ.toReal)
    (fun n => measurable_interiorVelocity (solves n) (boxes.positive n) (past n)) (by
      intro t ht
      have active : Euclidean.Active τ t := ⟨ht.1, by
        rw [← ENNReal.ofReal_toReal finite.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos positive.ne' finite.ne)).mpr ht.2⟩
      filter_upwards [conv t active] with x hx
      apply hx.congr'
      filter_upwards [boxes.grows.eventually_ge_atTop ‖x‖] with n hn
      have inside : (t,x) ∈ Ico (0 : ℝ) τ.toReal ×ˢ Metric.closedBall 0 (boxes.radius n) :=
        ⟨ht,by simpa using hn⟩
      simp only [w, interiorVelocity, indicator_of_mem inside])
  rw [terminal] at bound
  exact tendsto_of_le_liminf_of_limsup_le bound le_top

/-- Universal periodic regularity supplies global classical source solutions.
The analytical input concerns their physical velocities on growing interiors. -/
theorem nseA_of_expanding_observations {d : ℕ} (hd : 0 < d) {ν : ℝ}
    (whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (compare : ∀ (a : Euclidean.Datum d) H, 0 < H → ∃ boxes : Boxes d,
      ∀ (v : ℕ → Physical.Velocity d) (p : ℕ → Periodic.Pressure d),
        (∀ n T, 0 < T → Periodic.ClassicalOn ν (boxes.datum n).val (v n) (p n) T) →
        Observations boxes v (whole a).velocity (whole a).lifetime H) :
    NSE_B d ν → NSE_A d ν := by
  intro periodic a
  let f := whole a
  apply (Euclidean.regular_iff_top f.front).2
  apply lifetime_top_of_expanding_observations hd f.front.toEvolution f.estimates.serrin
  intro H hH
  obtain ⟨boxes,test⟩ := compare a H hH
  choose v p solves using fun n => periodic (boxes.datum n)
  exact ⟨boxes,v,test v p solves⟩

/-- Finite liminf of the scale-corrected interior actions suffices. The periodic
regularity hypothesis supplies the classical flows for the selected box data. -/
theorem nseA_of_expanding_actions {d : ℕ} (hd : 0 < d) {ν : ℝ}
    (whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (test : ∀ (a : Euclidean.Datum d) H, 0 < H → ∃ boxes : Boxes d,
      ∀ (v : ℕ → Physical.Velocity d) (p : ℕ → Periodic.Pressure d),
        (∀ n T, 0 < T → Periodic.ClassicalOn ν (boxes.datum n).val (v n) (p n) T) →
        (∀ t ∈ Ico (0 : ℝ) H, Euclidean.Active (whole a).lifetime t → ∀ᵐ x,
          Tendsto (fun n => physicalVelocity (boxes.side n) (v n) t x) atTop
            (𝓝 ((whole a).velocity t x))) ∧
        liminf (fun n => ∫⁻ t in Ico (0 : ℝ) H, Euclidean.serrinDensity
          (fun x => interiorVelocity (boxes.side n) (boxes.radius n) H (v n) (t,x))) atTop < ⊤) :
    NSE_B d ν → NSE_A d ν := by
  intro periodic a
  let f := whole a
  apply (Euclidean.regular_iff_top f.front).2
  by_contra hτ
  have pos := ENNReal.toReal_pos f.front.positive.ne' hτ
  obtain ⟨boxes,compare⟩ := test a f.lifetime.toReal pos
  choose v p solves using fun n => periodic (boxes.datum n)
  obtain ⟨conv,cap⟩ := compare v p solves
  let T := fun n => f.lifetime.toReal / (boxes.side n)^2 + 1
  have finite := lt_top_iff_ne_top.mpr hτ
  have blows := interior_actions_diverge_before_terminal hd f.front.positive finite
    (f.estimates.serrin finite) boxes (T := T)
    (fun n => solves n (T n) (by dsimp [T]; positivity))
    (fun n => by dsimp [T]; linarith) (fun t active => conv t ⟨active.1,
      (ENNReal.ofReal_lt_ofReal_iff pos).mp (by simpa only [ENNReal.ofReal_toReal hτ] using active.2)⟩ active)
  exact cap.ne blows.liminf_eq

end
end PriorityBase.ExpandingWindow
