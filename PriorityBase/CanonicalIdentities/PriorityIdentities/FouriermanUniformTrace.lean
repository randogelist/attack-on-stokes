import PriorityIdentities.FouriermanEndpoint

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology BoundedContinuousFunction
noncomputable section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "K" => Fin d → ℤ
local notation "T" => UnitAddTorus (Fin d)
local notation "Freq" => Lp V 1 (Measure.count : Measure K)

/-- At positive elapsed times the unweighted restart is continuous in the
norm of its frequency space, including at the former endpoint. -/
theorem fourierman_unweight_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (U : FouriermanPath h E) : ContinuousOn (fouriermanUnweight U) (Ioc 0 h) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hw : Continuous (fun t : Ioc (0:ℝ) h => t.val ^ (-(1/4:ℝ))) :=
    continuous_subtype_val.rpow_const (fun t => Or.inl t.property.1.ne')
  exact (hw.smul U.continuous).congr (fun t => by simp [fouriermanUnweight,t.property])

section LatticeSynthesis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def mode (k : K) (z : E) : C(T,E) :=
  ⟨fun x => mFourier k x • z,(mFourier k).continuous.smul continuous_const⟩

private theorem mode_norm (k : K) (z : E) : ‖mode k z‖ ≤ ‖z‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  change ‖mFourier k x • z‖ ≤ _
  simp [norm_smul,mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe]

private theorem modes_summable (F : Lp E 1 (Measure.count : Measure K)) : Summable (fun k : K => mode k (F k)) :=
  (integrable_count_iff.mp (L1.integrable_coeFn F)).of_norm_bounded (fun k => mode_norm k (F k))

/-- Uniformly convergent Fourier synthesis from the lattice Wiener algebra. -/
def fouriermanPeriodicSynthesis (F : Lp E 1 (Measure.count : Measure K)) : C(T,E) := ∑' k : K, mode k (F k)

theorem fourierman_periodic_synthesis_hasSum (F : Lp E 1 (Measure.count : Measure K)) (x : T) :
    HasSum (fun k : K => mFourier k x • F k) (fouriermanPeriodicSynthesis F x) := by
  let e : C(T,E) →L[ℂ] E := ContinuousMap.evalCLM ℂ x
  have hs := e.hasSum (modes_summable F).hasSum
  change HasSum (fun k => mFourier k x • F k) ((fouriermanPeriodicSynthesis F) x) at hs
  exact hs

private theorem synthesis_lipschitz : LipschitzWith 1 (fouriermanPeriodicSynthesis (d := d) (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have he : fouriermanPeriodicSynthesis F - fouriermanPeriodicSynthesis G = fouriermanPeriodicSynthesis (F-G) := by
    apply ContinuousMap.ext
    intro x
    apply ((fourierman_periodic_synthesis_hasSum F x).sub (fourierman_periodic_synthesis_hasSum G x)).unique
    apply (fourierman_periodic_synthesis_hasSum (F-G) x).congr_fun
    intro k
    rw [Measure.ae_count_iff.mp (Lp.coeFn_sub F G) k]
    simp only [Pi.sub_apply,smul_sub]
  rw [he,L1.norm_eq_integral_norm,integral_countable (L1.integrable_coeFn (F-G)).norm]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact HasSum.norm_le_of_bounded (modes_summable (F-G)).hasSum (integrable_count_iff.mp (L1.integrable_coeFn (F-G))).hasSum (fun k => mode_norm k ((F-G) k))

end LatticeSynthesis

/-- The extension is continuous in the spatial sup norm on a time interval
containing the old endpoint. Its trace is the spatially uniform left limit
of the original velocity. All times in this statement are physical times. -/
def FouriermanUniformTrace {D Y : Type*} [PseudoMetricSpace Y] (eval : Y → D → V)
    (u : ℝ → D → V) (s cap h : ℝ) (W : ℝ → Y) : Prop :=
  ContinuousOn W (Ioc s (s+h)) ∧ (∀ t ∈ Ioo s cap, eval (W t) = u t) ∧
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Ioo (cap-δ) cap, ∀ x, dist (u t x) (eval (W cap) x) < ε

private theorem to_uniform_trace {D Y E : Type*} [PseudoMetricSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eval : Y → D → V) (heval : ∀ F G x, dist (eval F x) (eval G x) ≤ dist F G)
    (synth : E → Y) (hc : Continuous synth) {s cap h : ℝ} (hs : s < cap) (hh : cap-s < h)
    (U : FouriermanPath h E) (u : ℝ → D → V)
    (agree : ∀ r ∈ Ioc 0 h, r < cap-s → eval (synth (fouriermanUnweight U r)) = u (s+r)) :
    FouriermanUniformTrace eval u s cap h (fun t => synth (fouriermanUnweight U (t-s))) := by
  let W := fun t => synth (fouriermanUnweight U (t-s))
  have cont : ContinuousOn W (Ioc s (s+h)) :=
    hc.comp_continuousOn ((fourierman_unweight_continuousOn U).comp
      (continuous_id.sub continuous_const).continuousOn (fun t ht => ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩))
  have eqn (t : ℝ) (ht : t ∈ Ioo s cap) : eval (W t) = u t := by
    simpa only [add_sub_cancel] using agree (t-s) ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩ (by linarith [ht.2])
  refine ⟨cont,eqn,fun ε he => ?_⟩
  have hc' : ContinuousAt W cap := cont.continuousAt (Ioc_mem_nhds hs (by linarith))
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hc' ε he
  refine ⟨min δ (cap-s),lt_min hδ (sub_pos.mpr hs),fun t ht x => ?_⟩
  have gap := ht.1
  have hs' : s < t := by linarith [min_le_right δ (cap-s)]
  rw [← eqn t ⟨hs',ht.2⟩]
  apply (heval _ _ _).trans_lt (H ?_)
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
  linarith [min_le_left δ (cap-s)]

/-- The matched whole-space mild restart has a bounded continuous spatial
velocity on both sides of the endpoint. -/
theorem fourierman_euclidean_uniform_trace {s cap h ν M : ℝ} (hs : s < cap) (hh : cap-s < h)
    (hν : 0 < ν) (hh₀ : 0 ≤ h) (f : X → V) (u : ℝ → X → V)
    (matchH : FouriermanMatchedRestart volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) f hν M h (cap-s) hh₀
      (fun r F => 𝓕⁻ (F : X → V) = u (s+r) ∧ ∀ x, ‖u (s+r) x‖ ≤ r^(-(1/4:ℝ)) * (2*M))) :
    ∃ A U : FouriermanPath h (Lp V 1 (volume : Measure X)),
      ‖A‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[volume] fun ξ => r.val^(1/4:ℝ) •
        (Real.exp (-(ν*r*‖fouriermanWave ξ.ofLp‖^2)) • f ξ)) ∧
      U = A - fouriermanPathDuhamel volume (fun ξ : X => fouriermanWave ξ.ofLp)
        (by unfold fouriermanWave; fun_prop) hν hh₀ U U ∧
      FouriermanUniformTrace (fun z : X →ᵇ V => ⇑z) u s cap h
        (fun t => Real.Lp.fourierTransformInvCLM X V (fouriermanUnweight U (t-s))) := by
  obtain ⟨A,U,hA,hU,hfree,hfix,agree⟩ := matchH
  let S := Real.Lp.fourierTransformInvCLM X V
  refine ⟨A,U,hA,hU,hfree,hfix,to_uniform_trace _ (fun F G x => BoundedContinuousFunction.dist_coe_le_dist (f := F) (g := G) x)
    S S.continuous hs hh U u ?_⟩
  intro r hr hr'
  exact (Real.Lp.coe_fourierTransformInv _).trans (agree r hr hr').1

/-- The periodic restart has a continuous velocity in the uniform norm,
given everywhere by its normally convergent lattice Fourier series. -/
theorem fourierman_periodic_uniform_trace {s cap h ν M : ℝ} (hs : s < cap) (hh : cap-s < h)
    (hν : 0 < ν) (hh₀ : 0 ≤ h) (f : K → V) (u : ℝ → C(T,V))
    (matchH : FouriermanMatchedRestart Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) f hν M h (cap-s) hh₀
      (fun r F => (∀ x : T, HasSum (fun k : K => mFourier k x • F k) (u (s+r) x)) ∧
        ‖u (s+r)‖ ≤ r^(-(1/4:ℝ)) * (2*M))) :
    ∃ A U : FouriermanPath h Freq, ‖A‖ ≤ M ∧ ‖U‖ ≤ 2*M ∧
      (∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[Measure.count] fun k => r.val^(1/4:ℝ) •
        (Real.exp (-(ν*r*‖fouriermanWave (fun j => (k j : ℝ))‖^2)) • f k)) ∧
      U = A - fouriermanPathDuhamel Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
        (measurable_of_countable _) hν hh₀ U U ∧
      FouriermanUniformTrace (fun z : C(T,V) => ⇑z) (fun t => ⇑(u t)) s cap h
        (fun t => fouriermanPeriodicSynthesis (fouriermanUnweight U (t-s))) := by
  obtain ⟨A,U,hA,hU,hfree,hfix,agree⟩ := matchH
  exact ⟨A,U,hA,hU,hfree,hfix,to_uniform_trace _ (fun F G x => ContinuousMap.dist_apply_le_dist (f := F) (g := G) x)
    fouriermanPeriodicSynthesis synthesis_lipschitz.continuous hs hh U (fun t => ⇑(u t)) (fun r hr hr' => funext fun x =>
      (fourierman_periodic_synthesis_hasSum _ x).unique ((agree r hr hr').1 x))⟩

theorem FouriermanUniformTrace.tendsto_apply {D Y : Type*} [PseudoMetricSpace Y]
    {eval : Y → D → V} {u : ℝ → D → V} {s cap h : ℝ} {W : ℝ → Y}
    (H : FouriermanUniformTrace eval u s cap h W) (x : D) :
    Tendsto (fun t => u t x) (𝓝[<] cap) (𝓝 (eval (W cap) x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hi⟩ := H.2.2 ε he
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self cap hδ)] with t ht
  exact hi t ht x

/-- A uniform kinetic-energy bound up to the old endpoint passes to the
actual restart trace even on an infinite-volume domain. -/
theorem FouriermanUniformTrace.energy_bound {D Y : Type*} [MeasurableSpace D] [PseudoMetricSpace Y]
    {eval : Y → D → V} {u : ℝ → D → V} {s cap h : ℝ} {W : ℝ → Y}
    (H : FouriermanUniformTrace eval u s cap h W) (μ : Measure D) {B : ℝ≥0∞}
    (hm : ∀ t, AEStronglyMeasurable (u t) μ)
    (bound : ∀ᶠ t in 𝓝[<] cap, eLpNorm (u t) 2 μ ≤ B) :
    eLpNorm (eval (W cap)) 2 μ ≤ B :=
  Lp.eLpNorm_le_of_ae_tendsto bound hm (Eventually.of_forall H.tendsto_apply)

/-- Integrable spatial tests see the same velocity trace. In particular every
weak divergence identity tested by an integrable gradient passes to the endpoint. -/
theorem FouriermanUniformTrace.test_limit {D Y : Type*} [MeasurableSpace D] [PseudoMetricSpace Y]
    {eval : Y → D → V} {u : ℝ → D → V} {s cap h : ℝ} {W : ℝ → Y}
    (H : FouriermanUniformTrace eval u s cap h W) (μ : Measure D)
    (hm : ∀ᶠ t in 𝓝[<] cap, AEStronglyMeasurable (u t) μ)
    (B : ℝ) (hb : ∀ x, ‖eval (W cap) x‖ ≤ B)
    (L : D → V →L[ℝ] ℝ) (hL : Integrable L μ) :
    Tendsto (fun t => ∫ x, L x (u t x) ∂μ) (𝓝[<] cap) (𝓝 (∫ x, L x (eval (W cap) x) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖L x‖ * (1+B))
  · filter_upwards [hm] with t ht
    have hc : Continuous (fun z : (V →L[ℝ] ℝ) × V => z.1 z.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hL.aestronglyMeasurable.prodMk ht)
  · obtain ⟨δ,hδ,hi⟩ := H.2.2 1 zero_lt_one
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self cap hδ)] with t ht
    apply Eventually.of_forall
    intro x
    apply ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h := dist_triangle (u t x) (eval (W cap) x) 0
    simp only [dist_zero_right] at h
    exact h.trans (add_le_add (hi t ht x).le (hb x))
  · exact hL.norm.mul_const _
  · exact Eventually.of_forall (fun x => (L x).continuous.continuousAt.tendsto.comp (H.tendsto_apply x))

theorem FouriermanUniformTrace.test_zero {D Y : Type*} [MeasurableSpace D] [PseudoMetricSpace Y]
    {eval : Y → D → V} {u : ℝ → D → V} {s cap h : ℝ} {W : ℝ → Y}
    (H : FouriermanUniformTrace eval u s cap h W) (μ : Measure D)
    (hm : ∀ᶠ t in 𝓝[<] cap, AEStronglyMeasurable (u t) μ)
    (B : ℝ) (hb : ∀ x, ‖eval (W cap) x‖ ≤ B)
    (L : D → V →L[ℝ] ℝ) (hL : Integrable L μ)
    (hz : ∀ᶠ t in 𝓝[<] cap, (∫ x, L x (u t x) ∂μ) = 0) : (∫ x, L x (eval (W cap) x) ∂μ) = 0 :=
  tendsto_nhds_unique (H.test_limit μ hm B hb L hL) (tendsto_const_nhds.congr' (hz.mono fun _ he => he.symm))

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_periodic_synthesis_hasSum
#print axioms Mejor.Fourierman.fourierman_euclidean_uniform_trace
#print axioms Mejor.Fourierman.fourierman_periodic_uniform_trace
#print axioms Mejor.Fourierman.FouriermanUniformTrace.energy_bound
#print axioms Mejor.Fourierman.FouriermanUniformTrace.test_zero
