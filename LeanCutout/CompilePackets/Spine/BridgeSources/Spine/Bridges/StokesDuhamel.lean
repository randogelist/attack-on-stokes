import Spine.Bridges.StokesEvaluation
import Spine.Bridges.StokesSpectrum
import Spine.Bridges.StokesHeat
namespace AttackOnStokes.Bridges.StokesDuhamel
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem prop_cd (L : V →L[ℝ] V) : ContDiff ℝ 1 (StokesBand.propagator L) := by
  apply contDiff_one_iff_deriv.mpr
  have hd r : HasDerivAt (StokesBand.propagator L) (StokesBand.propagator L r * L) r := hasDerivAt_exp_smul_const L r
  have hf : Differentiable ℝ (StokesBand.propagator L) := fun r => (hd r).differentiableAt
  refine ⟨hf,?_⟩
  rw [show deriv (StokesBand.propagator L) = fun r => StokesBand.propagator L r * L from funext (fun r => (hd r).deriv)]
  exact hf.continuous.mul continuous_const

private theorem kernel_meas {T t : ℝ} (L : V →L[ℝ] V) {f : ℝ → V} (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun r => StokesBand.propagator L (t-r) (f r)) (volume.restrict (Icc 0 T)) :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (((prop_cd L).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk hf.1)

/-- The backward heat kernel is an integrating factor for the bounded
band equation. The forcing requires just L² in time. -/
theorem bounded_formula {t : ℝ} (ht : 0 ≤ t) (L : V →L[ℝ] V) {y f : ℝ → V}
    (hy : AbsolutelyContinuousOnInterval y 0 t) (hf : MemLp f 2 (volume.restrict (Icc 0 t)))
    (hd : ∀ᵐ r, r ∈ Icc 0 t → HasDerivAt y (f r + L (y r)) r) :
    y t = StokesBand.propagator L t (y 0) + ∫ r in 0..t, StokesBand.propagator L (t-r) (f r) := by
  let k (r : ℝ) := StokesBand.propagator L (t-r)
  have hc : ContDiff ℝ 1 k := (prop_cd L).comp (contDiff_const.sub contDiff_id)
  have hac := StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hc.contDiffOn.absolutelyContinuousOnInterval hy
  have hi : IntervalIntegrable (fun r => k r (f r)) volume 0 t := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 t) hc.continuous.continuousOn
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    apply ((hf.integrable (by norm_num)).norm.const_mul C).mono' (kernel_meas L hf)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact ((k r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _))
  have der : ∀ᵐ r, r ∈ Icc 0 t → HasDerivAt (fun r => k r (y r)) (k r (f r)) r := by
    filter_upwards [hd] with r h hr
    have dK : HasDerivAt k (-(k r * L)) r := by
      have hh := (hasDerivAt_exp_smul_const L (t-r)).scomp r ((hasDerivAt_const r t).sub (hasDerivAt_id r))
      simpa [k,StokesBand.propagator,Function.comp_def] using hh
    apply (dK.clm_apply (h hr)).congr_deriv
    change -(k r (L (y r))) + k r (f r + L (y r)) = _
    rw [map_add]; abel
  have he := WeakTime.integral_of_ac ht hac hi der
  change (∫ r in 0..t, k r (f r)) = k t (y t) - k 0 (y 0) at he
  rw [show k t (y t) = y t by simp [k,StokesBand.propagator],show k 0 (y 0) = StokesBand.propagator L t (y 0) by simp [k] ] at he
  change y t = StokesBand.propagator L t (y 0) + ∫ r in 0..t, k r (f r)
  rw [he]; abel

variable (S : StokesInverse.Spectrum V)

private theorem projected {T ν : ℝ} (hT : 0 < T) (x : StokesInverse.X S T) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let a := x.1.1
    let f := (StokesInverse.coords S ν x).2
    let y (r : ℝ) := S.J a + ∫ q in 0..r, x.1.2.2 q
    S.cut n (y t) = StokesBand.propagator ((-ν) • S.band n) t (S.cut n (S.J a)) +
      ∫ r in 0..t, StokesBand.propagator ((-ν) • S.band n) (t-r) (S.cut n (f r)) := by
  let a := x.1.1; let u := x.1.2.1; let v := x.1.2.2; let f := (StokesInverse.coords S ν x).2
  let y (r : ℝ) := S.J a + ∫ q in 0..r, v q
  let z (r : ℝ) := S.cut n (y r)
  have he := (StokesGraph.mem_iff_primitive hT S.J a u v).mp x.2
  have hi : IntervalIntegrable (fun r => v r) volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    ((Lp.memLp v).integrable (by norm_num))
  have ha : AbsolutelyContinuousOnInterval y 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add (StokesBand.ac_integral hi)
  have hs : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT.le).symm ▸ ht)
  have hz : AbsolutelyContinuousOnInterval z 0 t :=
    StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by
      exact (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval) (ha.mono hs)
  have hd : ∀ᵐ r, r ∈ Icc 0 t → HasDerivAt z (S.cut n (f r) + ((-ν) • S.band n) (z r)) r := by
    filter_upwards [hi.ae_hasDerivAt_integral,ae_imp_of_ae_restrict he,
      ae_imp_of_ae_restrict (StokesGraph.coordinates_force_ae S.J S.D ν x)] with r hder hg hf hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    have dz := (S.cut n).hasFDerivAt.comp_hasDerivAt _ ((hder (hs ((uIcc_of_le ht.1).symm ▸ hr)) 0 left_mem_uIcc).const_add (S.J a))
    apply dz.congr_deriv
    change _ = S.cut n (f r) + (-ν) • S.band n (S.cut n (y r))
    rw [← show S.J (S.J (u r)) = y r from hg hrT,S.genProjected,show f r = v r+ν • S.D (u r) from hf hrT,map_add,map_smul,neg_smul]; abel
  have hv := ((S.cut n).comp_memLp f).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
  have H := bounded_formula ht.1 ((-ν) • S.band n) hz hv hd
  rw [show z 0 = S.cut n (S.J a) by simp [z,y] ] at H
  exact H


/-- The lower-space Duhamel integral is the limit of actual band solutions.
Contraction supplies an integrable majorant for every L² forcing. -/
theorem full {T ν : ℝ} (hT : 0 < T) (E : ℝ → V →L[ℝ] V)
    (bound : ∀ t x, ‖E t x‖ ≤ ‖x‖)
    (band : ∀ t, 0 ≤ t → ∀ n x, StokesBand.propagator ((-ν) • S.band n) t (S.cut n x) = E t (S.cut n x))
    (x : StokesInverse.X S T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let a := x.1.1
    let f := (StokesInverse.coords S ν x).2
    S.J a + ∫ r in 0..t, x.1.2.2 r = E t (S.J a) + ∫ r in 0..t, E (t-r) (f r) := by
  let a := x.1.1; let v := x.1.2.2; let f := (StokesInverse.coords S ν x).2
  let F (n : ℕ) (r : ℝ) := StokesBand.propagator ((-ν) • S.band n) (t-r) (S.cut n (f r))
  let G (r : ℝ) := E (t-r) (f r)
  have cut : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 t)) :=
    (kernel_meas ((-ν) • S.band n) ((S.cut n).comp_memLp f)).mono_measure (Measure.restrict_mono cut le_rfl)
  have hdom (n : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖F n r‖ ≤ ‖f r‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with r hr
    dsimp only [F]; rw [band _ (sub_nonneg.mpr hr.2)]; exact (bound _ _).trans (S.contraction _ _)
  have him : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Tendsto (fun n => F n r) atTop (𝓝 (G r)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with r hr
    exact ((E (t-r)).continuous.continuousAt.tendsto.comp (S.strong (f r))).congr (fun n => (band _ (sub_nonneg.mpr hr.2) n (f r)).symm)
  have hi := tendsto_integral_of_dominated_convergence (fun r => ‖f r‖) meas
    (((Lp.memLp f).integrable (by norm_num)).norm.mono_measure (Measure.restrict_mono cut le_rfl)) hdom him
  have ha := (E t).continuous.continuousAt.tendsto.comp (S.strong (S.J a))
  have hs := ha.add hi
  change _ = E t (S.J a) + ∫ r in 0..t, G r
  conv_rhs => rw [intervalIntegral.integral_of_le ht.1]
  apply tendsto_nhds_unique (S.strong (S.J a+∫ r in 0..t, v r)) (hs.congr _)
  intro n
  have hn := projected (ν:=ν) S hT x n ht
  change S.cut n (S.J a+∫ r in 0..t, v r) = StokesBand.propagator ((-ν) • S.band n) t (S.cut n (S.J a)) + ∫ r in 0..t, F n r at hn
  rw [band t ht.1] at hn
  conv_rhs at hn => rw [intervalIntegral.integral_of_le ht.1]
  exact hn.symm

/-- The full inhomogeneous Euclidean and homogeneous/inhomogeneous
periodic trajectories obey the physical heat convolution in H^(s−1),
at every time and for all L² forcing. -/
theorem native {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α) (b : Bool)
    {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : StokesGraph.trajectories (StokesSpectrum.J M) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := (StokesSpectrum.graphEquiv M b hT hν x).2
    StokesSpectrum.J M (StokesEvaluation.trace (scale M) hT x t) =
      StokesHeat.heat M b (ν*t) (StokesSpectrum.J M x.1.1) +
        ∫ r in 0..t, StokesHeat.heat M b (ν*(t-r)) (f r) := by
  dsimp only
  rw [StokesSpectrum.graphEquiv_apply]
  refine (StokesEvaluation.trace_primitive (scale M) hT x t ht).trans ?_
  exact full (StokesSpectrum.spectrum M b) hT (fun τ => StokesHeat.heat M b (ν*τ)) (fun τ => StokesHeat.contract M b (ν*τ))
    (fun _ hτ n y => StokesHeat.on_band M hν.le hτ b n y) x ht


theorem strongly_continuous {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α) (b : Bool) (x : StokesHeat.H M) :
    Continuous (fun t => StokesHeat.heat M b t x) := by
  let S := StokesSpectrum.spectrum M b
  let F (n : ℕ) (r : ℝ) := StokesBand.propagator ((-1 : ℝ) • S.band n) (max 0 r) (S.cut n x)
  have clamp (r : ℝ) (y : StokesHeat.H M) : StokesHeat.heat M b (max 0 r) y = StokesHeat.heat M b r y := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [multiplier_ae M (StokesHeat.heatSymbol M b (max 0 r)) y,multiplier_ae M (StokesHeat.heatSymbol M b r) y] with ξ h1 h2
    rw [h1,h2]; congr 2; simp [StokesHeat.heatSymbol]
  have eq (n : ℕ) (r : ℝ) : F n r = StokesHeat.heat M b r (S.cut n x) := by
    have hh := StokesHeat.on_band M (ν:=1) zero_le_one (le_max_left 0 r) b n x
    rw [one_mul,clamp] at hh; exact hh
  have hh : TendstoUniformly F (fun t => StokesHeat.heat M b t x) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (S.strong x)) ε hε] with n hn r
    rw [eq,dist_eq_norm,← map_sub]; apply (StokesHeat.contract M b r _).trans_lt
    simpa [dist_eq_norm,norm_sub_rev] using hn
  apply hh.continuous; apply Filter.Eventually.frequently; apply Filter.Eventually.of_forall; intro n
  exact ((ContinuousLinearMap.apply ℝ (StokesHeat.H M) (S.cut n x)).continuous.comp
    ((prop_cd ((-1 : ℝ) • S.band n)).continuous.comp (continuous_const.max continuous_id)))

/-- Intersection-graph convergence gives uniform convergence of the
middle-space continuous representatives on the whole horizon. -/
theorem uniform_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (R : SpectralTrace.Scale V) {T : ℝ} (hT : 0 < T) {u : ℕ → StokesGraph.trajectories R.embed T}
    {x : StokesGraph.trajectories R.embed T} (hu : Tendsto u atTop (𝓝 x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ‖StokesEvaluation.trace R hT (u n) t-StokesEvaluation.trace R hT x t‖ < ε := by
  have hh : Tendsto (fun n => (‖R.embed‖^2/T + 2)*‖u n-x‖^2) atTop (𝓝 0) := by
    simpa using (((hu.sub (tendsto_const_nhds (x:=x))).norm.pow 2).const_mul (‖R.embed‖^2/T+2))
  filter_upwards [hh.eventually_lt_const (sq_pos_of_pos hε)] with n hn t ht
  have hb := StokesEvaluation.trace_bound R hT (u n-x) t ht
  change ‖StokesEvaluation.eval R hT t ht (u n-x)‖^2 ≤ _ at hb
  rw [map_sub] at hb
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hb.trans_lt hn)


#print axioms strongly_continuous
#print axioms native
#print axioms bounded_formula
end
end AttackOnStokes.Bridges.StokesDuhamel
