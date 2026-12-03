import XRegular.QFAWeightedTestDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Spectral regularization of an evolving finite-energy solenoidal velocity in
the quadratic Fourier graph norm, with its time derivative in kinetic energy. -/
namespace AttackOnStokes.QFAEquivalence3.SpectralSmoothing

open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform Interval Topology BigOperators
open MethbokeAddon.QuasiFeffermanA
open AttackOnStokes.Bridges.FourierTrace
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)

abbrev E := ↥(solenoidal (euclidean 3))

private noncomputable abbrev model := euclidean 3
private noncomputable def weight (ξ : Space) := 1 + ‖ξ‖^2

private theorem w_pos (ξ : Space) : 0 < weight ξ := by dsimp [weight]; positivity

private noncomputable def inverseWeight : Symbol model where
  g ξ := (weight ξ)⁻¹
  mem := memLp_top_of_bound (by dsimp [weight]; fun_prop) 1 (.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (w_pos ξ).le)]
    apply inv_le_one_of_one_le₀
    exact le_add_of_nonneg_right (sq_nonneg _) )
  even ξ := by change (weight (-ξ))⁻¹ = _; simp [weight]

private noncomputable def truncatedWeight (n : ℕ) : Symbol model where
  g ξ := if model.m ξ ≤ n then weight ξ else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le model.meas measurable_const)
    (show Measurable weight from measurable_const.add (continuous_norm.measurable.pow_const 2)) measurable_const).aestronglyMeasurable) n
    (.of_forall fun ξ => by
      split_ifs with h
      · rw [Real.norm_of_nonneg (w_pos ξ).le]
        change 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ n at h
        have hπ : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
        dsimp [weight]
        nlinarith only [h, mul_nonneg (sub_nonneg.mpr hπ) (sq_nonneg ‖ξ‖)]
      · simp)
  even ξ := by rw [model.even]; change (if _ then weight (-ξ) else _) = _; simp [weight]

/-- Recover the unweighted solenoidal spectrum from its quadratic graph coordinate. -/
noncomputable def decode : E →L[ℝ] E := multiplier model inverseWeight

/-- Band-limited approximation in the unweighted energy space. -/
noncomputable def cutoff (n : ℕ) : E →L[ℝ] E := (scale model).cut n

/-- Apply the graph weight after spectral truncation, a bounded operator on
unweighted solenoidal energy for each fixed truncation. -/
noncomputable def liftCutoff (n : ℕ) : E →L[ℝ] E := multiplier model (truncatedWeight n)

theorem decode_ae (y : E) : ∀ᵐ ξ ∂volume,
    (decode y).val ξ = (1 + ‖ξ‖^2)⁻¹ • y.val ξ := by
  exact multiplier_ae model inverseWeight y

theorem decode_eq_of_weight {y v : E}
    (h : ∀ᵐ ξ ∂volume, y.val ξ = (1 + ‖ξ‖^2) • v.val ξ) : decode y = v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [decode_ae y, h] with ξ h₁ h₂
  rw [h₁, h₂, smul_smul, inv_mul_cancel₀ (by positivity : 1 + ‖ξ‖^2 ≠ 0), one_smul]

private theorem inverse_truncate (n : ℕ) (ξ : Space) :
    (truncatedWeight n).g ξ * (inverseWeight.g ξ) = (cut model n).g ξ := by
  by_cases h : model.m ξ ≤ n <;> simp [truncatedWeight, inverseWeight, cut, h, (w_pos ξ).ne']

theorem liftCutoff_decode (n) (y : E) : liftCutoff n (decode y) = cutoff n y := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [multiplier_ae model (truncatedWeight n) (decode y), multiplier_ae model inverseWeight y,
    multiplier_ae model (cut model n) y] with ξ h₁ h₂ h₃
  exact h₁.trans ((congrArg ((truncatedWeight n).g ξ • ·) h₂).trans
    ((smul_smul _ _ _).trans ((congrArg (· • y.val ξ) (inverse_truncate n ξ)).trans h₃.symm)))

theorem decode_liftCutoff (n) (x : E) : decode (liftCutoff n x) = cutoff n x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [multiplier_ae model inverseWeight (liftCutoff n x),
    multiplier_ae model (truncatedWeight n) x, multiplier_ae model (cut model n) x] with ξ h₁ h₂ h₃
  exact h₁.trans ((congrArg (inverseWeight.g ξ • ·) h₂).trans
    ((smul_smul _ _ _).trans ((congrArg (· • x.val ξ) ((mul_comm _ _).trans (inverse_truncate n ξ))).trans h₃.symm)))

set_option maxHeartbeats 850000 in
/-- Every square-integrable time family converges to itself after spectral
truncation in the time-and-space L² norm. -/
theorem cutoff_tendsto_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → E} (hf : MemLp f 2 μ) :
    Tendsto (fun n => eLpNorm (fun t => cutoff n (f t) - f t) 2 μ) atTop (𝓝 0) := by
  let d (n : ℕ) (t : X) := cutoff n (f t) - f t
  have hd n : MemLp (d n) 2 μ := ((cutoff n).comp_memLp' hf).sub hf
  have hb (n) (t : X) : ‖d n t‖ ^ 2 ≤ 4 * ‖f t‖^2 := by
    have h := (norm_sub_le (cutoff n (f t)) (f t)).trans
      (add_le_add ((scale model).contraction n (f t)) (le_refl ‖f t‖))
    calc
      _ ≤ (‖f t‖+‖f t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ = _ := by ring
  have hlim (t : X) : Tendsto (fun n => ‖d n t‖ ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun n => cutoff n (f t)) atTop (𝓝 (f t)) := (scale model).strong (f t)
    simpa [d] using ((h.sub_const (f t)).norm.pow 2)
  have hc := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n t => ‖d n t‖^2)
    (f := fun _ => 0) (fun t => 4 * ‖f t‖^2)
    (fun n => (hd n).1.norm.pow 2) ((hf.integrable_norm_pow (p := 2) (by decide)).const_mul 4)
    (fun n => Eventually.of_forall fun t => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb n t)
    (Eventually.of_forall hlim)
  simp only [integral_zero] at hc
  have hroot := ENNReal.tendsto_ofReal (Real.continuous_sqrt.continuousAt.tendsto.comp hc)
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hroot
  apply hroot.congr
  intro n
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hd n)]
  norm_num [Function.comp_def, Real.sqrt_eq_rpow, one_div, d]

private theorem strong_uniform {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (C : ℕ → H →L[ℝ] H) (bound : ∀ n x, ‖C n x‖ ≤ ‖x‖)
    (lim : ∀ x, Tendsto (fun n => C n x) atTop (𝓝 x))
    {v : ℝ → H} {a b : ℝ} (hv : ContinuousOn v (Icc a b)) :
    TendstoUniformlyOn (fun n s => C n (v s)) v atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨S,hS,hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc.image_of_continuousOn hv).totallyBounded (ε/3) (by positivity)
  have uniform : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, dist (C n x) x < ε / 3 := hS.eventually_all.mpr (fun x _ => Metric.tendsto_nhds.mp
    (show Tendsto (fun n => C n x) atTop (𝓝 x) from lim x) (ε/3) (by positivity))
  filter_upwards [uniform] with n hn
  intro s hs
  obtain ⟨x,hx,hsx⟩ := mem_iUnion₂.mp (hcov ⟨s,hs,rfl⟩)
  have he : dist (v s) x < ε / 3 := hsx
  have hc : dist (C n x) (C n (v s)) ≤ dist x (v s) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact bound _ _
  have tr :=  (dist_triangle (v s) x (C n (v s))).trans
    (add_le_add (le_refl _) (dist_triangle x (C n x) (C n (v s))))
  rw [dist_comm x (C n x)] at tr
  rw [dist_comm x (v s)] at hc
  linarith only [tr, hc, he, hn x hx]

/-- Spectral truncation converges uniformly on compact time intervals for
every continuous energy trajectory. -/
theorem cutoff_uniform {v : ℝ → E} {a b : ℝ} (hv : ContinuousOn v (Icc a b)) :
    TendstoUniformlyOn (fun n s => cutoff n (v s)) v atTop (Icc a b) := by
  exact strong_uniform cutoff (scale model).contraction (scale model).strong hv


/-- The band-limited graph-valued trajectory is the primitive of its graph-valued
time derivative. Its decoded velocity converges uniformly, its decoded
derivative converges in L², and the trajectory converges in L² graph norm. -/
theorem regularized_primitive {T : ℝ} {v q y : ℝ → E}
    (hv : ContinuousOn v (Icc 0 T))
    (hq : MemLp q 2 (volume.restrict (Ioc 0 T)))
    (hy : MemLp y 2 (volume.restrict (Ioc 0 T)))
    (hgraph : ∀ᵐ s ∂volume.restrict (Ioc 0 T), decode (y s) = v s)
    (primitive : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, q s) :
    (∀ n, MemLp (fun s => liftCutoff n (q s)) 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ t ∈ Icc 0 T, liftCutoff n (v t) =
        liftCutoff n (v 0) + ∫ s in (0 : ℝ)..t, liftCutoff n (q s)) ∧
    TendstoUniformlyOn (fun n s => decode (liftCutoff n (v s))) v atTop (Icc 0 T) ∧
    Tendsto (fun n => eLpNorm (fun s => decode (liftCutoff n (q s)) - q s) 2
      (volume.restrict (Ioc 0 T))) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun s => liftCutoff n (v s) - y s) 2
      (volume.restrict (Ioc 0 T))) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(liftCutoff n).comp_memLp' hq, ?_⟩
    intro t ht
    let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
    have hfin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hu : IntegrableOn q (Ioc 0 T) := hq.integrable (by norm_num)
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (hu.mono_set (Ioc_subset_Ioc le_rfl ht.2))
    exact (congrArg (liftCutoff n) (primitive t ht)).trans
      ((map_add _ _ _).trans (congrArg (liftCutoff n (v 0) + ·) ((liftCutoff n).intervalIntegral_comp_comm hi).symm))
  · simpa only [decode_liftCutoff] using cutoff_uniform hv
  · simpa only [decode_liftCutoff] using cutoff_tendsto_L2 hq
  · apply (cutoff_tendsto_L2 hy).congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [hgraph] with s hs
    rw [← hs, liftCutoff_decode]

end AttackOnStokes.QFAEquivalence3.SpectralSmoothing
