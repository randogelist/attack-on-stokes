import Spine.Bridges.EuclideanHeatResponse

namespace AttackOnStokes.Bridges.EuclideanHeat
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval Topology ContDiff Real SchwartzMap TemperedDistribution
noncomputable section
open EuclideanSobolev FourierTrace
variable {d : ℕ}

theorem extension_bound (ν : ℝ) {b : Space d → ℂ} (hb : Moments b) : ∃ C : ℝ, ∀ z, ‖heatExtension ν b z‖ ≤ C := by
  obtain ⟨A,hA,h⟩ := heat.bound
  obtain ⟨B,hB,h'⟩ := oscillation.bound
  refine ⟨∫ k, (A*B)*‖b k‖,fun z => ?_⟩
  apply norm_integral_le_of_norm_le (hb.integrable.norm.const_mul (A*B))
  filter_upwards with k
  unfold value
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h _) (h' _) (norm_nonneg _) hA) (norm_nonneg _)

theorem forced_forward_extension (ν : ℝ) (hν : 0 ≤ ν) (g : ℝ → ℝ) (b : Space d → ℂ) (t : ℝ) (ht : 0 ≤ t) (x : Space d) :
    forcedExtension ν g b (t,x) = ∫ r in 0..t, g r • heatExtension ν b (t-r,x) := by
  rw [forced_forward ν hν g b t ht]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  exact congrArg (fun q : ℂ => g r • q) (heatExtension_forward ν hν b (t-r,x) (sub_nonneg.mpr hr.2))

theorem forced_pairing (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) (g : ℝ → ℝ) (hg : Continuous g)
    {b : Space d → ℂ} (hb : Moments b) (φ : 𝓢(Space d,ℂ)) :
    (∫ r in 0..t, g r • (∫ x, φ x * heatExtension ν b (t-r,x))) = ∫ x, φ x * forcedExtension ν g b (t,x) := by
  let U := heatExtension ν b
  let f := fun (r : ℝ) (x : Space d) => (g r : ℂ) * (φ x * U (t-r,x))
  have hc : Continuous (Function.uncurry f) :=
    (Complex.continuous_ofReal.comp (hg.comp continuous_fst)).mul ((φ.continuous.comp continuous_snd).mul
      ((heatExtension_smooth ν b hb).continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)))
  obtain ⟨C,hC⟩ := extension_bound ν hb
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 t)).prod volume) := by
    have hi₁ : IntegrableOn g (Ioc 0 t) := hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply ((hi₁.norm.mul_prod φ.integrable.norm).mul_const C).mono' hc.aestronglyMeasurable
    filter_upwards with z
    change ‖(g z.1 : ℂ) * (φ z.2 * U (t-z.1,z.2))‖ ≤ _
    rw [norm_mul,norm_mul,Complex.norm_real,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  have he (r : ℝ) : g r • (∫ x, φ x * U (t-r,x)) = ∫ x, f r x := by
    change (g r : ℂ) * _ = _
    rw [← integral_const_mul]
  have hφ (x : Space d) : φ x * forcedExtension ν g b (t,x) = ∫ r in Ioc 0 t, f r x := by
    rw [forced_forward_extension ν hν g b t ht,← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht]
    apply integral_congr_ae; filter_upwards with r
    change φ x * ((g r : ℂ) * U (t-r,x)) = (g r : ℂ) * (φ x * U (t-r,x))
    ring
  change (∫ r in 0..t, g r • (∫ x, φ x * U (t-r,x))) = _
  simp only [he,hφ,intervalIntegral.integral_of_le ht]
  exact integral_integral_swap hi

private theorem propagator_continuous {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (L : V →L[ℝ] V) : Continuous (StokesBand.propagator L) := by
  have hd r : HasDerivAt (StokesBand.propagator L) (StokesBand.propagator L r * L) r := hasDerivAt_exp_smul_const L r
  exact (show Differentiable ℝ (StokesBand.propagator L) from fun r => (hd r).differentiableAt).continuous


private theorem orbit_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : ℝ → V →L[ℝ] V) (bound : ∀ τ x, ‖E τ x‖ ≤ ‖x‖) (v : V) (vₙ : ℕ → V)
    (hv : Tendsto vₙ atTop (𝓝 v)) (F : ℕ → ℝ → V) (hc : ∀ n, Continuous (F n))
    (hf : ∀ n τ, 0 ≤ τ → F n τ = E τ (vₙ n)) : ContinuousOn (fun τ => E τ v) (Ici 0) := by
  have uniform : TendstoUniformlyOn F (fun τ => E τ v) atTop (Ici 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hv) ε hε] with n hn τ hτ
    rw [hf n τ hτ,dist_eq_norm,← map_sub]
    apply (bound τ _).trans_lt
    rwa [norm_sub_rev,← dist_eq_norm]
  exact uniform.continuousOn (Frequently.of_forall fun n => (hc n).continuousOn)

theorem heat_continuousOn (ν : ℝ) (hν : 0 ≤ ν) (v : spaceH d) :
    ContinuousOn (fun τ => StokesHeat.heat (euclidean d) true (ν*τ) v) (Ici 0) :=
  orbit_continuous (fun τ => StokesHeat.heat (euclidean d) true (ν*τ))
    (fun τ => StokesHeat.contract (euclidean d) true (ν*τ)) v (fun n => StokesSpectrum.P (euclidean d) n v)
    ((scale (euclidean d)).strong v)
    (fun n τ => StokesBand.propagator ((-ν) • StokesSpectrum.A (euclidean d) true n) τ (StokesSpectrum.P (euclidean d) n v))
    (fun _ => (propagator_continuous _).clm_apply continuous_const)
    (fun n _ hτ => StokesHeat.on_band (euclidean d) hν hτ true n v)

#print axioms forced_pairing

end
end AttackOnStokes.Bridges.EuclideanHeat
