import PriorityIdentities.FouriermanRestart

namespace Mejor.Fourierman
open FourierTransform MeasureTheory Convolution
open scoped ContDiff FourierTransform SchwartzMap InnerProductSpace
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℂ (Fin d)

private theorem restart_complex_real_smul (a : ℝ) (v : V) : (a : ℂ) • v = a • v := by
  calc
    (a : ℂ) • v = (a • (1 : ℂ)) • v := by rw [Complex.real_smul, mul_one]
    _ = a • ((1 : ℂ) • v) := smul_assoc _ _ _
    _ = _ := by rw [one_smul]

private theorem restart_fourier_inversion_ae (f : X → V) (hf : Integrable f)
    (hi : Integrable (𝓕⁻ f)) : 𝓕 (𝓕⁻ f) =ᵐ[volume] f := by
  let L := innerₗ (EuclideanSpace ℝ (Fin d))
  have hc : Continuous (fun p : X × X => L p.1 p.2) := continuous_fst.inner continuous_snd
  have hs : L.flip = L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have hn : (-L).flip = -L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact congrArg Neg.neg (real_inner_comm x y)
  have he := Real.continuous_fourierChar
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (VectorFourier.fourierIntegral_continuous he hc hi).locallyIntegrable
  · exact hf.locallyIntegrable
  · intro g hg hgcompact
    have hcpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
    have hdiff : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(X, ℂ) := hcpt.toSchwartzMap hdiff
    have hp (x : X) : ψ x = (g x : ℂ) := rfl
    have h₁ := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
      (μ := (volume : Measure X)) (ν := (volume : Measure X)) he hc ψ.integrable hi
    have h₂ := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -L)
      (μ := (volume : Measure X)) (ν := (volume : Measure X)) he hc.neg (𝓕 ψ : 𝓢(X, ℂ)).integrable hf
    rw [hs] at h₁
    rw [hn] at h₂
    change (∫ x, (𝓕 ψ : 𝓢(X, ℂ)) x • (𝓕⁻ f) x) = ∫ x, ψ x • (𝓕 (𝓕⁻ f)) x at h₁
    change (∫ x, (𝓕⁻ ((𝓕 ψ : 𝓢(X, ℂ)) : X → ℂ)) x • f x) = ∫ x, (𝓕 ψ : 𝓢(X, ℂ)) x • (𝓕⁻ f) x at h₂
    rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at h₂
    have h := h₁.symm.trans h₂.symm
    simpa only [hp, restart_complex_real_smul] using h

/-- The j-th row of the physical velocity flux is the inverse transform
of the corresponding frequency convolution for finite-energy velocities. -/
private theorem restart_flux_row (f g : X → V) (hf : Integrable f) (hg : Integrable g)
    (hu : MemLp (𝓕⁻ f) 2 volume) (hv : MemLp (𝓕⁻ g) 2 volume) (j : Fin d) :
    𝓕 (fun x : X => (((𝓕⁻ f : X → V) x) j) • ((𝓕⁻ g : X → V) x)) =ᵐ[volume]
      fun ξ => ∫ y, (f y j) • g (ξ - y) := by
  let e : V →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) j
  let B : V →L[ℂ] V →L[ℂ] V := e.smulRight (ContinuousLinearMap.id ℂ V)
  let c := convolution f g B volume
  have hc : Integrable c := hf.integrable_convolution B hg
  have he : 𝓕⁻ c = fun x : X => (((𝓕⁻ f : X → V) x) j) • ((𝓕⁻ g : X → V) x) := by
    funext x
    simp only [Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_bilin_convolution_eq B hf hg (-x)
  have hi : Integrable (𝓕⁻ c) := by
    rw [he, ← memLp_one_iff_integrable]
    exact hv.smul (hu.continuousLinearMap_comp e)
  have h := restart_fourier_inversion_ae c hc hi
  rwa [he] at h

/-- For Euclidean finite-energy velocities with integrable Fourier amplitudes,
the bilinear operator used by the restart is the heat multiplier times the
Leray projection of the Fourier divergence of the physical velocity flux. -/
theorem fourierman_euclidean_heat_flux (f g : Lp V 1 (volume : Measure X))
    (hu : MemLp (𝓕⁻ (f : X → V)) 2 volume) (hv : MemLp (𝓕⁻ (g : X → V)) 2 volume)
    {b : ℝ} (hb : 0 < b) :
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∀ᵐ ξ ∂volume,
      fouriermanHeatL1Bilinear volume wave (by unfold wave fouriermanWave; fun_prop) b hb f g ξ =
        Real.exp (-b * ‖wave ξ‖ ^ 2) • (ℂ ∙ wave ξ)ᗮ.starProjection
          (Complex.I • ∑ j : Fin d, (starRingEnd ℂ (wave ξ j)) •
            (𝓕 (fun x : X => (((𝓕⁻ (f : X → V) : X → V) x) j) •
              ((𝓕⁻ (g : X → V) : X → V) x)) : X → V) ξ) := by
  let wave := fun ξ : X => fouriermanWave ξ.ofLp
  have hw : Measurable wave := by unfold wave fouriermanWave; fun_prop
  have hrow := ae_all_iff.mpr (restart_flux_row (f : X → V) g
    (L1.integrable_coeFn f) (L1.integrable_coeFn g) hu hv)
  filter_upwards [fourierman_heat_flux_rows volume wave hw f g hb, hrow] with ξ hconv hrow
  simpa only [hrow] using hconv

/-- The inverse Fourier integral of an integrable Plancherel transform represents its L² datum. -/
theorem fourierman_euclidean_inverse_ae (u : Lp V 2 (volume : Measure X))
    (hf : Integrable (𝓕 u : Lp V 2 volume)) :
    𝓕⁻ ((𝓕 u : Lp V 2 volume) : X → V) =ᵐ[volume] (u : X → V) := by
  let L := -innerₗ (EuclideanSpace ℝ (Fin d))
  have hc : Continuous (fun p : X × X => L p.1 p.2) := (continuous_fst.inner continuous_snd).neg
  have hs : L.flip = L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact congrArg Neg.neg (real_inner_comm x y)
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hc hf).locallyIntegrable
  · exact (Lp.memLp u).locallyIntegrable (by norm_num)
  · intro g hg hgcompact
    have hcpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
    have hdiff : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(X, ℂ) := hcpt.toSchwartzMap hdiff
    have hp (x : X) : ψ x = (g x : ℂ) := rfl
    have h₁ := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
      (μ := (volume : Measure X)) (ν := (volume : Measure X)) Real.continuous_fourierChar hc ψ.integrable hf
    rw [hs] at h₁
    change (∫ x, (𝓕⁻ (ψ : X → ℂ)) x • (𝓕 u : Lp V 2 volume) x) =
      ∫ x, ψ x • (𝓕⁻ ((𝓕 u : Lp V 2 volume) : X → V)) x at h₁
    rw [← SchwartzMap.fourierInv_coe] at h₁
    have h₂ := congrArg (fun U : 𝓢'(X, V) => U ψ) (Lp.fourierInv_toTemperedDistribution_eq (𝓕 u))
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
      fourierInv_fourier_eq] at h₂
    have h := h₁.symm.trans h₂
    simpa only [hp, restart_complex_real_smul] using h

/-- Inverse Fourier synthesis of an integrable Plancherel amplitude
agrees everywhere with its continuous physical representative. -/
theorem fourierman_euclidean_synthesis (u : X → V) (hu : MemLp u 2 volume) (hc : Continuous u)
    (F : Lp V 1 (volume : Measure X)) (hF : ⇑F =ᵐ[volume] ⇑(𝓕 (hu.toLp u) : Lp V 2 volume)) :
    𝓕⁻ (F : X → V) = u := by
  have hf := (L1.integrable_coeFn F).congr hF
  have he : 𝓕⁻ (F : X → V) = 𝓕⁻ (⇑(𝓕 (hu.toLp u) : Lp V 2 volume)) := by
    funext x
    simp only [Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_congr_ae hF _
  apply MeasureTheory.Measure.eq_of_ae_eq (μ := volume) _ _ hc
  · rw [he]
    exact (fourierman_euclidean_inverse_ae (hu.toLp u) hf).trans hu.coeFn_toLp
  · exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd : Continuous (fun z : X × X => inner ℝ z.1 z.2)).neg (L1.integrable_coeFn F)

private theorem restart_wave_component (ξ : X) (j : Fin d) :
    starRingEnd ℂ (fouriermanWave ξ.ofLp j) = ((2 * Real.pi * ξ j : ℝ) : ℂ) := by
  change starRingEnd ℂ ((2 * Real.pi : ℝ) • (ξ j : ℂ)) = _
  rw [Complex.real_smul]
  rw [← Complex.ofReal_mul, Complex.conj_ofReal]

set_option maxHeartbeats 1000000 in
/-- The measured restart nonlinearity for the Plancherel transforms of two
physical finite-energy velocities. The product inside the Fourier transform
uses the original physical representatives. -/
theorem fourierman_euclidean_physical_flux (u v : Lp V 2 (volume : Measure X))
    (hf : Integrable (𝓕 u : Lp V 2 volume)) (hg : Integrable (𝓕 v : Lp V 2 volume))
    {b : ℝ} (hb : 0 < b) :
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∀ᵐ ξ ∂volume,
      fouriermanHeatL1Bilinear volume wave (by unfold wave fouriermanWave; fun_prop) b hb
        (hf.toL1 _) (hg.toL1 _) ξ =
        Real.exp (-b * ‖wave ξ‖ ^ 2) • (ℂ ∙ wave ξ)ᗮ.starProjection
          (Complex.I • ∑ j : Fin d, ((2 * Real.pi * ξ j : ℝ) : ℂ) •
            (𝓕 (fun x : X => (u x j) • v x) : X → V) ξ) := by
  have inv (w : Lp V 2 (volume : Measure X)) (hw : Integrable (𝓕 w : Lp V 2 volume)) :
      𝓕⁻ ((hw.toL1 _ : Lp V 1 volume) : X → V) =ᵐ[volume] (w : X → V) := by
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun x => ?_) (fourierman_euclidean_inverse_ae w hw)
    simp only [Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_congr_ae hw.coeFn_toL1 _
  have hu := inv u hf
  have hv := inv v hg
  have he (j : Fin d) : (fun x : X => (((𝓕⁻ ((hf.toL1 _ : Lp V 1 volume) : X → V) : X → V) x) j) •
      ((𝓕⁻ ((hg.toL1 _ : Lp V 1 volume) : X → V) : X → V) x)) =ᵐ[volume] fun x => (u x j) • v x := by
    filter_upwards [hu, hv] with x hx hy
    rw [hx, hy]
  filter_upwards [fourierman_euclidean_heat_flux (hf.toL1 _) (hg.toL1 _)
    ((Lp.memLp u).ae_eq hu.symm) ((Lp.memLp v).ae_eq hv.symm) hb] with ξ h
  simpa only [restart_wave_component, fun j => Real.fourier_congr_ae (he j) ξ] using h

private theorem restart_fourier_divergence (R : Fin d → X → V)
    (hi : ∀ j, Integrable (R j)) (hd : ∀ j, Differentiable ℝ (R j))
    (hD : ∀ j, Integrable (fderiv ℝ (R j))) (ξ : X) :
    𝓕 (fun x : X => ∑ j : Fin d, fderiv ℝ (R j) x (EuclideanSpace.single j 1)) ξ =
      Complex.I • ∑ j : Fin d, ((2 * Real.pi * ξ j : ℝ) : ℂ) • (𝓕 (R j)) ξ := by
  let e (j : Fin d) : X := EuclideanSpace.single j 1
  let D (j : Fin d) (x : X) := fderiv ℝ (R j) x (e j)
  have he (j : Fin d) : 𝓕 (D j) ξ = Complex.I • ((2 * Real.pi * ξ j : ℝ) : ℂ) • (𝓕 (R j)) ξ := by
    change 𝓕 (fun x => fderiv ℝ (R j) x (e j)) ξ = _
    rw [← Real.fourier_continuousLinearMap_apply (hD j), Real.fourier_fderiv (hi j) (hd j) (hD j),
      VectorFourier.fourierSMulRight_apply]
    change -(2 * (Real.pi : ℂ) * Complex.I) • (-inner ℝ ξ (EuclideanSpace.single j 1)) • (𝓕 (R j)) ξ = _
    rw [EuclideanSpace.inner_single_right]
    simp only [one_mul, neg_smul, smul_neg, neg_neg, smul_smul]
    rw [← restart_complex_real_smul]
    simp only [smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    simp only [starRingEnd_apply, star_trivial]
    ring
  change 𝓕 (fun x => ∑ j, D j x) ξ = _
  calc
    _ = ∑ j, 𝓕 (D j) ξ := by
      simp only [Real.fourier_eq, Finset.smul_sum]
      apply integral_finsetSum
      intro j _
      exact (Real.fourierIntegral_convergent_iff ξ).2 ((hD j).apply_continuousLinearMap (e j))
    _ = _ := by simp only [he, Finset.smul_sum]

private theorem restart_flux_regularity (u v : X → V) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    (hDu : MemLp (fderiv ℝ u) 2 volume) (hDv : MemLp (fderiv ℝ v) 2 volume)
    (j : Fin d) : Differentiable ℝ (fun x : X => (u x j) • v x) ∧
      Integrable (fderiv ℝ (fun x : X => (u x j) • v x)) := by
  let e : V →L[ℝ] ℂ := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ
  let c := e ∘ u
  have hc : ContDiff ℝ 1 c := e.contDiff.comp hu
  have hR : ContDiff ℝ 1 (fun x => c x • v x) := hc.smul hv
  have hei (x : X) : ‖fderiv ℝ c x‖ ≤ ‖e‖ * ‖fderiv ℝ u x‖ := by
    dsimp only [c]
    rw [fderiv_comp _ e.differentiableAt ((hu.differentiable (by decide)) x), e.fderiv]
    exact e.opNorm_comp_le _
  refine ⟨hR.differentiable (by decide), ?_⟩
  have h₁ := (hu₂.continuousLinearMap_comp e).norm.integrable_mul hDv.norm
  have h₂ := (hDu.norm.integrable_mul hv₂.norm).const_mul ‖e‖
  apply (h₁.add h₂).mono' (hR.continuous_fderiv (by decide)).aestronglyMeasurable
  filter_upwards with x
  change ‖fderiv ℝ (c • v) x‖ ≤ ‖c x‖ * ‖fderiv ℝ v x‖ + ‖e‖ * (‖fderiv ℝ u x‖ * ‖v x‖)
  rw [fderiv_smul (hc.differentiable (by decide) x) (hv.differentiable (by decide) x)]
  apply (norm_add_le _ _).trans
  refine add_le_add (le_of_eq (norm_smul (c x) (fderiv ℝ v x))) ?_
  rw [← mul_assoc]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖(fderiv ℝ c x z) • v x‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ((‖e‖ * ‖fderiv ℝ u x‖) * ‖z‖) * ‖v x‖ := by
      exact mul_le_mul_of_nonneg_right (((fderiv ℝ c x).le_opNorm z).trans (by gcongr; exact hei x)) (norm_nonneg _)
    _ = _ := by ring

/-- The conservative nonlinearity of two finite-energy physical fields with
square-integrable first derivatives is integrable. -/
theorem fourierman_euclidean_flux_divergence_integrable (u v : X → V)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    (hDu : MemLp (fderiv ℝ u) 2 volume) (hDv : MemLp (fderiv ℝ v) 2 volume) :
    Integrable (fun x => ∑ j : Fin d, fderiv ℝ (fun y => (u y j) • v y) x (EuclideanSpace.single j 1)) := by
  apply integrable_finsetSum
  intro j _
  exact (restart_flux_regularity u v hu hv hu₂ hv₂ hDu hDv j).2.apply_continuousLinearMap _

/-- For C¹ finite-energy velocities with square-integrable gradients and
integrable Fourier amplitudes, the restart operator is the heat-filtered
Leray projection of the physical divergence of their tensor product. -/
theorem fourierman_euclidean_physical_divergence (u v : X → V)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hf : Integrable (𝓕 (hu.toLp u) : Lp V 2 volume))
    (hg : Integrable (𝓕 (hv.toLp v) : Lp V 2 volume))
    (hcu : ContDiff ℝ 1 u) (hcv : ContDiff ℝ 1 v)
    (hDu : MemLp (fderiv ℝ u) 2 volume) (hDv : MemLp (fderiv ℝ v) 2 volume)
    {b : ℝ} (hb : 0 < b) :
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∀ᵐ ξ ∂volume,
      fouriermanHeatL1Bilinear volume wave (by unfold wave fouriermanWave; fun_prop) b hb
        (hf.toL1 _) (hg.toL1 _) ξ =
        Real.exp (-b * ‖wave ξ‖ ^ 2) • (ℂ ∙ wave ξ)ᗮ.starProjection
          ((𝓕 (fun x : X => ∑ j : Fin d, fderiv ℝ (fun y : X => (u y j) • v y) x
            (EuclideanSpace.single j 1)) : X → V) ξ) := by
  let R (j : Fin d) (x : X) := (u x j) • v x
  have hi (j : Fin d) : Integrable (R j) := by
    apply memLp_one_iff_integrable.mp
    exact hv.smul (hu.continuousLinearMap_comp (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j))
  have hr (j : Fin d) : (fun x : X => ((hu.toLp u) x j) • (hv.toLp v) x) =ᵐ[volume] R j := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  filter_upwards [fourierman_euclidean_physical_flux (hu.toLp u) (hv.toLp v) hf hg hb] with ξ h
  have hreg := restart_flux_regularity u v hcu hcv hu hv hDu hDv
  rw [restart_fourier_divergence R hi (fun j => (hreg j).1) (fun j => (hreg j).2) ξ]
  simpa only [fun j => Real.fourier_congr_ae (hr j) ξ] using h

end Mejor.Fourierman
#print axioms Mejor.Fourierman.fourierman_euclidean_heat_flux

#print axioms Mejor.Fourierman.fourierman_euclidean_physical_flux
#print axioms Mejor.Fourierman.fourierman_euclidean_physical_divergence
