import MeasuremanEuclideanEnergy
import MeasuremanEuclideanEvent
import ModifiedNSE.Euclidean

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal NNReal Laplacian Topology

namespace Measureman

open ModifiedNSE.Euclidean

/-- The native finite-slice condition and the uniform physical energy bound
hold for the real velocity whose complexification has controlled spectrum. -/
theorem native_energy_of_controlled_spectrum {d : ℕ} {v : Velocity d}
    (h : HasControlledFourierSpectrum (fun t x => complexifyVelocity d (v t x))) :
    (∀ t ≥ 0, FiniteSlice (v t)) ∧ ∃ B : ℝ≥0, ∀ t ≥ 0,
      (∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2)) ≤ (B : ℝ≥0∞) := by
  obtain ⟨B,hB⟩ := h.physical_energy
  refine ⟨fun t ht i => ?_,B,fun t ht => ?_⟩
  · let P : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) i
    exact P.comp_memLp' (hB t ht).1
  · simpa only [show ∀ x : Space d, ‖complexifyVelocity d x‖ = ‖x‖ from complexFrequency_coordinates.2.1]
      using (hB t ht).2

private theorem component_inverse_fourier {d : ℕ} {f : Space d → EuclideanSpace ℂ (Fin d)}
    (hf : Integrable f volume) (i : Fin d) (x : Space d) :
    (𝓕⁻ f x) i = 𝓕⁻ (fun y => f y i) x := by
  let P : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) i
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, Real.fourier_eq]
  change P (∫ y, _ • f y) = _
  rw [← P.integral_comp_comm ((Real.fourierIntegral_convergent_iff (-x)).mpr hf)]
  rfl

/-- The L² Fourier transform used by the native definition recovers each
coordinate of the constructed spectrum in cycles per unit length. -/
theorem native_fourier_components {d : ℕ} {v : Field d} {f : Space d → EuclideanSpace ℂ (Fin d)}
    (hf : Integrable f volume) (h₂ : MemLp f 2 volume)
    (hv : (fun x => complexifyVelocity d (v x)) = 𝓕⁻ f)
    (h : FiniteSlice v) (i : Fin d) :
    ((Lp.fourierTransformₗᵢ (Space d) ℂ ((h i).toLp (vectorComponent v i))) : Space d → ℂ)
      =ᵐ[volume] fun x => f x i := by
  let P : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) i
  have hi : Integrable (fun x => f x i) volume := (P.restrictScalars ℝ).integrable_comp hf
  have hm : MemLp (fun x => f x i) 2 volume := P.comp_memLp' h₂
  let F := hm.toLp (fun x => f x i)
  have he (x : Space d) : vectorComponent v i x = 𝓕⁻ (fun x => f x i) x :=
    (congrArg (fun z : EuclideanSpace ℂ (Fin d) => z i) (congrFun hv x)).trans (component_inverse_fourier hf i x)
  have hL : (h i).toLp (vectorComponent v i) = 𝓕⁻ F := by
    apply Lp.ext
    exact (h i).coeFn_toLp.trans ((Filter.EventuallyEq.of_eq (funext he)).trans (inverse_fourier_integral_ae hi hm))
  rw [hL]
  change ((𝓕 (𝓕⁻ F) : Lp ℂ 2 volume) : Space d → ℂ) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  exact hm.coeFn_toLp


/-- With angular frequencies the native moment differs from the moment in
cycles per unit length by exactly the corresponding power of 2π. -/
theorem native_fieldMoment_eq_of_component_spectra {d : ℕ} {v : Field d} {f : Space d → EuclideanSpace ℂ (Fin d)}
    (h : FiniteSlice v)
    (hF : ∀ᵐ x ∂volume, ∀ i, (Lp.fourierTransformₗᵢ (Space d) ℂ ((h i).toLp (vectorComponent v i))) x = f x i) (m : ℕ) :
    fieldMoment m v = ENNReal.ofReal ((2 * Real.pi)^m) *
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ m) * ENNReal.ofReal (‖f x‖ ^ 2) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let G (ξ : Space d) := ENNReal.ofReal (‖ξ‖^m) *
    ∑ i, ENNReal.ofReal (‖angularFourier v h ξ i‖ ^ 2)
  have hemb : MeasurableEmbedding (fun x : Space d => c • x) :=
    measurableEmbedding_const_smul (Units.mk0 c hc.ne')
  have hcmap := hemb.lintegral_map (μ := (volume : Measure (Space d))) G
  rw [Measure.map_addHaar_smul volume hc.ne', lintegral_smul_measure] at hcmap
  calc
    fieldMoment m v = ENNReal.ofReal (inverseVolumeFactor d) * ∫⁻ x, G x := by
      simp only [fieldMoment, dif_pos h, spectralMoment, G]
    _ = ∫⁻ x, G (c • x) := by
      simpa only [smul_eq_mul, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc d)),
        inverseVolumeFactor, c] using hcmap
    _ = ∫⁻ x, ENNReal.ofReal (c^m) * (ENNReal.ofReal (‖x‖^m) * ENNReal.ofReal (‖f x‖^2)) := by
      apply lintegral_congr_ae
      filter_upwards [hF] with x hx
      have ha (i : Fin d) : angularFourier v h (c • x) i = f x i := by
        change (Lp.fourierTransformₗᵢ (Space d) ℂ ((h i).toLp (vectorComponent v i))) (c⁻¹ • c • x) = _
        rw [inv_smul_smul₀ hc.ne']
        exact hx i
      simp only [G, ha, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, ENNReal.ofReal_mul (pow_nonneg hc.le m),
        EuclideanSpace.norm_sq_eq (f x), ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), mul_assoc]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem native_fieldMoment_eq {d : ℕ} {v : Field d} {f : Space d → EuclideanSpace ℂ (Fin d)}
    (hf : Integrable f volume) (h₂ : MemLp f 2 volume)
    (hv : (fun x => complexifyVelocity d (v x)) = 𝓕⁻ f) (h : FiniteSlice v) (m : ℕ) :
    fieldMoment m v = ENNReal.ofReal ((2 * Real.pi)^m) *
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ m) * ENNReal.ofReal (‖f x‖ ^ 2) := by
  exact native_fieldMoment_eq_of_component_spectra h (ae_all_iff.mpr (native_fourier_components hf h₂ hv h)) m

/-- All native angular spectral moments are bounded on every compact time
window for the same real velocity. -/
theorem native_sobolev_windows_of_controlled_spectrum {d : ℕ} {v : Velocity d}
    (h : HasControlledFourierSpectrum (fun t x => complexifyVelocity d (v t x))) (m : ℕ) :
    ModifiedNSE.Physical.CompactWindowBounds (fun t => fieldMoment m (v t)) ⊤ := by
  have hfinite := (native_energy_of_controlled_spectrum h).1
  obtain ⟨f,hv,hlifts,_⟩ := h
  obtain ⟨Z,hZ,hrep⟩ := hlifts m
  obtain ⟨Y,_,hY⟩ := hlifts 0
  intro T hT _
  obtain ⟨B,hB⟩ := spectral_moment_window_of_weighted_lift m Z hZ hrep T hT
  refine ⟨ENNReal.ofReal ((2 * Real.pi)^m) * B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top,?_⟩
  intro t ht
  have hr : f t =ᵐ[volume] (Y t : Space d → EuclideanSpace ℂ (Fin d)) := by
    simpa only [pow_zero,inv_one,one_smul] using hY t ht.1
  have h₂ := (Lp.memLp (Y t)).ae_eq hr.symm
  change fieldMoment m (v t) ≤ _
  rw [native_fieldMoment_eq (hv t ht.1).1 h₂ (hv t ht.1).2 (hfinite t ht.1)]
  exact mul_le_mul le_rfl (hB t ht) zero_le zero_le


theorem native_laplacian_eq {d : ℕ} (v : Field d) (hv : ContDiff ℝ 2 v) (x : Space d) :
    ModifiedNSE.Euclidean.laplacian v x = (Δ v) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 v) x :=
    (hv.differentiable_iteratedFDeriv (m := 1) (by norm_num)) x
  rw [hd.iteratedFDeriv_succ_apply_left' (m := ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i])]
  simp only [iteratedFDeriv_one_apply, EuclideanSpace.basisFun_apply]
  rfl

/-- Assemble the native evolution from the smooth physical equations
and the three energy conditions on the same velocity. -/
theorem native_evolution_of_smooth {d : ℕ} (ν : ℝ) (a : Datum d)
    (v : Velocity d) (p : Pressure d) (hinit : v 0 = a.value)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Space d => v z.1 z.2) (Ici 0 ×ˢ univ))
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Space d => p z.1 z.2) (Ici 0 ×ˢ univ))
    (hsol : ∀ t ≥ 0, ∀ x, ∑ i, (fderiv ℝ (v t) x (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0)
    (hm : ∀ t > 0, ∀ x i, (deriv (fun s => v s x) t + fderiv ℝ (v t) x (v t x)) i =
      (ν • (Δ (v t)) x) i - fderiv ℝ (p t) x (EuclideanSpace.basisFun (Fin d) ℝ i))
    (hfinite : ∀ t ≥ 0, FiniteSlice (v t))
    (hS : ∀ m : ℕ, ModifiedNSE.Physical.CompactWindowBounds (fun t => fieldMoment m (v t)) ⊤)
    (hE : ∃ B : ℝ≥0, ∀ t ≥ 0, (∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2)) ≤ (B : ℝ≥0∞)) :
    Evolution ν a v p ⊤ := by
  obtain ⟨B,hB⟩ := hE
  have hpde := smooth_momentum_on_closed_halfline ν v p hu hp hm
  have hset : {z : ℝ × Space d | Active ⊤ z.1} = Ici 0 ×ˢ univ := by ext z; simp [Active]
  have hslice (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ (⊤ : ℕ∞) (v t) := by
    rw [← contDiffOn_univ]
    exact hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,trivial⟩)
  refine ⟨by simp, by rw [hset]; exact hu, by rw [hset]; exact hp, hinit, ?_, ?_,
    fun t ht => hfinite t ht.1, hS,
    B,fun t ht => hB t ht.1⟩
  · intro t ht x
    simpa only [divergence,spatialDerivative,basis,EuclideanSpace.basisFun_apply] using hsol t ht.1 x
  · intro t ht x
    rw [native_laplacian_eq _ ((hslice t ht.1).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) x]
    ext i
    have H := hpde t ht.1 x i
    change (derivWithin (fun s => v s x) (Ici 0) t + fderiv ℝ (v t) x (v t x)) i +
      fderiv ℝ (p t) x (basis i) = (ν • (Δ (v t)) x) i
    simpa only [basis,EuclideanSpace.basisFun_apply] using (eq_sub_iff_add_eq.mp H)


/-- Every small-inverse-mass solenoidal Schwartz datum has a global native
ordinary unforced evolution, with its finite-energy and Sobolev contracts. -/
theorem native_regular_of_small_inverse_mass {d : ℕ} (hd : 1 < d) {ν : ℝ} (hν : 0 < ν)
    (a : Datum d)
    (hsmall : ‖2 * (Real.pi : ℂ) * Complex.I‖ *
      (∫⁻ x, ‖(𝓕 (SchwartzMap.postcompCLM (complexifyVelocity d) a.value)) x‖ₑ / ‖x‖ₑ).toReal
        < ν * (2 * Real.pi)^2) : Regular ν a := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hdiv (x : Space d) : ∑ i, (fderiv ℝ a.value x (e i)) i = 0 := by
    simpa only [e,EuclideanSpace.basisFun_apply,divergence,spatialDerivative,basis] using a.divergence_free x
  obtain ⟨v,p,hinit,hcontrol,hu,hp,hsol,hm⟩ :=
    exists_global_controlled_smooth_euclidean_solution hd hν a.value hdiv hsmall
  obtain ⟨hF,hE⟩ := native_energy_of_controlled_spectrum hcontrol
  exact ⟨v,p,native_evolution_of_smooth ν a v p hinit hu hp hsol hm hF
    (native_sobolev_windows_of_controlled_spectrum hcontrol) hE⟩

/-- The native datum attached to a member of the solenoidal Schwartz space. -/
def nativeDatum {d : ℕ} (g : solenoidalSchwartz d) : Datum d where
  value := g.val
  divergence_free x := by
    have hg : schwartzVelocityDivergence d g.val = 0 := g.property
    have he := congrArg (fun F : SchwartzMap (Space d) ℝ => F x) hg
    change schwartzVelocityDivergence d g.val x = 0 at he
    rw [schwartzVelocityDivergence_apply] at he
    simpa only [divergence,spatialDerivative,basis,EuclideanSpace.basisFun_apply] using he

/-- All three conditions of the Euclidean endpoint on one Schwartz draw. -/
def nativeRegularLargeData (d : ℕ) (ν R : ℝ) : Set (solenoidalSchwartz d) :=
  {g | let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g.val
       Regular ν (nativeDatum g) ∧ R < ‖g.val.toLp 2 volume‖^2 ∧
       R < Real.sqrt (∫ x, ‖x‖^(d-2) * ‖(𝓕 gC) x‖^2)}

theorem smallMassLargeData_subset_native_interior {d : ℕ} (hd : 1 < d) {ν : ℝ}
    (hν : 0 < ν) (R : ℝ) :
    euclideanSmallMassLargeData d ν R ⊆ interior (nativeRegularLargeData d ν R) := by
  apply interior_maximal _ (isOpen_euclideanSmallMassLargeData hd ν R)
  exact fun g hg => ⟨native_regular_of_small_inverse_mass hd hν (nativeDatum g) hg.1,hg.2⟩

/-- Finite variance changes concentrate the open interior of the native
regularity event. The full-event value here is the outer measure. -/
theorem native_euclidean_gaussian_family {d : ℕ} (hd : 1 < d) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∃ (s : ℝ → Finset ℕ) (r : ℝ → ℕ → ℝ),
        (∀ R j, 0 < r R j) ∧ (∀ R j, j ∉ s R → r R j = 1) ∧
        let μ (R : ℝ) := standardCoordinateLaw.map (fun ω => S (fun j => r R j * ω j))
        (∀ R, CenteredFullSupportGaussian (μ R) ∧ μ R ≪ standardCoordinateLaw.map S ∧
          standardCoordinateLaw.map S ≪ μ R) ∧
        Tendsto (fun R => μ R (interior (nativeRegularLargeData d ν R))) atTop (𝓝 1) ∧
        Tendsto (fun R => μ R (nativeRegularLargeData d ν R)) atTop (𝓝 1) :=
  exists_euclidean_gaussian_family_for hd (nativeRegularLargeData d)
    (fun _ hν R => smallMassLargeData_subset_native_interior hd hν R)

end Measureman
#print axioms Measureman.native_energy_of_controlled_spectrum
#print axioms Measureman.native_fourier_components

#print axioms Measureman.native_fieldMoment_eq
#print axioms Measureman.native_sobolev_windows_of_controlled_spectrum

#print axioms Measureman.native_regular_of_small_inverse_mass

#print axioms Measureman.native_euclidean_gaussian_family
