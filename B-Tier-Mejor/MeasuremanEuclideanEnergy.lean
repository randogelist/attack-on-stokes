import MeasuremanEuclidean
open Filter FourierTransform MeasureTheory
open scoped NNReal ENNReal SchwartzMap Topology

namespace Measureman

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On integrable square-integrable spectra, the physical inverse Fourier
integral represents the inverse unitary transform in L². -/
theorem inverse_fourier_integral_ae {f : V → E} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    𝓕⁻ f =ᵐ[volume] ((𝓕⁻ (h₂.toLp f) : Lp E 2 volume) : V → E) := by
  let F := h₂.toLp f
  have hc : Continuous (𝓕⁻ f) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr h₁)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgC
  have hgc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgC.comp_left rfl
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hgc.toSchwartzMap hgd
  have he := congrArg (fun D : TemperedDistribution V E => D G) (Lp.fourierInv_toTemperedDistribution_eq F)
  change Lp.toTemperedDistribution F (𝓕⁻ G) = Lp.toTemperedDistribution (𝓕⁻ F) G at he
  simp only [Lp.toTemperedDistribution_apply] at he
  have swap : (∫ x, (𝓕⁻ G) x • f x) = ∫ x, G x • (𝓕⁻ f) x := by
    have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure V)) (ν := (volume : Measure V)) (L := -innerₗ V)
      Real.continuous_fourierChar (show Continuous (fun p : V × V => (-innerₗ V) p.1 p.2) from continuous_inner.neg)
      G.integrable h₁
    have flip : (-innerₗ V).flip = -innerₗ V := by ext v w; exact congrArg Neg.neg (real_inner_comm _ _)
    rw [flip] at H
    rw [SchwartzMap.fourierInv_coe]
    exact H
  have rep : (∫ x, (𝓕⁻ G) x • F x) = ∫ x, (𝓕⁻ G) x • f x :=
    integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (fun y : E => (𝓕⁻ G) x • y) hx)
  rw [← rep] at swap
  simpa [G, F] using swap.symm.trans he

/-- Plancherel for the physical inverse integral used by the smooth solution
construction, including square integrability of its actual representative. -/
theorem inverse_fourier_integral_energy {f : V → E} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 volume ∧
    (∫⁻ x, ENNReal.ofReal (‖𝓕⁻ f x‖ ^ 2)) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  let F := h₂.toLp f
  let U := (Lp.fourierTransformₗᵢ V E).symm F
  have rep : (U : V → E) =ᵐ[volume] 𝓕⁻ f := (inverse_fourier_integral_ae h₁ h₂).symm
  have energy (Y : Lp E 2 (volume : Measure V)) (g : V → E) (h : (Y : V → E) =ᵐ[volume] g) :
      (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2)) = ENNReal.ofReal (‖Y‖ ^ 2) := by
    have H := weighted_energy_eq_state_norm Y (w := fun _ => 1) (by intro x; norm_num)
      (f := g) (by simpa only [inv_one,one_smul] using h)
    simpa only [ENNReal.ofReal_one,one_mul,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using H
  refine ⟨(Lp.memLp U).ae_eq rep, ?_⟩
  rw [energy U _ rep, energy F _ h₂.coeFn_toLp, (Lp.fourierTransformₗᵢ V E).symm.norm_map]

/-- A weighted Fourier state bounds the energy of its physical velocity
with constant one, independent of the weight and time. -/
theorem inverse_fourier_integral_energy_le_weighted {f : V → E} (h₁ : Integrable f volume)
    (Y : Lp E 2 (volume : Measure V)) {w : V → ℝ} (hw : ∀ x, 1 ≤ w x)
    (hrep : (fun x => (w x)⁻¹ • Y x) =ᵐ[volume] f) :
    MemLp (𝓕⁻ f) 2 volume ∧
      (∫⁻ x, ENNReal.ofReal (‖𝓕⁻ f x‖ ^ 2)) ≤ ENNReal.ofReal (‖Y‖ ^ 2) := by
  have hpos (x : V) := lt_of_lt_of_le zero_lt_one (hw x)
  have hbound : ∀ᵐ x ∂volume, ‖f x‖ ≤ ‖Y x‖ := by
    filter_upwards [hrep] with x hx
    rw [← hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw x))
  have h₂ := (Lp.memLp Y).of_le h₁.aestronglyMeasurable hbound
  obtain ⟨hm,he⟩ := inverse_fourier_integral_energy h₁ h₂
  refine ⟨hm, he.trans_le ?_⟩
  rw [← weighted_energy_eq_state_norm Y hpos hrep]
  apply lintegral_mono
  intro x
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact pow_le_pow_left' (le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (hw x))) _

/-- The uniform Fourier bound gives square-integrable physical slices and a
single energy bound on the whole time half-line. -/
theorem HasControlledFourierSpectrum.physical_energy {v : ℝ → V → E}
    (h : HasControlledFourierSpectrum v) :
    ∃ B : ℝ≥0, ∀ t ≥ 0, MemLp (v t) 2 volume ∧
      (∫⁻ x, ENNReal.ofReal (‖v t x‖ ^ 2)) ≤ (B : ℝ≥0∞) := by
  obtain ⟨f,hv,_,k,Z,B,hZ⟩ := h
  refine ⟨B.toNNReal,fun t ht => ?_⟩
  obtain ⟨h₁,he⟩ := hv t ht
  obtain ⟨hb,hr⟩ := hZ t ht
  rw [he]
  obtain ⟨hm,hE⟩ := inverse_fourier_integral_energy_le_weighted h₁ (Z t)
    (w := fun x => (1 + ‖x‖)^k) (fun x => one_le_pow₀ (by linarith [norm_nonneg x])) hr.symm
  exact ⟨hm,hE.trans (ENNReal.ofReal_le_ofReal hb)⟩

/-- On a compact time window every spectral moment in the cycles-per-unit
Fourier convention has a finite bound. -/
theorem spectral_moment_window_of_weighted_lift {f : ℝ → V → E} (m : ℕ)
    (Z : ℝ → Lp E 2 (volume : Measure V)) (hz : Continuous Z)
    (hrep : ∀ t ≥ 0, f t =ᵐ[volume] fun x => (((1+‖x‖)^m : ℝ))⁻¹ • Z t x)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ B : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ m) * ENNReal.ofReal (‖f t x‖ ^ 2)) ≤ (B : ℝ≥0∞) := by
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) (hz.norm.pow 2).continuousOn
  refine ⟨(‖Z s‖ ^ 2).toNNReal,fun t ht => ?_⟩
  apply le_trans _ (ENNReal.ofReal_le_ofReal (show ‖Z t‖^2 ≤ ‖Z s‖^2 from hs ht))
  rw [← weighted_energy_eq_state_norm (Z t) (w := fun x => (1+‖x‖)^m)
    (fun x => by positivity) (hrep t ht.1).symm]
  apply lintegral_mono
  intro x
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_pow]
  apply mul_le_mul _ le_rfl zero_le zero_le
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 + ‖x‖)^m)]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hw : 1 ≤ (1 + ‖x‖)^m := one_le_pow₀ (by linarith [norm_nonneg x])
  have hle : ‖x‖^m ≤ (1+‖x‖)^m := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  nlinarith

end Measureman

#print axioms Measureman.inverse_fourier_integral_ae

#print axioms Measureman.inverse_fourier_integral_energy_le_weighted

#print axioms Measureman.HasControlledFourierSpectrum.physical_energy
#print axioms Measureman.spectral_moment_window_of_weighted_lift
