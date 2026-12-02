import MeasuremanEuclidean

open Filter FourierTransform MeasureTheory
open scoped SchwartzMap Topology ENNReal

namespace Measureman

/-- The singular inverse-frequency mass is continuous in the Schwartz
topology in every dimension at least two. -/
theorem continuous_inverse_frequency_mass {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hd : 1 < Module.finrank ℝ V) :
    Continuous (fun g : 𝓢(V,E) => (∫⁻ x, ‖(𝓕 g) x‖ₑ / ‖x‖ₑ).toReal) := by
  let ρ (x : V) := ‖x‖ₑ⁻¹
  let μ := (volume : Measure V).withDensity ρ
  have hm : Measurable ρ := by dsimp [ρ]; fun_prop
  have hfin : ∀ᵐ x ∂(volume : Measure V), ρ x < ⊤ := by
    filter_upwards [(volume : Measure V).ae_ne 0] with x hx
    simpa [ρ, ENNReal.inv_lt_top] using hx
  let _ : μ.HasTemperateGrowth := by
    let m := Module.finrank ℝ V + 1
    let b (x : V) := (1+‖x‖)^(-(m:ℝ))
    have hb : Integrable b volume := integrable_one_add_norm (by dsimp [m]; exact_mod_cast Nat.lt_succ_self _)
    have hpos (x : V) : 0 ≤ b x := by dsimp [b]; positivity
    have hle (x : V) : ‖b x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hpos x)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (neg_nonpos.mpr (Nat.cast_nonneg m))
    refine ⟨m, (integrable_withDensity_iff_integrable_smul' hm hfin).mpr ?_⟩
    apply (integrable_norm_div_frequency hd hb (fun x _ => hle x)).congr
    filter_upwards with x
    simp only [ρ, ENNReal.toReal_inv, toReal_enorm, smul_eq_mul, div_eq_mul_inv, Real.norm_of_nonneg (hpos x)]
    exact mul_comm _ _
  let L := (SchwartzMap.toLpCLM ℝ E 1 μ).comp (SchwartzMap.fourierTransformCLM ℝ (V := V) (E := E))
  apply L.continuous.norm.congr
  intro g
  change ‖(𝓕 g : 𝓢(V,E)).toLp 1 μ‖ = _
  rw [SchwartzMap.norm_toLp, eLpNorm_one_eq_lintegral_enorm, lintegral_withDensity_eq_lintegral_mul _ hm
    ((𝓕 g : 𝓢(V,E)).continuous.enorm.measurable)]
  congr 1
  apply lintegral_congr
  intro x
  exact mul_comm _ _


/-- Continuity of the Fourier norm with squared weight |ξ|^k. Taking
k = d - 2 gives the critical homogeneous Sobolev norm in dimension d ≥ 2. -/
theorem continuous_homogeneous_fourier_norm {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (k : ℕ) :
    Continuous (fun g : 𝓢(V,E) => Real.sqrt (∫ x, ‖x‖^k * ‖(𝓕 g) x‖^2)) := by
  let ρ (x : V) := ‖x‖ₑ^k
  let μ := (volume : Measure V).withDensity ρ
  have hm : Measurable ρ := by dsimp [ρ]; fun_prop
  have hfin : ∀ᵐ x ∂(volume : Measure V), ρ x < ⊤ := Eventually.of_forall fun x => by dsimp [ρ]; finiteness
  let _ : μ.HasTemperateGrowth := by
    let m := Module.finrank ℝ V + 1
    have hi := integrable_one_add_norm (E := V) (μ := (volume : Measure V)) (r := (m : ℝ))
      (by dsimp [m]; exact_mod_cast Nat.lt_succ_self _)
    refine ⟨m+k, (integrable_withDensity_iff_integrable_smul' hm hfin).mpr ?_⟩
    apply hi.mono' (by dsimp [ρ]; fun_prop)
    filter_upwards with x
    simp only [ρ, ENNReal.toReal_pow, toReal_enorm, smul_eq_mul, Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖),
      Real.rpow_natCast, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k * (((1+‖x‖)^(m+k) : ℝ))⁻¹)]
    rw [pow_add, mul_inv_rev, ← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    apply (mul_inv_le_iff₀ (by positivity)).mpr
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1+‖x‖) k
  let L := (SchwartzMap.toLpCLM ℝ E 2 μ).comp (SchwartzMap.fourierTransformCLM ℝ (V := V) (E := E))
  apply L.continuous.norm.congr
  intro g
  change ‖(𝓕 g : 𝓢(V,E)).toLp 2 μ‖ = _
  rw [SchwartzMap.norm_toLp' (by norm_num) (by simp), Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  simp only [ρ, ENNReal.toReal_pow, toReal_enorm, smul_eq_mul]


/-- Divergence on the real Euclidean Schwartz space as a continuous
linear map. Its kernel carries the solenoidal Schwartz topology. -/
noncomputable def schwartzVelocityDivergence (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  let V := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  ∑ i : Fin d, (SchwartzMap.postcompCLM (PiLp.proj 2 (fun _ : Fin d => ℝ) i : V →L[ℝ] ℝ)).comp
    ((SchwartzMap.evalCLM ℝ V V (e i)).comp (SchwartzMap.fderivCLM ℝ V V))

theorem schwartzVelocityDivergence_apply {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : schwartzVelocityDivergence d g x =
      ∑ i, (fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i)) i := by
  simp only [schwartzVelocityDivergence, sum_apply,
    ContinuousLinearMap.comp_apply]
  rfl

noncomputable abbrev solenoidalSchwartz (d : ℕ) := (schwartzVelocityDivergence d).ker

theorem isClosed_solenoidalSchwartz (d : ℕ) :
    IsClosed ((solenoidalSchwartz d).carrier) := (schwartzVelocityDivergence d).isClosed_ker

/-- An open subset of the solenoidal Schwartz space, defined by the
small inverse mass and both strict size conditions on one datum. -/
def euclideanSmallMassLargeData (d : ℕ) (ν R : ℝ) : Set (solenoidalSchwartz d) :=
  {g | let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g.val
       ‖2 * (Real.pi : ℂ) * Complex.I‖ * (∫⁻ x, ‖(𝓕 gC) x‖ₑ / ‖x‖ₑ).toReal < ν*(2*Real.pi)^2 ∧
       R < ‖g.val.toLp 2 volume‖^2 ∧
       R < Real.sqrt (∫ x, ‖x‖^(d-2) * ‖(𝓕 gC) x‖^2)}

theorem isOpen_euclideanSmallMassLargeData {d : ℕ} (hd : 1 < d) (ν R : ℝ) :
    IsOpen (euclideanSmallMassLargeData d ν R) := by
  let V := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let I := SchwartzMap.postcompCLM (E := V) (complexifyVelocity d)
  have hdim : 1 < Module.finrank ℝ V := by simpa [V] using hd
  have hc : Continuous (fun g : solenoidalSchwartz d => I g.val) := I.continuous.comp continuous_subtype_val
  exact (isOpen_lt (continuous_const.mul ((continuous_inverse_frequency_mass hdim).comp hc)) continuous_const).inter
    ((isOpen_lt continuous_const ((((SchwartzMap.toLpCLM ℝ V 2 volume).continuous.comp continuous_subtype_val).norm).pow 2)).inter
      (isOpen_lt continuous_const ((continuous_homogeneous_fourier_norm (d-2)).comp hc)))


open scoped Laplacian in
/-- A smooth velocity-pressure pair solving the ordinary unforced equations. -/
def EuclideanSmoothSolution {d : ℕ} (ν : ℝ) (g : solenoidalSchwartz d)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  let V := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  v 0 = (g.val : V → V) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => v z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × V => P z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t ≥ 0, ∀ p, ∑ i, (fderiv ℝ (v t) p (e i)) i = 0) ∧
    ∀ t > 0, ∀ p i, (deriv (fun s => v s p) t + fderiv ℝ (v t) p (v t p)) i =
      (ν • (Δ (v t)) p) i - fderiv ℝ (P t) p (e i)

/-- Global ordinary unforced regularity for a real Euclidean datum. -/
def EuclideanGlobalRegular {d : ℕ} (ν : ℝ) (g : solenoidalSchwartz d) : Prop :=
  ∃ v P, EuclideanSmoothSolution ν g v P

/-- The regularity, energy and critical Fourier norm conditions are all
tested on the same real solenoidal Schwartz datum. -/
def euclideanRegularLargeData (d : ℕ) (ν R : ℝ) : Set (solenoidalSchwartz d) :=
  {g | let gC := SchwartzMap.postcompCLM (complexifyVelocity d) g.val
       EuclideanGlobalRegular ν g ∧ R < ‖g.val.toLp 2 volume‖^2 ∧
       R < Real.sqrt (∫ x, ‖x‖^(d-2) * ‖(𝓕 gC) x‖^2)}

theorem smallMassLargeData_subset_interior_regularLargeData {d : ℕ} (hd : 1 < d)
    {ν : ℝ} (hν : 0 < ν) (R : ℝ) :
    euclideanSmallMassLargeData d ν R ⊆ interior (euclideanRegularLargeData d ν R) := by
  apply interior_maximal _ (isOpen_euclideanSmallMassLargeData hd ν R)
  intro g hg
  have hdiv (x : EuclideanSpace ℝ (Fin d)) :
      ∑ i, (fderiv ℝ g.val x (EuclideanSpace.basisFun (Fin d) ℝ i)) i = 0 := by
    rw [← schwartzVelocityDivergence_apply]
    have h : schwartzVelocityDivergence d g.val = 0 := g.property
    rw [h]
    rfl
  exact ⟨exists_global_smooth_euclidean_solution hd hν g.val hdiv hg.1, hg.2⟩


end Measureman

#print axioms Measureman.continuous_inverse_frequency_mass
#print axioms Measureman.continuous_homogeneous_fourier_norm
#print axioms Measureman.smallMassLargeData_subset_interior_regularLargeData
