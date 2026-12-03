import Spine.Bridges.HomogeneousTensor
namespace AttackOnStokes.Bridges.HomogeneousDiagonal
open MeasureTheory Set FourierTrace FourierProduct SobolevProduct FluxEnergy
open scoped ENNReal InnerProductSpace
noncomputable section

private theorem cs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x*g x ∂μ)^2 ≤ (∫⁻ x, (f x)^2 ∂μ)*(∫⁻ x, (g x)^2 ∂μ) := by
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable) 2
  simpa only [Pi.mul_apply,ENNReal.rpow_two,one_div,mul_pow,← Nat.cast_ofNat (R:=ℝ) (n:=2),ENNReal.rpow_inv_natCast_pow (by decide : (2:ℕ)≠0),ENNReal.rpow_natCast] using h

private theorem sqW (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : factor q a^2=ENNReal.ofReal (a^q) := by
  rw [factor,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg ha _)]

private theorem next (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : factor (q+2) a=factor q a*ENNReal.ofReal a := by
  rw [factor,factor,pow_add,Real.sqrt_mul (pow_nonneg ha _),Real.sqrt_sq ha,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

private theorem middle (q : ℕ) {a : ℝ} (ha : 0 ≤ a) : (factor (q+1) a)^2=factor q a*factor (q+2) a := by
  rw [next _ ha,← mul_assoc,← sq,sqW _ ha,sqW _ ha,pow_succ,ENNReal.ofReal_mul (pow_nonneg ha _)]

variable {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {n : ℕ}

omit [NormedAddCommGroup Ω] [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem interpolation (ρ : Ω → ℝ) (hρ : Measurable ρ) (hr : ∀ x, 0 ≤ ρ x) (q : ℕ) (u : Ω → ℝ≥0∞) (hu : Measurable u) :
    (energy μ ρ (q+1) u)^2 ≤ (energy μ ρ q u)*(energy μ ρ (q+2) u) := by
  let f (x : Ω) := factor q (ρ x)*u x
  let g (x : Ω) := factor (q+2) (ρ x)*u x
  have e : energy μ ρ (q+1) u = ∫⁻ x, f x*g x ∂μ := by
    apply lintegral_congr; intro x
    change (factor (q+1) (ρ x)*u x)^2 = (factor q (ρ x)*u x)*(factor (q+2) (ρ x)*u x)
    rw [mul_pow,middle q (hr x),sq]; ac_rfl
  rw [e]; exact cs μ f g (by dsimp [f,factor]; fun_prop) (by dsimp [g,factor]; fun_prop)

omit [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem force_bound (ρ : Ω → ℝ) (hr : ∀ x, 0 ≤ ρ x) (q : ℕ) (k u v : Ω → Velocity n)
    (hk : ∀ z, ‖k z‖ ≤ ρ z) : forceEnergy μ ρ q (ProjectedTensor.integral μ k u v) ≤
      energy μ ρ q (envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖v x‖ₑ)) := by
  apply lintegral_mono; intro z; apply pow_le_pow_left'
  by_cases hz : ρ z=0
  · simp [hz]
  · have H := (ProjectedTensor.enorm_integral μ k u v z).trans (mul_le_mul_left (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hk z)) _)
    have D := mul_le_mul_right H (factor q (ρ z)*ENNReal.ofReal ((ρ z)⁻¹))
    have inv : ENNReal.ofReal ((ρ z)⁻¹)*ENNReal.ofReal (ρ z)=1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hr z)),inv_mul_cancel₀ hz,ENNReal.ofReal_one]
    apply D.trans_eq
    rw [mul_assoc,← mul_assoc (ENNReal.ofReal ((ρ z)⁻¹)),inv,one_mul]

/-- Physical homogeneous energy pairing in Fourier variables. The wave vector
includes 2π and the imaginary divergence is inside the transverse integral. -/
def pairing (ρ : Ω → ℝ) (q : ℕ) (k u : Ω → Velocity n) := ∫ z, (ρ z)^q * ⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ ∂μ

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem diagonal_abs (ρ : Ω → ℝ) (hρ : Measurable ρ) (hr : ∀ x, 0 ≤ ρ x) (q : ℕ) (hq : 0<q) (k u : Ω → Velocity n)
    (hk : Measurable k) (hm : ∀ z, ‖k z‖ ≤ ρ z) (hu : Measurable u) (C : ℝ≥0∞)
    (conv : energy μ ρ q (envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ)) ≤ C*(energy μ ρ (q+1) (fun x => ‖u x‖ₑ))^2) :
    (∫⁻ z, ‖(ρ z)^q * ⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ‖ₑ ∂μ)^2 ≤ C*energy μ ρ q (fun x => ‖u x‖ₑ)*(energy μ ρ (q+2) (fun x => ‖u x‖ₑ))^2 := by
  let b := ProjectedTensor.integral μ k u u
  let f (z : Ω) := factor q (ρ z)*ENNReal.ofReal ((ρ z)⁻¹)*‖b z‖ₑ
  let g (z : Ω) := factor (q+2) (ρ z)*‖u z‖ₑ
  have mB : Measurable b := FluxAlgebra.measurable μ hk hu hu
  have first : (∫⁻ z, ‖(ρ z)^q * ⟪b z,u z⟫_ℝ‖ₑ ∂μ) ≤ ∫⁻ z, f z*g z ∂μ := by
    apply lintegral_mono; intro z
    change ‖(ρ z)^q*⟪b z,u z⟫_ℝ‖ₑ ≤ f z*g z
    rw [enorm_mul,Real.enorm_eq_ofReal (pow_nonneg (hr z) _)]
    by_cases hz : ρ z=0
    · simp [hz,zero_pow hq.ne']
    · have h : ‖⟪b z,u z⟫_ℝ‖ₑ ≤ ‖b z‖ₑ*‖u z‖ₑ := by
        simpa only [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜:=ℝ) (b z) (u z))
      apply (mul_le_mul_right h (ENNReal.ofReal (ρ z^q))).trans_eq
      have cancel : ENNReal.ofReal ((ρ z)⁻¹)*ENNReal.ofReal (ρ z)=1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hr z)),inv_mul_cancel₀ hz,ENNReal.ofReal_one]
      dsimp only [f,g]; rw [next _ (hr z),← sqW q (hr z),sq]
      conv_lhs => rw [← mul_one (‖u z‖ₑ),← cancel]
      ac_rfl
  have H := (pow_le_pow_left' first 2).trans (cs μ f g (by dsimp [f,factor]; fun_prop) (by dsimp [g,factor]; fun_prop))
  have J := (force_bound μ ρ hr q k u u hm).trans conv
  have L := interpolation μ ρ hρ hr q _ hu.enorm
  change _ ≤ forceEnergy μ ρ q b * energy μ ρ (q+2) (fun x => ‖u x‖ₑ) at H
  apply H.trans
  calc forceEnergy μ ρ q b * energy μ ρ (q+2) (fun x => ‖u x‖ₑ) ≤ (C*(energy μ ρ q (fun x => ‖u x‖ₑ)*energy μ ρ (q+2) (fun x => ‖u x‖ₑ)))*energy μ ρ (q+2) (fun x => ‖u x‖ₑ) :=
        mul_le_mul_left (J.trans (mul_le_mul_right L C)) _
       _ = _ := by ring

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- The diagonal energy test is absolutely integrable on the actual finite-energy
domain, even when the target Sobolev order of the divergence is negative. -/
theorem signed_of_bound {B : ℝ≥0∞} (hB : B ≠ ⊤) (ρ : Ω → ℝ) (q : ℕ) (k u : Ω → Velocity n)
    (hρ : Measurable ρ) (hk : Measurable k) (hu : Measurable u)
    (h : (∫⁻ z, ‖(ρ z)^q * ⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ‖ₑ ∂μ)^2 ≤ B) :
    Integrable (fun z => (ρ z)^q * ⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ) μ ∧ ‖pairing μ ρ q k u‖ₑ^2 ≤ B := by
  refine ⟨⟨?_,?_⟩,(pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans h⟩
  · have mB := FluxAlgebra.measurable μ hk hu hu
    exact ((hρ.pow_const _).mul (continuous_inner.measurable.comp (mB.prodMk hu))).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    by_contra! htop
    rw [top_unique htop] at h; exact hB (top_unique (by simpa using h))

theorem wave_length {n : ℕ} (a : Euclidean n) : ‖FluxEnergy.wave a‖=CriticalKernel.length a := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold CriticalKernel.length; positivity)).mp
  rw [FluxEnergy.square_wave,← EuclideanSpace.real_norm_sq_eq]; unfold CriticalKernel.length; ring

theorem euclidean (d : ℕ) (u : Euclidean (d+3) → Velocity (d+3)) (hu : Measurable u) :
    let ρ := @CriticalKernel.length (d+3)
    let k := fun z : Euclidean (d+3) => FluxEnergy.wave z
    let en (q : ℕ) := energy volume ρ q (fun x => ‖u x‖ₑ)
    let budget := ENNReal.ofReal (CriticalKernel.constantSq d)*en (d+1)*(en (d+3))^2
    en (d+1)≠⊤ → en (d+3)≠⊤ → Integrable (fun z => (ρ z)^(d+1)*⟪ProjectedTensor.integral volume k u u z,u z⟫_ℝ) volume ∧
      ‖pairing volume ρ (d+1) k u‖ₑ^2 ≤ budget := by
  intro ρ k en D h0 h1
  have hm : Measurable ρ := measurable_const.mul measurable_norm
  have hk : Measurable k := by
    change Measurable (fun ξ : Euclidean (d+3) => WithLp.toLp 2 (fun i => ((2*Real.pi*ξ i:ℝ):ℂ)))
    apply (PiLp.continuous_toLp 2 _).measurable.comp; apply measurable_pi_lambda; intro i
    exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable)
  apply signed_of_bound volume (B:=D) (by dsimp only [D]; finiteness) ρ _ k u hm hk hu
  apply diagonal_abs volume ρ hm (fun x => by dsimp [ρ,CriticalKernel.length]; positivity) (d+1) (by omega) k u hk
    (fun z => (wave_length z).le) hu
  simpa only [sq,mul_assoc,ρ] using HomogeneousTensor.euclidean d (fun x => ‖u x‖ₑ) _ hu.enorm hu.enorm

theorem periodic (d : ℕ) (u : LatticeCriticalKernel.G (d+3) → Velocity (d+3)) (hu : u 0=0) :
    let ρ := fun z : LatticeCriticalKernel.G (d+3) => CriticalKernel.length (LatticeCriticalKernel.point z)
    let k := fun z : LatticeCriticalKernel.G (d+3) => FluxEnergy.wave (LatticeCriticalKernel.point z)
    let en (q : ℕ) := energy Measure.count ρ q (fun x => ‖u x‖ₑ)
    let budget := ENNReal.ofReal (LatticeCriticalKernel.constantSq d)*en (d+1)*(en (d+3))^2
    en (d+1)≠⊤ → en (d+3)≠⊤ → Integrable (fun z => (ρ z)^(d+1)*⟪ProjectedTensor.integral Measure.count k u u z,u z⟫_ℝ) Measure.count ∧
      ‖pairing Measure.count ρ (d+1) k u‖ₑ^2 ≤ budget := by
  intro ρ k en D h0 h1
  apply signed_of_bound Measure.count (B:=D) (by dsimp only [D]; finiteness) ρ _ k u (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _)
  apply diagonal_abs Measure.count ρ (measurable_of_countable _) (fun x => by dsimp [ρ,CriticalKernel.length]; positivity) (d+1) (by omega) k u (measurable_of_countable _)
    (fun z => (wave_length (LatticeCriticalKernel.point z)).le) (measurable_of_countable _)
  have hz : (fun x => ‖u x‖ₑ) 0=0 := by simp [hu]
  simpa only [sq,mul_assoc,ρ] using HomogeneousTensor.periodic d (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ) hz hz

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.HomogeneousDiagonal