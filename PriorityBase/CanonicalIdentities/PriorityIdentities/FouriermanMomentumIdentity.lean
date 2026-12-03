import PriorityIdentities.FouriermanSynthesisCalculus

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology InnerProductSpace ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Ordinary coordinate derivative on the real Euclidean space, also used
on the real coordinate cover of the unit torus. -/
def fouriermanPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (u : X → E) (x : X) : E := fderiv ℝ u x (EuclideanSpace.single j 1)

section Derivatives
variable {G E : Type*} [MeasurableSpace G] (μ : Measure G) (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def diffMode (j : Fin d) (v : X) : ℂ := Complex.I * fouriermanWave v.ofLp j

private theorem mode_norm (j : Fin d) (v : X) : ‖diffMode j v‖ ≤ (2*Real.pi)*‖v‖ := by
  rw [diffMode,norm_mul,Complex.norm_I,one_mul]
  apply (PiLp.norm_apply_le (fouriermanWave v.ofLp) j).trans_eq
  rw [fourierman_wave_norm,← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg v)]

include hm in
private theorem differentiated_moment {F : G → E} (hF : AEStronglyMeasurable F μ)
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ) (j : Fin d) (n : ℕ) :
    Integrable (fun ξ => ‖freq ξ‖^n * ‖diffMode j (freq ξ) • F ξ‖) μ := by
  have hm' : Measurable (fun ξ => diffMode j (freq ξ)) := by unfold diffMode fouriermanWave; fun_prop
  apply ((H (n+1)).const_mul (2*Real.pi)).mono' ((hm.norm.pow_const n).aestronglyMeasurable.mul
    (hm'.aestronglyMeasurable.fun_smul hF).norm)
  apply Eventually.of_forall
  intro ξ
  change ‖‖freq ξ‖^n * ‖diffMode j (freq ξ) • F ξ‖‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n) (norm_nonneg _)),norm_smul,pow_succ]
  calc
    _ ≤ ‖freq ξ‖^n * (((2*Real.pi)*‖freq ξ‖)*‖F ξ‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mode_norm j _) (norm_nonneg _)) (pow_nonneg (norm_nonneg _) n)
    _ = _ := by ring

include hm in
private theorem differentiated_integrable {F : G → E} (hF : AEStronglyMeasurable F μ)
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ) (j : Fin d) :
    Integrable (fun ξ => diffMode j (freq ξ) • F ξ) μ := by
  have hm' : Measurable (fun ξ => diffMode j (freq ξ)) := by unfold diffMode fouriermanWave; fun_prop
  exact (integrable_norm_iff (hm'.aestronglyMeasurable.fun_smul hF)).mp (by
    simpa only [pow_zero,one_mul] using differentiated_moment μ freq hm hF H j 0)

include hm in
private theorem synthesis_sum {ι : Type*} [Fintype ι] (F : ι → G → E)
    (hi : ∀ i, Integrable (F i) μ) (x : X) :
    fouriermanSynthesis μ freq (fun ξ => ∑ i, F i ξ) x = ∑ i, fouriermanSynthesis μ freq (F i) x := by
  simp only [fouriermanSynthesis,Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => fourierman_phase_integrable μ freq hm (hi i) x)

private theorem modes_sq (v : X) : (∑ j, diffMode j v * diffMode j v) = ((-‖fouriermanWave v.ofLp‖^2 : ℝ) : ℂ) := by
  have e (j : Fin d) : diffMode j v * diffMode j v = -(((2*Real.pi*v j)^2 : ℝ) : ℂ) := by
    simp [diffMode,fouriermanWave,PiLp.smul_apply,Complex.real_smul,pow_two]
    ring_nf
    simp [Complex.I_sq]
  simp_rw [e,Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  rw [Complex.ofReal_neg]
  congr 2
  rw [fourierman_wave_norm,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _

include hm in
/-- Synthesis of the viscous symbol is the ordinary sum of second spatial
derivatives at every point. -/
theorem fourierman_synthesis_laplacian {F : G → E} (hF : Integrable F μ)
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ) (x : X) :
    (∑ j, fouriermanPartial j (fouriermanPartial j (fouriermanSynthesis μ freq F)) x) =
      fouriermanSynthesis μ freq (fun ξ => (-‖fouriermanWave (freq ξ).ofLp‖^2 : ℝ) • F ξ) x := by
  let J := fun j ξ => diffMode j (freq ξ) • F ξ
  have hi (j : Fin d) : Integrable (J j) μ := differentiated_integrable μ freq hm hF.1 H j
  have hJ (j : Fin d) := differentiated_moment μ freq hm hF.1 H j
  have h₁ : Integrable (fun ξ => ‖freq ξ‖ * ‖F ξ‖) μ := by simpa only [pow_one] using H 1
  have eqn (j : Fin d) : fouriermanPartial j (fouriermanSynthesis μ freq F) = fouriermanSynthesis μ freq (J j) :=
    funext (fourierman_synthesis_partial μ freq hm hF h₁ j)
  simp_rw [eqn]
  have e₂ (j : Fin d) : fouriermanPartial j (fouriermanSynthesis μ freq (J j)) x =
      fouriermanSynthesis μ freq (fun ξ => diffMode j (freq ξ) • J j ξ) x :=
    fourierman_synthesis_partial μ freq hm (hi j) (by simpa only [pow_one] using hJ j 1) j x
  simp_rw [e₂]
  rw [← synthesis_sum μ freq hm _ (fun j => differentiated_integrable μ freq hm (hi j).1 (hJ j) j)]
  congr 2
  funext ξ
  simp only [J,smul_smul,← Finset.sum_smul,modes_sq,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end Derivatives

section Transport
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (freq : G → EuclideanSpace ℝ (Fin d))
    (hm : Measurable freq) (hsub : ∀ a b, freq (a-b) = freq a - freq b)

private def fluxRow (j : Fin d) : V →L[ℂ] V →L[ℂ] V :=
  (PiLp.proj 2 (fun _ : Fin d => ℂ) j).smulRight (ContinuousLinearMap.id ℂ V)

private theorem contraction (v : X) (a : V) :
    Complex.I * inner ℂ (fouriermanWave v.ofLp) a = ∑ j : Fin d, a j * diffMode j v := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [RCLike.inner_apply,diffMode,fouriermanWave,PiLp.smul_apply,Complex.real_smul]
  rw [map_ofNat]
  ring

include hm hsub in
private theorem transport_rows (F : Lp V 1 μ) (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ)
    (divfree : ∀ᵐ ξ ∂μ, inner ℂ (fouriermanWave (freq ξ).ofLp) (F ξ) = 0) :
    let J := fun j ξ => diffMode j (freq ξ) • F ξ
    (fun ξ => ∫ y, (Complex.I * inner ℂ (fouriermanWave (freq ξ).ofLp) (F y)) • F (ξ-y) ∂μ) =ᵐ[μ]
      fun ξ => ∑ j : Fin d, convolution (⇑F) (J j) (fluxRow j) μ ξ := by
  intro J
  have intJ (j : Fin d) : Integrable (J j) μ := differentiated_integrable μ freq hm (Lp.aestronglyMeasurable _) H j
  have hj := ae_all_iff.mpr (fun j => (L1.integrable_coeFn F).ae_convolution_exists (fluxRow j) (intJ j))
  filter_upwards [hj] with ξ hconv
  simp only [convolution_def]
  rw [← integral_finsetSum _ (fun j _ => hconv j)]
  apply integral_congr_ae
  filter_upwards [divfree] with y hy
  have hw : fouriermanWave (freq (ξ-y)).ofLp = fouriermanWave (freq ξ).ofLp - fouriermanWave (freq y).ofLp := by
    rw [hsub]
    ext i
    simp [fouriermanWave,PiLp.sub_apply,PiLp.smul_apply,smul_sub]
  have hc : inner ℂ (fouriermanWave (freq (ξ-y)).ofLp) (F y) = inner ℂ (fouriermanWave (freq ξ).ofLp) (F y) := by
    rw [hw,inner_sub_left,hy,sub_zero]
  rw [← hc,contraction,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  change (F y j * diffMode j (freq (ξ-y))) • F (ξ-y) = F y j • (diffMode j (freq (ξ-y)) • F (ξ-y))
  rw [mul_smul]

include hm hsub in
/-- For a solenoidal Fourier slice the synthesized conservative
convolution is exactly the ordinary pointwise advection of its velocity. -/
theorem fourierman_synthesis_advection (F : Lp V 1 μ) (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ)
    (divfree : ∀ᵐ ξ ∂μ, inner ℂ (fouriermanWave (freq ξ).ofLp) (F ξ) = 0) (x : X) :
    let u := fouriermanSynthesis μ freq (⇑F)
    fouriermanSynthesis μ freq (fun ξ => ∫ y, (Complex.I * inner ℂ (fouriermanWave (freq ξ).ofLp) (F y)) • F (ξ-y) ∂μ) x =
      ∑ j, u x j • fouriermanPartial j u x := by
  intro u
  let J := fun j ξ => diffMode j (freq ξ) • F ξ
  have hi := L1.integrable_coeFn F
  have intJ (j : Fin d) : Integrable (J j) μ := differentiated_integrable μ freq hm hi.1 H j
  have heq := transport_rows μ freq hm hsub F H divfree
  calc
    _ = fouriermanSynthesis μ freq (fun ξ => ∑ j : Fin d, convolution (⇑F) (J j) (fluxRow j) μ ξ) x := by
      exact integral_congr_ae (heq.mono fun ξ hξ => congrArg (𝐞 (inner ℝ (freq ξ) x) • ·) hξ)
    _ = _ := by
      rw [synthesis_sum μ freq hm _ (fun j => hi.integrable_convolution (fluxRow j) (intJ j))]
      apply Finset.sum_congr rfl
      intro j _
      rw [fourierman_synthesis_convolution μ freq hm hsub _ hi (intJ j)]
      change u x j • fouriermanSynthesis μ freq (J j) x = u x j • fouriermanPartial j u x
      rw [show fouriermanPartial j u x = fouriermanSynthesis μ freq (J j) x from
        fourierman_synthesis_partial μ freq hm hi (by simpa only [pow_one] using H 1) j x]

end Transport
section Equation
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq)
    (hsub : ∀ a b, freq (a-b) = freq a - freq b)

include hm in
private theorem synth_component {F : G → V} (hF : Integrable F μ) (i : Fin d) (x : X) :
    fouriermanSynthesis μ freq F x i = fouriermanSynthesis μ freq (fun ξ => F ξ i) x := by
  let L := PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) i
  have he := L.integral_comp_comm (fourierman_phase_integrable μ freq hm hF x)
  exact he.symm

include hm in
private theorem pressure_gradient {P : G → ℂ} (hi : Integrable P μ)
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖P ξ‖) μ) (c : ℂ) (x : X) (i : Fin d) :
    let g := fun ξ => (Complex.I * P ξ) • fouriermanWave (freq ξ).ofLp
    Integrable g μ ∧ fouriermanSynthesis μ freq g x i =
      fouriermanPartial i (fun z => fouriermanSynthesis μ freq P z - c) x := by
  intro g
  have hg : Integrable g μ := by
    have h₁ : Integrable (fun ξ => ‖freq ξ‖ * ‖P ξ‖) μ := by simpa only [pow_one] using H 1
    have hw : Measurable (fun ξ => fouriermanWave (freq ξ).ofLp) := by unfold fouriermanWave; fun_prop
    apply (h₁.const_mul (2*Real.pi)).mono' ((aestronglyMeasurable_const.mul hi.1).fun_smul hw.aestronglyMeasurable)
    apply Eventually.of_forall
    intro ξ
    change ‖(Complex.I * P ξ) • fouriermanWave (freq ξ).ofLp‖ ≤ _
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,fourierman_wave_norm,← EuclideanSpace.real_norm_sq_eq,
      Real.sqrt_sq (norm_nonneg (freq ξ))]
    linarith only [mul_assoc (2*Real.pi) ‖freq ξ‖ ‖P ξ‖,mul_comm ‖P ξ‖ (2*Real.pi*‖freq ξ‖)]
  refine ⟨hg,?_⟩
  rw [synth_component μ freq hm hg]
  unfold fouriermanPartial
  rw [fderiv_sub_const,fourierman_synthesis_partial μ freq hm hi (by simpa only [pow_one] using H 1)]
  congr 2
  funext ξ
  change (Complex.I * P ξ) * fouriermanWave (freq ξ).ofLp i = (Complex.I * fouriermanWave (freq ξ).ofLp i) * P ξ
  ring

include hm in
private theorem synth_divergence (F : Lp V 1 μ) (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ)
    (divfree : ∀ᵐ ξ ∂μ, inner ℂ (fouriermanWave (freq ξ).ofLp) (F ξ) = 0) (x : X) :
    (∑ j, fouriermanPartial j (fouriermanSynthesis μ freq (⇑F)) x j) = 0 := by
  let J := fun j ξ => diffMode j (freq ξ) • F ξ
  have hj (j : Fin d) : Integrable (J j) μ := differentiated_integrable μ freq hm (L1.integrable_coeFn F).1 H j
  let L := fun j => PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j
  have hc (j : Fin d) : Integrable (fun ξ => J j ξ j) μ := (L j).integrable_comp (hj j)
  have he (j : Fin d) : fouriermanPartial j (fouriermanSynthesis μ freq (⇑F)) x j =
      fouriermanSynthesis μ freq (fun ξ => J j ξ j) x := by
    rw [fouriermanPartial,fourierman_synthesis_partial μ freq hm (L1.integrable_coeFn F) (by simpa only [pow_one] using H 1)]
    exact synth_component μ freq hm (hj j) _ _
  simp_rw [he]
  rw [← synthesis_sum μ freq hm _ hc]
  apply integral_eq_zero_of_ae
  filter_upwards [divfree] with ξ h
  have e := contraction (freq ξ) (F ξ)
  rw [h,mul_zero] at e
  have ez : (∑ j, J j ξ j) = 0 := by
    simpa only [J,PiLp.smul_apply,smul_eq_mul,mul_comm] using e.symm
  simp [ez]

include hm hsub in
/-- Pointwise physical momentum and incompressibility for the same Fourier
slice. Subtracting a spatial constant permits either pressure gauge. -/
theorem fourierman_synthesis_momentum_of_rate {ν : ℝ} (F : Lp V 1 μ) (R : G → V)
    (rate : R =ᵐ[μ] fouriermanMomentumRate μ (fun ξ => fouriermanWave (freq ξ).ofLp) ν F)
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ)
    (Pmom : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n *
      ‖fouriermanPressureAmplitude μ (fun ξ => fouriermanWave (freq ξ).ofLp) F F ξ‖) μ)
    (divfree : ∀ᵐ ξ ∂μ, inner ℂ (fouriermanWave (freq ξ).ofLp) (F ξ) = 0) (c : ℂ) (x : X) :
    let u := fouriermanSynthesis μ freq (⇑F)
    let p := fun z => fouriermanSynthesis μ freq (fouriermanPressureAmplitude μ (fun ξ => fouriermanWave (freq ξ).ofLp) F F) z - c
    (∑ j, fouriermanPartial j u x j) = 0 ∧
      ∀ i : Fin d, fouriermanSynthesis μ freq R x i +
        (∑ j, u x j • fouriermanPartial j u x) i + fouriermanPartial i p x =
        ν • (∑ j, fouriermanPartial j (fouriermanPartial j u) x) i := by
  intro u p
  let wave := fun ξ => fouriermanWave (freq ξ).ofLp
  have hw : Measurable wave := by unfold wave fouriermanWave; fun_prop
  let P := fouriermanPressureAmplitude μ wave F F
  let lap := fun ξ => (-‖wave ξ‖^2 : ℝ) • F ξ
  let adv := fun ξ => ∫ y, (Complex.I * inner ℂ (wave ξ) (F y)) • F (ξ-y) ∂μ
  let grad := fun ξ => (Complex.I * P ξ) • wave ξ
  have hP := (fourierman_pressure_L1 μ wave hw F F).1
  have hlap : Integrable lap μ := by
    have hc : Measurable (fun ξ => -‖wave ξ‖^2) := (hw.norm.pow_const 2).neg
    apply ((H 2).const_mul ((2*Real.pi)^2)).mono' (hc.aestronglyMeasurable.fun_smul (Lp.aestronglyMeasurable _))
    apply Eventually.of_forall
    intro ξ
    change ‖(-‖wave ξ‖^2 : ℝ) • F ξ‖ ≤ _
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
    have he : ‖wave ξ‖ = 2*Real.pi*‖freq ξ‖ := by
      dsimp only [wave]
      rw [fourierman_wave_norm,← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
    rw [he,mul_pow,mul_assoc]
  have hadv : Integrable adv μ := by
    have intJ (j : Fin d) := differentiated_integrable μ freq hm (L1.integrable_coeFn F).1 H j
    apply (integrable_finsetSum Finset.univ (fun j _ => (L1.integrable_coeFn F).integrable_convolution (fluxRow j) (intJ j))).congr
    exact (transport_rows μ freq hm hsub F H divfree).symm
  have hgrad : Integrable grad μ := by
    have hmP := hP.aestronglyMeasurable
    apply ((Pmom 1).const_mul (2*Real.pi)).mono' ((aestronglyMeasurable_const.mul hmP).fun_smul hw.aestronglyMeasurable)
    apply Eventually.of_forall
    intro ξ
    change ‖(Complex.I * P ξ) • wave ξ‖ ≤ _
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,pow_one]
    dsimp only [wave]
    rw [fourierman_wave_norm,← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
    exact le_of_eq (by ring)
  have link : fouriermanSynthesis μ freq R x =
      ν • fouriermanSynthesis μ freq lap x - (fouriermanSynthesis μ freq adv x + fouriermanSynthesis μ freq grad x) := by
    let χ := fun ξ => 𝐞 (inner ℝ (freq ξ) x)
    have hL := fourierman_phase_integrable μ freq hm hlap x
    have hA := fourierman_phase_integrable μ freq hm hadv x
    have hG := fourierman_phase_integrable μ freq hm hgrad x
    change (∫ ξ, χ ξ • R ξ ∂μ) = ν • (∫ ξ, χ ξ • lap ξ ∂μ) - ((∫ ξ, χ ξ • adv ξ ∂μ) + ∫ ξ, χ ξ • grad ξ ∂μ)
    rw [← integral_smul,← integral_add hA hG]
    have hs := integral_sub (hL.smul ν) (hA.add hG)
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply] at hs
    rw [← hs]
    apply integral_congr_ae
    filter_upwards [rate] with ξ he
    rw [he]
    change χ ξ • ((-(ν*‖wave ξ‖^2)) • F ξ - (adv ξ + grad ξ)) = _
    dsimp only [lap]
    rw [smul_sub,smul_add,smul_comm (χ ξ) (-(ν*‖wave ξ‖^2)),smul_comm (χ ξ) (-‖wave ξ‖^2 : ℝ),smul_smul,mul_neg]
  refine ⟨synth_divergence μ freq hm F H divfree x,fun i => ?_⟩
  have pg := (pressure_gradient μ freq hm hP Pmom c x i).2
  have ad := fourierman_synthesis_advection μ freq hm hsub F H divfree x
  have ld := fourierman_synthesis_laplacian μ freq hm (L1.integrable_coeFn F) H x
  rw [← ld,ad] at link
  have e := congrArg (fun v : V => v i) link
  -- componentwise evaluation of the synthesized velocity identity
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply] at e
  rw [← pg]
  linear_combination e

include hm hsub in
/-- Pointwise physical momentum and incompressibility for the same Fourier
slice. Subtracting a spatial constant permits either pressure gauge. -/
theorem fourierman_synthesis_momentum {ν : ℝ} (F R : Lp V 1 μ)
    (rate : ⇑R =ᵐ[μ] fouriermanMomentumRate μ (fun ξ => fouriermanWave (freq ξ).ofLp) ν F)
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ)
    (Pmom : ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n *
      ‖fouriermanPressureAmplitude μ (fun ξ => fouriermanWave (freq ξ).ofLp) F F ξ‖) μ)
    (divfree : ∀ᵐ ξ ∂μ, inner ℂ (fouriermanWave (freq ξ).ofLp) (F ξ) = 0) (c : ℂ) (x : X) :
    let u := fouriermanSynthesis μ freq (⇑F)
    let p := fun z => fouriermanSynthesis μ freq (fouriermanPressureAmplitude μ (fun ξ => fouriermanWave (freq ξ).ofLp) F F) z - c
    (∑ j, fouriermanPartial j u x j) = 0 ∧
      ∀ i : Fin d, fouriermanSynthesis μ freq (⇑R) x i +
        (∑ j, u x j • fouriermanPartial j u x) i + fouriermanPartial i p x =
        ν • (∑ j, fouriermanPartial j (fouriermanPartial j u) x) i :=
  fourierman_synthesis_momentum_of_rate μ freq hm hsub F R rate H Pmom divfree c x

end Equation
end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_synthesis_laplacian
#print axioms Mejor.Fourierman.fourierman_synthesis_advection
#print axioms Mejor.Fourierman.fourierman_synthesis_momentum
