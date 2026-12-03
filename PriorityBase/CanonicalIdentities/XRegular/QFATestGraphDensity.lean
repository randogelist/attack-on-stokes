import XRegular.QFAWeightedTestDensity
import QFASafeH1Restart.ConditionalTail

/-! Passage from weighted annular Fourier approximation to a common sequence
of compact solenoidal tests for the physical velocity and its first two
spatial derivatives. -/
namespace MethbokeAddon.QuasiFeffermanA

open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform ContDiff Topology ENNReal
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open QFA.Endpoints.Representation

namespace CompactTestDensity

/-- An empty index leaves the field unchanged. A coordinate index takes the
corresponding physical directional derivative. -/
noncomputable def spatialStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Option (Fin 3)) (g : SchwartzMap Space E) : SchwartzMap Space E :=
  j.elim g fun k => LineDeriv.lineDerivOp (coordinateVector k) g

private theorem cont_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Option (Fin 3)) : Continuous (spatialStep (E := E) j) := by
  cases j with
  | none => exact continuous_id
  | some i => exact LineDeriv.continuous_lineDerivOp _

private noncomputable def coord (i : Option (Fin 3)) (ξ : Space) : ℂ :=
  i.elim 1 fun j => (ξ j : ℂ)

private noncomputable def angularFactor (i : Option (Fin 3)) : ℂ :=
  i.elim 1 fun _ => 2 * Real.pi * Complex.I

private theorem inner_coord (ξ : Space) (i : Fin 3) : inner ℝ ξ (coordinateVector i) = ξ i := by
  rw [real_inner_comm]
  simpa only [EuclideanSpace.basisFun_apply,coordinateVector] using EuclideanSpace.basisFun_inner (Fin 3) ℝ ξ i

private theorem Fourier_step (i : Option (Fin 3)) (f : SchwartzMap Space ComplexVector) (ξ : Space) :
    𝓕 (spatialStep i f) ξ = (angularFactor i * coord i ξ) • (𝓕 f ξ) := by
  cases i with
  | none => simp [spatialStep,coord,angularFactor]
  | some j =>
    change 𝓕 (LineDeriv.lineDerivOp (coordinateVector j) f) ξ = _
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    have hm : (fun x => inner ℝ x (coordinateVector j)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (coordinateVector j)).hasTemperateGrowth
    change (2 * Real.pi * Complex.I) •
      (SchwartzMap.smulLeftCLM ComplexVector (inner ℝ · (coordinateVector j)) (𝓕 f) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hm,inner_coord]
    change (2 * Real.pi * Complex.I) • ((ξ j) • 𝓕 f ξ) =
      ((2 * Real.pi * Complex.I) * (ξ j : ℂ)) • 𝓕 f ξ
    rw [mul_smul (2 * Real.pi * Complex.I) (ξ j : ℂ)]
    congr 1

private theorem step_real (i : Option (Fin 3)) (g : SchwartzMap Space ComplexVector) :
    spatialStep i (g.postcompCLM RealFourier.realPartVectorCLM) =
      (spatialStep i g).postcompCLM RealFourier.realPartVectorCLM := by
  cases i with
  | none => rfl
  | some j =>
    apply SchwartzMap.ext
    intro x
    change fderiv ℝ (fun y => RealFourier.realPartVectorCLM (g y)) x (coordinateVector j) = _
    exact congrArg (fun A : Space →L[ℝ] Space => A (coordinateVector j))
      ((RealFourier.realPartVectorCLM.hasFDerivAt.comp x (g.hasFDerivAt x)).fderiv)

private theorem lp_real (g : SchwartzMap Space ComplexVector) :
    RealFourier.realPartL2CLM (g.toLp 2 volume) =
      (g.postcompCLM RealFourier.realPartVectorCLM).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [RealFourier.realPartL2_ae (g.toLp 2 volume),
    g.coeFn_toLp 2 (volume : Measure Space),
    (g.postcompCLM RealFourier.realPartVectorCLM).coeFn_toLp 2 (volume : Measure Space)]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

private theorem jet_symbol (i j : Option (Fin 3)) (g : SchwartzMap Space ComplexVector) (ξ : Space) :
    𝓕 (spatialStep i (spatialStep j (𝓕⁻ g))) ξ =
      (angularFactor i * angularFactor j) • ((coord i ξ * coord j ξ) • g ξ) := by
  rw [Fourier_step,Fourier_step,fourier_fourierInv_eq,smul_smul,smul_smul]
  congr 1
  ring

private theorem coord_prod_le (i j : Option (Fin 3)) (ξ : Space) :
    ‖coord i ξ * coord j ξ‖ ≤ 1 + ‖ξ‖^2 := by
  have b (k : Fin 3) : ‖(ξ k : ℂ)‖ ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ k
  have hn : ‖ξ‖ ≤ 1 + ‖ξ‖^2 := by nlinarith [sq_nonneg (‖ξ‖-1)]
  cases i with
  | none =>
    cases j with
    | none => simp [coord]
    | some j => simpa [coord] using (b j).trans hn
  | some i =>
    cases j with
    | none => simpa [coord] using (b i).trans hn
    | some j =>
      simp only [coord,Option.elim_some,norm_mul]
      nlinarith only [mul_le_mul (b i) (b j) (norm_nonneg _) (norm_nonneg _),sq_nonneg ‖ξ‖]

private theorem continuous_coord (i : Option (Fin 3)) : Continuous (coord i) := by
  cases i with
  | none => exact continuous_const
  | some i => exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)

private theorem jet_mem (F : ComplexL2)
    (hw : MemLp (fun ξ : Space => (1 + ‖ξ‖^2) • F ξ) 2 volume) (i j : Option (Fin 3)) :
    MemLp (fun ξ => (angularFactor i * angularFactor j) • ((coord i ξ * coord j ξ) • F ξ)) 2 volume := by
  change MemLp ((angularFactor i * angularFactor j) • (fun ξ => (coord i ξ * coord j ξ) • F ξ)) 2 volume
  apply MemLp.const_smul
  apply hw.mono (((continuous_coord i).mul (continuous_coord j)).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable F))
  filter_upwards with ξ
  change ‖(coord i ξ * coord j ξ) • F ξ‖ ≤ ‖(1 + ‖ξ‖^2) • F ξ‖
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  gcongr
  exact coord_prod_le i j ξ

private noncomputable def target (F : ComplexL2)
    (hw : MemLp (fun ξ : Space => (1 + ‖ξ‖^2) • F ξ) 2 volume) (i j : Option (Fin 3)) : ComplexL2 :=
  (jet_mem F hw i j).toLp _

private theorem target_ae (F : ComplexL2)
    (hw : MemLp (fun ξ : Space => (1 + ‖ξ‖^2) • F ξ) 2 volume) (i j : Option (Fin 3)) :
    (⇑(target F hw i j)) =ᵐ[volume]
      (fun ξ => (angularFactor i * angularFactor j) • ((coord i ξ * coord j ξ) • F ξ)) :=
  (jet_mem F hw i j).coeFn_toLp

private theorem annular_jet_tendsto (F : ComplexL2)
    (hw : MemLp (fun ξ : Space => (1 + ‖ξ‖^2) • F ξ) 2 volume)
    (g : ℕ → SchwartzMap Space ComplexVector)
    (herr : ∀ m : Space → ℂ, (∀ ξ, ‖m ξ‖ ≤ 1 + ‖ξ‖^2) →
      Tendsto (fun n => eLpNorm (fun ξ => m ξ • (g n ξ - F ξ)) 2 volume) atTop (𝓝 0))
    (i j : Option (Fin 3)) :
    Tendsto (fun n => (spatialStep i (spatialStep j
      ((𝓕⁻ (g n)).postcompCLM RealFourier.realPartVectorCLM))).toLp 2 volume) atTop
      (𝓝 (RealFourier.realPartL2CLM (𝓕⁻ (target F hw i j)))) := by
  let c := angularFactor i * angularFactor j
  let m := fun ξ => coord i ξ * coord j ξ
  let H := fun n => spatialStep i (spatialStep j (𝓕⁻ (g n)))
  have err (n) : eLpNorm (fun ξ => 𝓕 (H n) ξ - target F hw i j ξ) 2 volume =
      ‖c‖ₑ * eLpNorm (fun ξ => m ξ • (g n ξ - F ξ)) 2 volume := by
    rw [← eLpNorm_const_smul]
    apply eLpNorm_congr_ae
    filter_upwards [target_ae F hw i j] with ξ h
    change 𝓕 (spatialStep i (spatialStep j (𝓕⁻ (g n)))) ξ - target F hw i j ξ =
      c • (m ξ • (g n ξ - F ξ))
    rw [jet_symbol,h,smul_sub,smul_sub]
  have hlim := (ENNReal.continuous_const_mul (enorm_ne_top (x := c))).continuousAt.tendsto.comp
    (herr m (coord_prod_le i j))
  have fourierErr : Tendsto (fun n => eLpNorm (fun ξ =>
      𝓕 (H n) ξ - (𝓕 (𝓕⁻ (target F hw i j)) : ComplexL2) ξ) 2 volume) atTop (𝓝 0) := by
    simpa only [fourier_fourierInv_eq,err,mul_zero] using (show Tendsto (fun n => ‖c‖ₑ * eLpNorm (fun ξ => m ξ • (g n ξ - F ξ)) 2 volume) atTop (𝓝 (‖c‖ₑ * 0)) from hlim)
  have phys := tendsto_inverse_fourier_schwartz_toLp fourierErr
  have realLim := RealFourier.realPartL2CLM.continuous.continuousAt.tendsto.comp phys
  change Tendsto (fun n => RealFourier.realPartL2CLM ((𝓕⁻ (𝓕 (H n))).toLp 2 volume)) atTop _ at realLim
  simpa only [fourierInv_fourier_eq, lp_real, H, step_real] using realLim

private abbrev Index := Option (Fin 3) × Option (Fin 3)

private noncomputable def values (z : SchwartzMap Space Space) (a : Index) : SpatialL2 :=
  (spatialStep a.1 (spatialStep a.2 z)).toLp 2 volume

private theorem continuous_values : Continuous values := continuous_pi fun a =>
  SchwartzMap.continuous_toLp.comp ((cont_step a.1).comp (cont_step a.2))

private def testGraphs : Set (Index → SpatialL2) :=
  {v | ∃ (z : SchwartzMap Space Space) (f : SpatialMomentumTest),
    (z : Space → Space) = f.value ∧ values z = v}

/-- A single sequence of smooth compact solenoidal tests approximates every
physical derivative up to order two whenever the weighted annular frequency
errors vanish. Each target is the real inverse of the actual Fourier
derivative multiplier. -/
theorem tests_of_weighted_approximation (F : ComplexL2)
    (hw : MemLp (fun ξ : Space => (1 + ‖ξ‖^2) • F ξ) 2 volume)
    (g : ℕ → SchwartzMap Space ComplexVector)
    (ha : ∀ k, AttackOnStokes.Bridges.EuclideanDensity.annular (g k : Space → ComplexVector))
    (ht : ∀ k ξ, ∑ j : Fin 3, (ξ j : ℂ)*g k ξ j = 0)
    (herr : ∀ m : Space → ℂ, (∀ ξ, ‖m ξ‖ ≤ 1 + ‖ξ‖^2) →
      Tendsto (fun n => eLpNorm (fun ξ => m ξ • (g n ξ - F ξ)) 2 volume) atTop (𝓝 0)) :
    ∃ (z : ℕ → SchwartzMap Space Space) (f : ℕ → SpatialMomentumTest),
      (∀ k, (z k : Space → Space) = (f k).value) ∧ ∀ (i j : Option (Fin 3)),
      Tendsto (fun n => (spatialStep i (spatialStep j (z n))).toLp 2 volume) atTop
        (𝓝 (RealFourier.realPartL2CLM (𝓕⁻ (target F hw i j)))) := by
  let X := fun k => (𝓕⁻ (g k)).postcompCLM RealFourier.realPartVectorCLM
  let v := fun q : Index => RealFourier.realPartL2CLM (𝓕⁻ (target F hw q.1 q.2))
  have hlim : Tendsto (fun k => values (X k)) atTop (𝓝 v) :=
    tendsto_pi_nhds.mpr fun q => annular_jet_tendsto F hw g herr q.1 q.2
  have hcore (k) : values (X k) ∈ closure testGraphs := by
    obtain ⟨z,f,hzf,hℒ⟩ := annular_real_inverse_tests (g k) (ha k) (ht k)
    apply mem_closure_of_tendsto (continuous_values.continuousAt.tendsto.comp hℒ)
    exact .of_forall fun l => ⟨z l,f l,hzf l,rfl⟩
  have hcl := isClosed_closure.mem_of_tendsto hlim (.of_forall hcore)
  obtain ⟨p,hp,hℒ⟩ := mem_closure_iff_seq_limit.mp hcl
  choose z f he hz using hp
  refine ⟨z,f,he,fun i j => ?_⟩
  have hj := tendsto_pi_nhds.mp hℒ (i,j)
  simpa only [← hz,values,v] using hj

private theorem weak_gradient_limit {u : ℕ → SpatialL2} {G : ℕ → Fin 3 → SpatialL2}
    {v : SpatialL2} {D : Fin 3 → SpatialL2} (h : ∀ n, SpatialWeakGradient (u n) (G n))
    (hu : Tendsto u atTop (𝓝 v)) (hG : ∀ j, Tendsto (fun n => G n j) atTop (𝓝 (D j))) :
    SpatialWeakGradient v D := by
  have ht : Tendsto (fun n => h1Pack (u n) (G n)) atTop (𝓝 (h1Pack v D)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => SpatialL2)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro k
    exact Fin.cases hu hG k
  apply (mem_physicalH1Graph_iff (h1Pack v D)).mp
  exact physicalH1_isClosed.mem_of_tendsto ht (.of_forall fun n => (mem_physicalH1Graph_iff _).mpr (h n))

/-- Strong physical H¹ graph convergence also controls the physical L³
norm of the error. -/
theorem tendsto_L3_of_weak_gradient {u : ℕ → SpatialL2} {G : ℕ → Fin 3 → SpatialL2}
    {v : SpatialL2} {D : Fin 3 → SpatialL2} (h : ∀ n, SpatialWeakGradient (u n) (G n))
    (hv : SpatialWeakGradient v D) (hu : Tendsto u atTop (𝓝 v))
    (hG : ∀ j, Tendsto (fun n => G n j) atTop (𝓝 (D j))) :
    Tendsto (fun n => eLpNorm (u n - v : SpatialL2) 3 volume) atTop (𝓝 0) := by
  have hd (n) : SpatialWeakGradient (u n - v) (fun j => G n j - D j) := by
    exact physicalH1_weakGradient (physicalH1OfWeakGradient (u n) (G n) (h n) -
      physicalH1OfWeakGradient v D hv)
  have he : Tendsto (fun n => ‖u n - v‖ₑ) atTop (𝓝 0) := by
    simpa only [sub_self,enorm_zero] using (hu.sub (tendsto_const_nhds (x := v))).enorm
  have he' (j) : Tendsto (fun n => ‖G n j - D j‖ₑ) atTop (𝓝 0) := by
    simpa only [sub_self,enorm_zero] using ((hG j).sub (tendsto_const_nhds (x := D j))).enorm
  have hsum : Tendsto (fun n => ∑ j, ‖G n j - D j‖ₑ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => he' j)
  let c : ℝ≥0∞ := SNormLESNormFDerivOfEqConst Space (volume : Measure Space) 2
  have hgrad : Tendsto (fun n => c * ∑ j, ‖G n j - D j‖ₑ) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (ENNReal.continuous_const_mul (show c ≠ ⊤ by exact ENNReal.coe_ne_top)).continuousAt.tendsto.comp hsum
  have hp : Tendsto (fun q : ℝ≥0∞ => q ^ (1/2 : ℝ)) (𝓝 0) (𝓝 (0^(1/2 : ℝ))) := ENNReal.continuous_rpow_const.continuousAt
  have e0 : Tendsto (fun n => ‖u n - v‖ₑ ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using hp.comp he
  have e1 : Tendsto (fun n => (c * ∑ j, ‖G n j - D j‖ₑ) ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using hp.comp hgrad
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le)
    (fun n => physical_eLpNorm_three_le_of_weak_gradient (hd n))
  change Tendsto (fun n => ‖u n - v‖ₑ ^ (1/2 : ℝ) * (c * ∑ j, ‖G n j - D j‖ₑ) ^ (1/2 : ℝ)) atTop (𝓝 0)
  simpa only [mul_zero] using ENNReal.Tendsto.mul e0 (Or.inr ENNReal.zero_ne_top) e1 (Or.inr ENNReal.zero_ne_top)

/-- Every solenoidal weak-gradient field with finite fourth Fourier moment
has a single sequence of smooth compact solenoidal tests converging to the
velocity in L², its native gradient in L² and L³, and its weak Hessian in
L². The weak Hessian is constructed from that same sequence. -/
theorem compact_tests_fourth_moment {u : SpatialL2} {G : Fin 3 → SpatialL2}
    (hu : Solenoidal u) (hG : SpatialWeakGradient u G)
    (h4 : Integrable (fun ξ : Space => ‖ξ‖^4 * ‖(𝓕 (complexifyL2 u) : ComplexL2) ξ‖^2)) :
    ∃ (H : Fin 3 → Fin 3 → SpatialL2) (z : ℕ → SchwartzMap Space Space) (f : ℕ → SpatialMomentumTest),
      (∀ j, SpatialWeakGradient (G j) (H j)) ∧ (∀ n, (z n : Space → Space) = (f n).value) ∧
      Tendsto (fun n => (z n).toLp 2 volume) atTop (𝓝 u) ∧ ∀ j : Fin 3,
      let Dz := fun n => LineDeriv.lineDerivOp (coordinateVector j) (z n)
      Tendsto (fun n => (Dz n).toLp 2 volume) atTop (𝓝 (G j)) ∧
      Tendsto (fun n => eLpNorm ((Dz n).toLp 2 volume - G j : SpatialL2) 3 volume) atTop (𝓝 0) ∧
      ∀ k : Fin 3, Tendsto (fun n => (LineDeriv.lineDerivOp (coordinateVector k) (Dz n)).toLp 2 volume)
        atTop (𝓝 (H j k)) := by
  let F : ComplexL2 := 𝓕 (complexifyL2 u)
  have hw := fourth_moment_weight_memLp h4
  obtain ⟨g,ha,ht,he⟩ := h2_weighted_annular_approximation hu h4
  obtain ⟨z,f,hzf,hlim⟩ := tests_of_weighted_approximation F hw g ha ht he
  let D := fun j : Fin 3 => RealFourier.realPartL2CLM (𝓕⁻ (target F hw none (some j)))
  let H := fun j k : Fin 3 => RealFourier.realPartL2CLM (𝓕⁻ (target F hw (some k) (some j)))
  have orig : target F hw none none = F := by
    apply Lp.ext
    have h := target_ae F hw none none
    simpa only [coord,angularFactor,Option.elim_none,one_mul,one_smul] using h
  have hz : Tendsto (fun n => (z n).toLp 2 volume) atTop (𝓝 u) := by
    have vel := hlim none none
    change Tendsto (fun n => (z n).toLp 2 volume) atTop (𝓝 (RealFourier.realPartL2CLM (𝓕⁻ (target F hw none none)))) at vel
    simpa only [orig,F,fourierInv_fourier_eq,RealFourier.realPartL2_complexify] using vel
  have hD : SpatialWeakGradient u D := weak_gradient_limit (fun n => schwartz_spatialWeakGradient (z n))
    hz (fun j => hlim none (some j))
  have eqD := spatialWeakGradient_unique hD hG
  have hH (j) : SpatialWeakGradient (G j) (H j) := by
    rw [← eqD]
    exact weak_gradient_limit (fun n => schwartz_spatialWeakGradient (spatialStep (some j) (z n)))
      (hlim none (some j)) (fun k => hlim (some k) (some j))
  refine ⟨H,z,f,hH,hzf,hz,fun j => ?_⟩
  have first : Tendsto (fun n => (spatialStep (some j) (z n)).toLp 2 volume) atTop (𝓝 (G j)) := by
    rw [← eqD]
    exact hlim none (some j)
  exact ⟨first,tendsto_L3_of_weak_gradient (fun n => schwartz_spatialWeakGradient (spatialStep (some j) (z n)))
    (hH j) first (fun k => hlim (some k) (some j)),fun k => hlim (some k) (some j)⟩

end CompactTestDensity
end MethbokeAddon.QuasiFeffermanA
