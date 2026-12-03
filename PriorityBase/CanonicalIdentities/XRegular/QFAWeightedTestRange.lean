import XRegular.QFAWeightedTestDensity
import MethbokeAddon.QuasiFeffermanA.PhysicalH1Divergence

/-! The quadratic-weighted Fourier images of the genuine compact momentum
tests are dense in the whole Hermitian transverse energy Hilbert space. -/
namespace MethbokeAddon.QuasiFeffermanA

open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform ContDiff Topology ComplexConjugate
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open QFA.Endpoints.Representation
open AttackOnStokes.Bridges.FourierTrace
open PhysicalH1Divergence

namespace CompactTestDensity

private noncomputable def testSchwartz (f : SpatialMomentumTest) : SchwartzMap Space Space :=
  f.compact_support.toSchwartzMap f.smooth

private theorem coe_test (f : SpatialMomentumTest) :
    (testSchwartz f).toLp 2 volume = f.toSpatialL2 := by
  apply Lp.ext
  exact ((testSchwartz f).coeFn_toLp 2 volume).trans
    (f.smooth.continuous.memLp_of_hasCompactSupport (p := 2) f.compact_support).coeFn_toLp.symm

private theorem test_solenoidal (f : SpatialMomentumTest) : Solenoidal f.toSpatialL2 := by
  rw [← coe_test]
  let s := testSchwartz f
  let G := fun j => (LineDeriv.lineDerivOp (coordinateVector j) s).toLp 2 volume
  apply (spatialWeakGradient_solenoidal_iff_trace_eq_zero (schwartz_spatialWeakGradient s)).mpr
  apply Lp.ext
  have rep : ∀ᵐ x : Space ∂volume, ∀ j, G j x = (LineDeriv.lineDerivOp (coordinateVector j) s) x :=
    ae_all_iff.mpr fun j => (LineDeriv.lineDerivOp (coordinateVector j) s).coeFn_toLp 2 volume
  filter_upwards [spatialGradientTrace_ae G,rep,Lp.coeFn_zero Space 2 (volume : Measure Space)] with x he hg hz
  rw [he,hz]
  have div : ∑ j : Fin 3, (G j x) j = 0 := by
    simp only [hg,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact f.solenoidal x
  rw [div,zero_smul]
  rfl

private noncomputable def weight (ξ : Space) : ℝ := 1 + ‖ξ‖^2

private theorem weight_growth : weight.HasTemperateGrowth := by
  have h := Function.hasTemperateGrowth_one_add_norm_sq_rpow Space 1
  simp only [Real.rpow_one] at h
  exact h

private noncomputable def W (s : SchwartzMap Space Space) : SchwartzMap Space ComplexVector :=
  SchwartzMap.smulLeftCLM ComplexVector weight (𝓕 (s.postcompCLM complexifyVectorLI.toContinuousLinearMap))

private theorem W_apply (s : SchwartzMap Space Space) (ξ : Space) :
    W s ξ = weight ξ • 𝓕 (s.postcompCLM complexifyVectorLI.toContinuousLinearMap) ξ :=
  SchwartzMap.smulLeftCLM_apply_apply weight_growth _ _

private theorem W_ae (s : SchwartzMap Space Space) :
    (⇑((W s).toLp 2 volume)) =ᵐ[volume]
      (fun ξ => weight ξ • (𝓕 (complexifyL2 (s.toLp 2 volume)) : ComplexL2) ξ) := by
  let f := s.postcompCLM complexifyVectorLI.toContinuousLinearMap
  have eq : complexifyL2 (s.toLp 2 volume) = f.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [complexifyL2_ae (s.toLp 2 volume),s.coeFn_toLp 2 (volume : Measure Space),
      f.coeFn_toLp 2 (volume : Measure Space)] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    rfl
  rw [eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(W s).coeFn_toLp 2 (volume : Measure Space),
    (𝓕 f).coeFn_toLp 2 (volume : Measure Space)] with x h₁ h₂
  rw [h₁,h₂,W_apply]

/-- The genuine compact test's quadratic-weighted Hermitian transverse
Fourier coordinate. -/
noncomputable def weightedTest (f : SpatialMomentumTest) : solenoidal (euclidean 3) := by
  refine ⟨(W (testSchwartz f)).toLp 2 volume,?_⟩
  let F : ComplexL2 := 𝓕 (complexifyL2 f.toSpatialL2)
  have he := W_ae (testSchwartz f)
  rw [coe_test] at he
  have had := fourier_admissible f.toSpatialL2 (test_solenoidal f)
  filter_upwards [he,RealFourier.ae_neg_of_ae he,had] with ξ h hr h₁
  change (∀ i, ((W (testSchwartz f)).toLp 2 volume (-ξ)) i = conj (((W (testSchwartz f)).toLp 2 volume ξ) i)) ∧ _
  change (W (testSchwartz f)).toLp 2 volume ξ = weight ξ • F ξ at h
  change (W (testSchwartz f)).toLp 2 volume (-ξ) = weight (-ξ) • F (-ξ) at hr
  rw [h,hr]
  have even : weight (-ξ) = weight ξ := by simp [weight]
  constructor
  · intro i
    rw [even]
    simp only [PiLp.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    exact congrArg (fun c : ℂ => (weight ξ : ℂ)*c) (h₁.1 i)
  · change ∑ i : Fin 3, (ξ i : ℂ)*(((W (testSchwartz f)).toLp 2 volume ξ) i) = 0
    rw [h]
    simp only [PiLp.smul_apply,Complex.real_smul]
    simp_rw [mul_left_comm (↑(ξ _) : ℂ) (↑(weight ξ) : ℂ),← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h₁.2

theorem weightedTest_ae (f : SpatialMomentumTest) :
    (⇑((weightedTest f).val)) =ᵐ[volume] (fun ξ : Space => (1 + ‖ξ‖^2) •
      (𝓕 (complexifyL2 f.toSpatialL2) : ComplexL2) ξ) := by
  exact coe_test f ▸ W_ae (testSchwartz f)

set_option maxHeartbeats 1400000 in
private theorem weighted_core {a : solenoidal (euclidean 3)}
    (ha : a ∈ AttackOnStokes.Bridges.EuclideanDensity.solenoidalCore) :
    a ∈ closure (range weightedTest) := by
  obtain ⟨g,he,hs,hc,ε,hε,hz⟩ := ha
  have pos (x : Space) : 0 < weight x := by unfold weight; positivity
  have smooth : ContDiff ℝ ∞ weight := contDiff_const.add (contDiff_norm_sq ℝ)
  let b := fun x => (weight x)⁻¹ • g x
  have cs : HasCompactSupport b := hc.smul_left
  let B : SchwartzMap Space ComplexVector := cs.toSchwartzMap ((smooth.inv (fun x => (pos x).ne')).smul hs)
  have Bx (x) : B x = (weight x)⁻¹ • g x := rfl
  have ann : AttackOnStokes.Bridges.EuclideanDensity.annular (B : Space → ComplexVector) := by
    refine ⟨B.smooth ⊤,cs,ε,hε,fun x hx => ?_⟩
    rw [Bx,hz x hx,smul_zero]
  have tr : (fun x : Space => ∑ i : Fin 3, (x i : ℂ)*B x i) = (fun _ => 0) := by
    apply Measure.eq_of_ae_eq (μ := volume) _ _ continuous_const
    · filter_upwards [a.property,he] with x hx hxe
      rw [Bx,← hxe]
      simp only [PiLp.smul_apply,Complex.real_smul]
      simp_rw [mul_left_comm (↑(x _) : ℂ) (↑((weight x)⁻¹) : ℂ),← Finset.mul_sum]
      exact mul_eq_zero_of_right _ hx.2
    · apply continuous_finsetSum
      intro i _
      exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul
        ((PiLp.continuous_apply 2 _ i).comp B.continuous)
  have herm : RealFourier.hermitianL2CLM (B.toLp 2 volume) = B.toLp 2 volume := by
    have rb := B.coeFn_toLp 2 (volume : Measure Space)
    apply Lp.ext
    filter_upwards [RealFourier.hermitianL2_ae (B.toLp 2 volume),rb,RealFourier.ae_neg_of_ae rb,
      he,RealFourier.ae_neg_of_ae he,a.property] with x h₁ h₂ h₃ h₄ h₅ hx
    rw [h₁,h₂,show (B.toLp 2 volume) (-x) = B (-x) from h₃]
    ext i
    rw [RealFourier.conjugateVectorLI_apply,Bx,Bx,show g x = _ from h₄.symm,show g (-x) = _ from h₅.symm]
    have even : weight (-x) = weight x := by simp [weight]
    simp only [PiLp.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,even]
    rw [show (a.val (-x)) i = conj ((a.val x) i) from hx.1 i,starRingEnd_self_apply]
  obtain ⟨u,hu⟩ := (RealFourier.exists_fourier_complexify_iff_hermitian_eq _).mpr herm
  let R := (𝓕⁻ B).postcompCLM RealFourier.realPartVectorCLM
  have inv : (𝓕⁻ B).toLp 2 volume = complexifyL2 u := by
    apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
    change 𝓕 ((𝓕⁻ B).toLp 2 volume) = 𝓕 (complexifyL2 u)
    rw [hu,SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq]
  have re : R.toLp 2 volume = u := by
    rw [← RealFourier.realPartL2_complexify u,← inv]
    apply Lp.ext
    filter_upwards [RealFourier.realPartL2_ae ((𝓕⁻ B).toLp 2 volume),
      (𝓕⁻ B).coeFn_toLp 2 (volume : Measure Space),
      R.coeFn_toLp 2 (volume : Measure Space)] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    rfl
  have weighted : (W R).toLp 2 volume = a.val := by
    apply Lp.ext
    have hr := W_ae R
    rw [re,hu] at hr
    filter_upwards [hr,B.coeFn_toLp 2 (volume : Measure Space),he] with x h₁ h₂ h₃
    rw [h₁,h₂,Bx,smul_smul,mul_inv_cancel₀ (pos x).ne',one_smul]
    exact h₃.symm
  obtain ⟨z,f,hzf,hℒ⟩ := annular_real_inverse_tests B ann (congrFun tr)
  have hcW : Continuous W := (SchwartzMap.smulLeftCLM ComplexVector weight).continuous.comp
    (continuous_fourier.comp (SchwartzMap.postcompCLM complexifyVectorLI.toContinuousLinearMap).continuous)
  have lim : Tendsto (fun n => (W (z n)).toLp 2 volume) atTop (𝓝 ((W R).toLp 2 volume)) :=
    (SchwartzMap.continuous_toLp.comp hcW).continuousAt.tendsto.comp hℒ
  have heq (n) : z n = testSchwartz (f n) := SchwartzMap.ext (congrFun (hzf n))
  simp_rw [heq] at lim
  rw [weighted] at lim
  apply mem_closure_of_tendsto (f := fun n => weightedTest (f n)) (tendsto_subtype_rng.mpr lim)
  exact .of_forall fun n => ⟨f n,rfl⟩

/-- After multiplying by the full quadratic Fourier weight, the exact
compact-test coordinates remain dense in the Hermitian transverse Hilbert
space. -/
theorem weightedTest_dense : DenseRange weightedTest :=
  fun a => closure_minimal (fun _ h => weighted_core h) isClosed_closure
    (AttackOnStokes.Bridges.EuclideanDensity.solenoidal_dense (d := 3) (by decide) a)

end CompactTestDensity
end MethbokeAddon.QuasiFeffermanA
