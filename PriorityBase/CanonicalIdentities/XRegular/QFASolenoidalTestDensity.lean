import XRegular.QFAAnnularCurlTests
import Spine.Bridges.ProjectedDensity
import MethbokeAddon.QuasiFeffermanA.LeraySolenoidal

/-! Compact smooth solenoidal tests are dense in the full physical solenoidal
energy space on R³. -/
namespace MethbokeAddon.QuasiFeffermanA
open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform ContDiff Topology ComplexConjugate
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open QFA.Endpoints.Representation
open AttackOnStokes.Bridges.FourierTrace

namespace CompactTestDensity

private noncomputable def decode (a : ComplexL2) : SpatialL2 := RealFourier.realPartL2CLM (𝓕⁻ a)

private theorem test_toLp_eq {f : SpatialMomentumTest} {g : SchwartzMap Space Space}
    (h : (g : Space → Space) = f.value) : g.toLp 2 volume = f.toSpatialL2 := by
  apply Lp.ext
  filter_upwards [g.coeFn_toLp 2 (volume : Measure Space),
    (f.smooth.continuous.memLp_of_hasCompactSupport (p := 2) f.compact_support).coeFn_toLp] with x hx hy
  exact hx.trans ((congrFun h x).trans hy.symm)

private theorem inverse_coord (g : SchwartzMap Space ComplexVector) (i : Fin 3) :
    𝓕⁻ (g.postcompCLM (EuclideanSpace.proj i)) =
      (𝓕⁻ g).postcompCLM (EuclideanSpace.proj i) := by
  let L : ComplexVector →L[ℂ] ℂ := EuclideanSpace.proj i
  have forward (φ : SchwartzMap Space ComplexVector) (ξ : Space) :
      𝓕 (φ.postcompCLM L) ξ = L (𝓕 φ ξ) := by
    change (∫ x : Space, Real.fourierChar (-inner ℝ x ξ) • L (φ x)) =
      L (∫ x : Space, Real.fourierChar (-inner ℝ x ξ) • φ x)
    rw [← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr φ.integrable)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Circle.smul_def,map_smul]
  apply (fourierEquiv ℂ (SchwartzMap Space ℂ)).injective
  change 𝓕 (𝓕⁻ (g.postcompCLM L)) = 𝓕 ((𝓕⁻ g).postcompCLM L)
  rw [fourier_fourierInv_eq]
  ext ξ
  rw [forward,fourier_fourierInv_eq]
  rfl

/-- Each real inverse annular transverse Schwartz field can be tested by
genuine compact solenoidal tests converging in the full Schwartz topology. -/
theorem annular_real_inverse_tests (G : SchwartzMap Space ComplexVector)
    (ann : AttackOnStokes.Bridges.EuclideanDensity.annular (G : Space → ComplexVector))
    (transverse : ∀ ξ, ∑ j : Fin 3, (ξ j : ℂ) * G ξ j = 0) :
    ∃ (z : ℕ → SchwartzMap Space Space) (f : ℕ → SpatialMomentumTest),
      (∀ k, (z k : Space → Space) = (f k).value) ∧
        Tendsto z atTop (𝓝 ((𝓕⁻ G).postcompCLM RealFourier.realPartVectorCLM)) := by
  obtain ⟨_,hc,ε,hε,hz⟩ := ann
  let F := fun i : Fin 3 => G.postcompCLM (EuclideanSpace.proj (𝕜 := ℂ) i)
  have hc' (i) : HasCompactSupport (F i : Space → ℂ) :=
    hc.mono' fun x hx => subset_tsupport _ (fun h => hx (by change G x i = 0; rw [h]; rfl))
  have hz' (i) : F i =ᶠ[𝓝 (0 : Space)] (fun _ => (0 : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Space) hε] with x hx
    change G x i = 0
    rw [hz x hx]
    rfl
  obtain ⟨v,z,f,hv,hzf,hlim⟩ := CompactCurl.annular_inverse_test_approximation F hc' hz' transverse
  have realEq : v = (𝓕⁻ G).postcompCLM RealFourier.realPartVectorCLM := by
    ext x i
    rw [hv]
    change ((𝓕⁻ (G.postcompCLM (EuclideanSpace.proj i))) x).re = _
    rw [inverse_coord]
    rfl
  exact ⟨z,f,hzf,realEq ▸ hlim⟩

private theorem core_mem {a : solenoidal (euclidean 3)}
    (ha : a ∈ AttackOnStokes.Bridges.EuclideanDensity.solenoidalCore) :
    decode a.val ∈ closure (range SpatialMomentumTest.toSpatialL2) := by
  obtain ⟨g,he,hs,hc,ε,hε,hz⟩ := ha
  let G : SchwartzMap Space ComplexVector := hc.toSchwartzMap hs
  have e : G.toLp 2 volume = a.val := Lp.ext ((G.coeFn_toLp 2 volume).trans he.symm)
  have trans : (fun ξ : Space => ∑ j : Fin 3, (ξ j : ℂ)*G ξ j) = (fun _ => 0) := by
    apply Measure.eq_of_ae_eq (μ := volume) _ _ continuous_const
    · filter_upwards [a.property,he] with ξ h₁ h₂
      change ∑ j : Fin 3, (ξ j : ℂ)*(g ξ j) = 0
      rw [← h₂]
      exact h₁.2
    · apply continuous_finsetSum
      intro i _
      exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul ((PiLp.continuous_apply 2 _ i).comp G.continuous)
  obtain ⟨z,f,hzf,hlim⟩ := annular_real_inverse_tests G ⟨hs,hc,ε,hε,hz⟩ (congrFun trans)
  have back : (𝓕⁻ (G.toLp 2 volume) : ComplexL2) = (𝓕⁻ G).toLp 2 volume := by
    apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
    change 𝓕 (𝓕⁻ (G.toLp 2 volume)) = 𝓕 ((𝓕⁻ G).toLp 2 volume)
    rw [SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq,fourier_fourierInv_eq]
  have decoded : ((𝓕⁻ G).postcompCLM RealFourier.realPartVectorCLM).toLp 2 volume = decode a.val := by
    rw [← e]
    unfold decode
    rw [back]
    apply Lp.ext
    filter_upwards [RealFourier.realPartL2_ae ((𝓕⁻ G).toLp 2 volume),
      (𝓕⁻ G).coeFn_toLp 2 (volume : Measure Space),
      ((𝓕⁻ G).postcompCLM RealFourier.realPartVectorCLM).coeFn_toLp 2 (volume : Measure Space)]
      with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    rfl
  rw [← decoded]
  apply mem_closure_of_tendsto (SchwartzMap.continuous_toLp.continuousAt.tendsto.comp hlim)
  exact .of_forall fun k => ⟨f k,(test_toLp_eq (hzf k)).symm⟩

/-- The native physical Fourier image lies in the Hermitian transverse energy subspace. -/
theorem fourier_admissible (u : SpatialL2) (hu : Solenoidal u) :
    admissible (euclidean 3) (𝓕 (complexifyL2 u) : ComplexL2) := by
  let F : ComplexL2 := 𝓕 (complexifyL2 u)
  have herm := RealFourier.hermitianL2_ae F
  rw [show RealFourier.hermitianL2CLM F = F from RealFourier.hermitian_fourier_complexify u] at herm
  filter_upwards [herm,LeraySolenoidal.solenoidal_fourier_transverse hu] with ξ h₁ h₂
  constructor
  · intro i
    have comp := congrArg (fun z : ComplexVector => conj (z i)) h₁
    change F (-ξ) i = conj (F ξ i)
    simpa only [RealFourier.conjugateVectorLI_apply,starRingEnd_self_apply] using comp.symm
  · change ∑ i : Fin 3, (ξ i : ℂ)*F ξ i = 0
    simpa only [PiLp.inner_apply,RCLike.inner_apply,complexifyVectorLI_apply,
      Complex.conj_ofReal, mul_comm] using h₂

/-- Smooth compact solenoidal weak momentum tests are dense at every
native whole-space solenoidal energy datum. -/
theorem mem_closure_tests {u : SpatialL2} (hu : Solenoidal u) :
    u ∈ closure (range SpatialMomentumTest.toSpatialL2) := by
  let a : solenoidal (euclidean 3) := ⟨𝓕 (complexifyL2 u),fourier_admissible u hu⟩
  let D := fun b : solenoidal (euclidean 3) => decode b.val
  have hc : Continuous D := RealFourier.realPartL2CLM.continuous.comp
    ((Lp.fourierTransformₗᵢ Space ComplexVector).symm.continuous.comp continuous_subtype_val)
  obtain ⟨a',ha',ht⟩ := mem_closure_iff_seq_limit.mp
    (AttackOnStokes.Bridges.EuclideanDensity.solenoidal_dense (d := 3) (by decide) a)
  have hD : D a = u := by
    change RealFourier.realPartL2CLM (𝓕⁻ (𝓕 (complexifyL2 u))) = u
    rw [fourierInv_fourier_eq, RealFourier.realPartL2_complexify]
  rw [← hD]
  exact isClosed_closure.mem_of_tendsto (hc.continuousAt.tendsto.comp ht)
    (.of_forall fun k => core_mem (ha' k))

/-- The native energy and momentum laws give a common strong initial trace
window for all Leray–Hopf paths from any solenoidal whole-space datum. -/
theorem uniform_initial_trace {ν : ℝ} (hν : 0 ≤ ν) {a : SpatialL2} (ha : Solenoidal a) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {u : Velocity} {G : WeakGradient},
      LerayHopf ν a u G → ∀ t ∈ Ico 0 δ, ‖u t - a‖ < ε := by
  apply uniform_initial_trace_of_test_approximation hν
  intro ε hε
  obtain ⟨_,⟨f,rfl⟩,hf⟩ := Metric.mem_closure_iff.mp (mem_closure_tests ha) ε hε
  exact ⟨f,by simpa only [dist_eq_norm] using hf⟩

end CompactTestDensity
end MethbokeAddon.QuasiFeffermanA
